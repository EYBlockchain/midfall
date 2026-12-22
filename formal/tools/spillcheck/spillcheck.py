#!/usr/bin/env python3
"""Deployment gate for register entry F14 (see ../../docs/contract-improvements.md).

Question answered: in the compiled verifier, does solc keep stack variables in memory
that the verifier's own assembly also uses, and if so, do the two ever read each
other's bytes?

Method, for one verifier source, its key contract source and one solc binary:

1. Compile twice to optimized IR: as deployed, and with the optimizer's
   `stackAllocation` step off. The second has no variable moved to memory, so every
   memory access in it is the verifier's own.
2. Read the reservation from the deployed IR: `mstore(64, memoryguard(N))`. N = 0x80
   means solc reserved nothing and there is nothing to check.
3. Run both IRs on the same random well-formed proofs (yulrun.py: exact MODEXP and
   Keccak, stub curve precompiles, pairing check answering 1). Each of these runs must end
   in `return true`. If one does not, the contract stopped before the code in question and
   nothing was checked: the verdict is then NOT CHECKED, exit code 2. Contracts whose public
   inputs must have a special form need `--words` (see README.md).
4. Split the deployed run's accesses to [0x80, N) into solc's and the verifier's, and
   check the split: the verifier's part must equal, in order, all accesses of the run
   without moved variables.
5. Report interference (a read by one party of a byte last written by the other) and
   compare what is visible from outside: every hash input, every precompile input, the
   result.
6. Do the same for one malformed proof, and with each precompile call failing in turn.

It is a test on executed paths, not a proof. It reports the statements not executed.

usage: spillcheck.py SOLC VERIFIER.sol KEY.sol [--runs R] [--seeds a,b,c]
                     [--words i=v,j=w]... [--keep DIR]
exit code: 0 nothing reserved, or no interference; 1 interference; 2 not checked
"""
import argparse, json, os, re, subprocess, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # works under `python3 -I`
import yulrun  # noqa: E402


def compile_ir(solc, path, name, runs, stack_alloc):
    req = {"language": "Solidity",
           "sources": {os.path.basename(path): {"content": open(path).read()}},
           "settings": {"viaIR": True, "evmVersion": "cancun",
                        "optimizer": {"enabled": True, "runs": runs,
                                      "details": {"yul": True,
                                                  "yulDetails": {"stackAllocation": stack_alloc}}},
                        "outputSelection": {"*": {"*": ["irOptimized"]}}}}
    out = subprocess.run([solc, "--standard-json"], input=json.dumps(req), text=True,
                         capture_output=True, check=True).stdout
    d = json.loads(out)
    errs = [e["message"] for e in d.get("errors", []) if e["severity"] == "error"]
    if errs:
        raise SystemExit("solc: " + "; ".join(errs)[:500])
    return d["contracts"][os.path.basename(path)][name]["irOptimized"]


def run(ast, vk_code, cd, reserved, verifier_lines, no_spill, fail_at=None):
    m = yulrun.Machine(cd, 0x00c0ffee00000000000000000000000000001234, vk_code, reserved,
                       False, verifier_lines)
    m.no_spill = no_spill
    m.fail_at = fail_at
    try:
        m.run_block(ast, [])
        m.obs.append(("halt", "end", ""))
    except yulrun.Halt as h:
        m.obs.append(("halt", h.kind, h.data.hex()))
    return m


def accepted(m):
    """The run ended in `return true`."""
    return m.obs[-1][:2] == ("halt", "return") and int(m.obs[-1][2] or "0", 16) == 1


def words(text):
    """`8=0,14=1`: public input 8 is 0, public input 14 is 1."""
    return tuple((int(i), int(v, 0)) for i, v in (w.split("=") for w in text.split(",")))


def calldata(seed, proof_len, n_inst, overrides=()):
    r = yulrun.rng(seed.encode())
    proof = b"".join((bytes(17) + r(15)) for _ in range(proof_len // 32))
    inst = [int.from_bytes(r(15), "big") for _ in range(n_inst)]
    for i, v in overrides:
        inst[i] = v
    head = (0x40).to_bytes(32, "big") + (0x40 + 32 + len(proof)).to_bytes(32, "big")
    return (bytes.fromhex("1e8e1e13") + head + len(proof).to_bytes(32, "big") + proof
            + len(inst).to_bytes(32, "big") + b"".join(v.to_bytes(32, "big") for v in inst))


def statement_lines(ast):
    out = set()

    def walk(b):
        for st in b[1]:
            k = st[0]
            if k in ("expr", "let", "assign", "if", "switch", "for"):
                out.add(st[-1])
            if k == "fun":
                walk(st[4])
            elif k == "if":
                walk(st[2])
            elif k == "block":
                walk(st)
            elif k == "switch":
                for _, body in st[2]:
                    walk(body)
            elif k == "for":
                walk(st[1]); walk(st[3]); walk(st[4])
    walk(ast)
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("solc"); ap.add_argument("verifier"); ap.add_argument("key")
    ap.add_argument("--runs", type=int, default=200)
    ap.add_argument("--seeds", default="0,1,2")
    ap.add_argument("--words", type=words, action="append", default=None)
    ap.add_argument("--keep", default=None)
    a = ap.parse_args()
    sys.setrecursionlimit(100000)

    src = open(a.verifier).read()
    name = re.search(r"^contract\s+(\w+)", src, re.M).group(1)
    const = {m.group(1): int(m.group(2), 0) for m in re.finditer(
        r"constant\s+(\w+)\s*=\s*(0x[0-9a-fA-F]+|\d+)\s*;", src)}
    proof_len = const["NUM_INSTANCE_CPTR"] - const["PROOF_CPTR"]
    vk_code, _ = yulrun.vk_runtime(a.key)
    n_inst = int.from_bytes(vk_code[33:65], "big")
    ver = subprocess.run([a.solc, "--version"], capture_output=True, text=True).stdout.split("\n")[1]
    print(f"{name}: {ver}; optimizer runs {a.runs}; proof {proof_len} bytes; {n_inst} instances")

    keep = a.keep or tempfile.mkdtemp()
    os.makedirs(keep, exist_ok=True)
    paths = {}
    for tag, sa in (("deployed", True), ("unmoved", False)):
        paths[tag] = os.path.join(keep, f"{name}.{tag}.yul")
        open(paths[tag], "w").write(compile_ir(a.solc, a.verifier, name, a.runs, sa))
    dep_text = open(paths["deployed"]).read()
    i = dep_text.index("_deployed")
    reserved = int(re.search(r"mstore\(64, memoryguard\((0x[0-9a-fA-F]+|\d+)\)\)",
                             dep_text[i:]).group(1), 0)
    print(f"solc reserved [0x80, {reserved:#x}) for moved variables: "
          f"{(reserved - 0x80) // 32} slots")
    if reserved == 0x80:
        print("VERDICT: nothing reserved; the verifier's memory is its own.")
        return 0
    lay = sorted((v, k) for k, v in const.items() if "MPTR" in k and v < reserved)
    print("verifier regions that start inside the reservation:",
          ", ".join(f"{k}={v:#x}" for v, k in lay) or "none by name")

    dep, plain = yulrun.parse_deployed(paths["deployed"]), yulrun.parse_deployed(paths["unmoved"])
    seeds = a.seeds.split(",")
    # --- settle the split on the first seed
    forms = a.words or [()]
    cd0 = calldata(seeds[0], proof_len, n_inst, forms[0])
    p0 = run(plain, vk_code, cd0, reserved, set(), True)
    if not accepted(p0):
        print(f"VERDICT: NOT CHECKED: the first run ends in {p0.obs[-1][1]} after {len(p0.calls)} "
              "precompile calls, not in `return true`. The contract asks for public inputs of a "
              "special form: give them with --words (README.md)."); return 2
    want = [(op, ad, n) for (_, op, ad, n, _) in p0.wtrace]
    vlines = set()
    for _ in range(50):
        m0 = run(dep, vk_code, cd0, reserved, vlines, False)
        got = [(ln, op, ad, n, k) for (ln, op, ad, n, k) in m0.wtrace]
        gv = [(op, ad, n) for (ln, op, ad, n, k) in got if k[0] == "V"]
        if gv == want:
            break
        # first plain access missing from the verifier's side: find the access spelled
        # like a slot that stands for it and hand its line to the verifier
        j = next((t for t, (x, y) in enumerate(zip(gv, want)) if x != y), min(len(gv), len(want)))
        seen, fixed = 0, False
        for (ln, op, ad, n, k) in got:
            if k[0] == "V":
                seen += 1
                continue
            if seen == j and j < len(want) and (op, ad, n) == want[j]:
                vlines.add(ln); fixed = True
                break
        if not fixed:
            print("VERDICT: cannot split the accesses; inspect by hand."); return 2
    else:
        print("VERDICT: cannot split the accesses; inspect by hand."); return 2
    print(f"split checked against the unmoved IR ({len(want)} verifier accesses in the "
          f"window); lines spelled like a slot but the verifier's own: {sorted(vlines)}")

    worst, stopped = 0, 0
    all_seen = set()
    # (name, seed, words, failing call, must accept)
    cases = [(f"seed {s}" + (f", words {f}" if f else ""), s, f, None, True)
             for f in forms for s in seeds]
    cases += [("malformed", seeds[0] + "-bad", ((0, yulrun.R_BLS),), None, False)]
    cases += [(f"precompile call {k} fails", seeds[0], forms[0], k, False)
              for k in range(len(p0.calls))]
    for case, seed, ov, fail_at, must in cases:
        cd = calldata(seed, proof_len, n_inst, ov)
        m = run(dep, vk_code, cd, reserved, vlines, False, fail_at)
        p = run(plain, vk_code, cd, reserved, set(), True, fail_at)
        all_seen |= m.seen
        stopped += must and not accepted(p)
        sp = [e for e in m.wtrace if e[4][0] == "S"]
        same = m.obs == p.obs
        worst = max(worst, len(m.events), 0 if same else 1)
        print(f"{case}: ends in {m.obs[-1][1]}; {len(m.calls)} precompile calls, "
              f"{len(m.keccaks)} hashes; solc accesses {len(sp)} on "
              f"{len({e[2] for e in sp})} slots; interference {len(m.events)}; "
              f"outside view equal to the unmoved run: {same}")
        for step, line, op, who, b0, b1, wl in m.events[:6]:
            print(f"    line {line}: {who} {op} reads {b0:#06x}.. written by the other "
                  f"party at line(s) {wl}")
        if case == cases[0][0]:
            ph = []
            for (ln, op, ad, n, k) in m.wtrace:
                who = "solc" if k[0] == "S" else "verifier"
                if ph and ph[-1][0] == who:
                    ph[-1][2] = ln; ph[-1][3] += 1
                    ph[-1][4] = min(ph[-1][4], ad); ph[-1][5] = max(ph[-1][5], ad + n)
                else:
                    ph.append([who, ln, ln, 1, ad, ad + n])
            print("  use of the window in time order:")
            for who, l0, l1, cnt, lo, hi in ph:
                print(f"    {who:8s} IR lines {l0}..{l1}: {cnt} accesses in [{lo:#x}, {hi:#x})")
    miss = sorted(statement_lines(dep) - all_seen)
    static = {}
    for mm in re.finditer(r"\b(mstore|mload)\(\s*(0x(?:[0-9a-f]{2})+)\s*[,)]",
                          yulrun.strip_comments(dep_text[i:])):
        v = int(mm.group(2), 16)
        if 0x80 <= v < reserved and v % 32 == 0:
            static[v] = static.get(v, 0) + 1
    print(f"statements never executed (IR lines): {miss}")
    if worst:
        print("VERDICT: INTERFERENCE: the compiled code does not behave as the source."); return 1
    if stopped:
        print(f"VERDICT: NOT CHECKED: {stopped} runs do not end in `return true`."); return 2
    print("VERDICT: no interference on the executed paths."); return 0


if __name__ == "__main__":
    sys.exit(main())
