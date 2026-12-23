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
6. Do the same for one malformed proof, with each precompile call failing in turn, and for the
   contract's other functions (the getter of the key's address).
7. List the statements that no run executed and that may touch [0x80, N): the address is in it, or
   the text does not bound it (unrun.py). The runs say nothing about them. Of these, set aside those
   that cannot run in any call of this verifier with this key: reach.py runs the code once more with
   everything that depends on the call unknown, following both sides of each decision that is not
   fixed, and does not reach them. The verdict gives their number. With one that is left, it is NOT
   CHECKED, exit code 2.
8. Before all that, run the creation code, i.e. the constructor (`creation` below), with the same
   questions.

It is a test on executed paths, not a proof.

usage: spillcheck.py SOLC VERIFIER.sol KEY.sol [--runs R] [--seeds a,b,c]
                     [--words i=v,j=w]... [--keep DIR]
exit code: 0 nothing reserved, or no interference; 1 interference; 2 not checked
The last line of the output is the verdict.
"""
import argparse, json, os, re, subprocess, sys, tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # works under `python3 -I`
import reach, unrun, yulrun  # noqa: E402

KEY_ADDRESS = 0x00c0ffee00000000000000000000000000001234
SELECTOR = 0x1e8e1e13  # verifyProof(bytes,uint256[])
STATEMENTS = ("expr", "let", "assign", "if", "switch", "for")


def compile_ir(solc, path, name, runs, stack_alloc):
    """solc's optimized IR; for the code as deployed (`stack_alloc`) also its bytecode, as
    `(IR, creation bytes, runtime bytes, offsets of the immutables)`. The other compile is asked for
    no bytecode: without moved variables solc may have no stack for it."""
    req = {"language": "Solidity",
           "sources": {os.path.basename(path): {"content": open(path).read()}},
           "settings": {"viaIR": True, "evmVersion": "cancun",
                        "optimizer": {"enabled": True, "runs": runs,
                                      "details": {"yul": True,
                                                  "yulDetails": {"stackAllocation": stack_alloc}}},
                        "outputSelection": {"*": {"*": ["irOptimized"] + (
                         ["evm.bytecode.object", "evm.deployedBytecode.object",
                          "evm.deployedBytecode.immutableReferences"] if stack_alloc else [])}}}}
    out = subprocess.run([solc, "--standard-json"], input=json.dumps(req), text=True,
                         capture_output=True, check=True).stdout
    d = json.loads(out)
    errs = [e["message"] for e in d.get("errors", []) if e["severity"] == "error"]
    if errs:
        raise SystemExit("solc: " + "; ".join(errs)[:500])
    c = d["contracts"][os.path.basename(path)][name]
    if not stack_alloc: return c["irOptimized"]
    run_ = c["evm"]["deployedBytecode"]
    return (c["irOptimized"], bytes.fromhex(c["evm"]["bytecode"]["object"]), bytes.fromhex(run_["object"]),
            sorted(r["start"] for refs in run_["immutableReferences"].values() for r in refs))


def run(ast, vk_code, cd, reserved, verifier_lines, no_spill, fail_at=None):
    m = yulrun.Machine(cd, KEY_ADDRESS, vk_code, reserved, False, verifier_lines)
    m.no_spill = no_spill
    m.fail_at = fail_at
    return finish(m, ast)


def finish(m, ast):
    """Run the code to its end, and note how it ended."""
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
    return (SELECTOR.to_bytes(4, "big") + head + len(proof).to_bytes(32, "big") + proof
            + len(inst).to_bytes(32, "big") + b"".join(v.to_bytes(32, "big") for v in inst))


def guard(path, deployed):
    """The first free address that solc's code sets: `memoryguard(N)` of the object."""
    text = yulrun.strip_comments(open(path).read())
    i = text.index("_deployed\" {")
    part = text[i:] if deployed else text[:i]
    return int(re.search(r"memoryguard\((0x[0-9a-fA-F]+|\d+)\)", part).group(1), 0)


def other_functions(ast):
    """The selectors of the contract's functions other than `verifyProof`."""
    sw = next((s for s, _ in unrun.walk(ast) if s[0] == "switch"
               and unrun.show(s[1]) == "shr(224, calldataload(0))"), None)
    return [lit for lit, _ in sw[2] if lit not in (None, SELECTOR)] if sw else []


def report_unrun(bounds, ast, done, can=None):
    """Print the statements that no run executed and that may touch the window, and their numbers: those
    that count, and those that cannot run with this key. `can`: the finished run of reach.py; without
    it every statement counts."""
    n = [0, 0]
    for s, acc, place, path in bounds.risky(ast, done):
        aside = can is not None and id(s) not in can.reached
        n[aside] += 1
        print(f"  {'cannot run with this key' if aside else 'never executed'}, line {s[-1]}, {place}: "
              + "; ".join(f"{t if len(t) < 100 else t[:97] + '...'} {why}" for t, why in acc)
              + (f"; it can run: {can.why(path)}" if can is not None and not aside else ""))
    return n


def reachable(ast, vk_code, done):
    """The statements that some call can reach (reach.py), as `(run, None)`, or `(None, reason)`. Every
    statement that the runs executed must be among them, or one of the two readings of Yul is wrong."""
    try:
        r = reach.Reach(ast, vk_code).run()
    except reach.Undecided as e:
        return None, str(e)
    missed = sorted({s[-1] for s, _ in unrun.walk(ast) if id(s) in done - r.reached})
    if missed: return None, f"the runs executed lines {missed[:5]}, which reach.py takes for unreachable"
    print(f"with this key: {len(r.open)} decisions depend on the call, all others are fixed; "
          f"{len(r.lost)} stores at addresses that depend on it")
    return r, None


def creation(paths, built, source, vk_code):
    """The same questions for the creation code, which runs once, when the contract is deployed.

    solc's own part of the constructor keeps its argument, the immutable, the free pointer and at the
    end the runtime code in memory; the assembly of the constructor's probe writes from 0x80 on. Each
    byte remembers who wrote it last, told by the source range that solc prints with each access
    (yulrun.Creation). Runs: the right key contract; one with a changed byte; each precompile call
    failing in turn. The first must return the runtime bytecode with the key's address in it, the
    others must revert, and no run may read a byte of the other party. What is visible from outside
    must be equal to the run of the compile without moved variables.

    The result: None if all is well, or (exit code, verdict)."""
    _, image, runtime, slots = built
    lo, plain_lo = guard(paths["deployed"], False), guard(paths["unmoved"], False)
    if lo != plain_lo:
        return 2, (f"VERDICT: NOT CHECKED: solc moved variables to memory in the creation code "
                   f"(free pointer {lo:#x}, without moves {plain_lo:#x}); this tool does not follow them.")
    dep, plain = yulrun.parse_creation(paths["deployed"]), yulrun.parse_creation(paths["unmoved"])
    args = KEY_ADDRESS.to_bytes(32, "big")
    want = bytearray(runtime)
    for o in slots: want[o:o + 32] = args
    wrong = vk_code[:-1] + bytes([vk_code[-1] ^ 1])

    def go(ast, key=vk_code, fail_at=None):
        m = yulrun.Creation(image, args, runtime, slots, source, KEY_ADDRESS, key)
        m.fail_at = fail_at
        return finish(m, ast)

    first = go(dep)
    if first.obs[-1][:2] != ("halt", "return"):
        return 2, (f"VERDICT: NOT CHECKED: the constructor ends in {first.obs[-1][1]}, not in the runtime "
                   "code. It must take one argument, the address of the key contract.")
    done, events, differ = set(), [], 0
    cases = [(vk_code, None, "return"), (wrong, None, "revert"),
             *((vk_code, k, "revert") for k in range(len(first.calls)))]
    for key, fail_at, end in cases:
        m, p = go(dep, key, fail_at), go(plain, key, fail_at)
        done |= m.done
        events += m.events
        differ += m.obs != p.obs or m.obs[-1][1] != end
        if end == "return": differ += bytes.fromhex(m.obs[-1][2]) != bytes(want)
    print(f"creation code: free pointer {lo:#x}; {len(cases)} runs, {len(first.calls)} precompile calls; "
          f"interference {len(events)}; the constructor returns solc's runtime code ({len(runtime)} bytes, "
          f"{len(slots)} immutables), and fails when it must: {not differ}")
    for _, line, op, who, b0, _, wl in events[:6]:
        print(f"    line {line}: {who} {op} reads {b0:#06x}.. written by the other party at line(s) {wl}")
    if events or differ:
        return 1, "VERDICT: INTERFERENCE: the compiled constructor does not behave as the source."
    n, _ = report_unrun(unrun.Bounds(dep, 0x40, 1 << 256), dep, done)
    if n:
        return 2, (f"VERDICT: NOT CHECKED: {n} statements of the creation code that no run executed may "
                   "touch solc's memory (listed above).")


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
    paths = {tag: os.path.join(keep, f"{name}.{tag}.yul") for tag in ("deployed", "unmoved")}
    built = compile_ir(a.solc, a.verifier, name, a.runs, True)
    open(paths["deployed"], "w").write(built[0])
    open(paths["unmoved"], "w").write(compile_ir(a.solc, a.verifier, name, a.runs, False))
    bad = creation(paths, built, src.encode(), vk_code)
    if bad:
        print(bad[1]); return bad[0]
    reserved = guard(paths["deployed"], True)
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
    done = set()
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
        done |= m.done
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
    for sel in other_functions(dep):
        m, p = (run(x, vk_code, sel.to_bytes(4, "big"), reserved, *y) for x, *y in
                ((dep, vlines, False), (plain, set(), True)))
        done |= m.done
        same = m.obs == p.obs
        worst = max(worst, len(m.events), 0 if same else 1)
        print(f"function {sel:#010x}: ends in {m.obs[-1][1]}; interference {len(m.events)}; "
              f"outside view equal to the unmoved run: {same}")
    lines = sorted({s[-1] for s, _ in unrun.walk(dep) if s[0] in STATEMENTS and id(s) not in done})
    print(f"statements never executed (IR lines): {lines}")
    can, unclear = reachable(dep, vk_code, done)
    if unclear: print(f"which statements can run with this key is not decided: {unclear}")
    open_, aside = report_unrun(unrun.Bounds(dep, 0x80, reserved), dep, done, can)
    if worst:
        print("VERDICT: INTERFERENCE: the compiled code does not behave as the source."); return 1
    if stopped:
        print(f"VERDICT: NOT CHECKED: {stopped} runs do not end in `return true`."); return 2
    if open_:
        print(f"VERDICT: NOT CHECKED: {open_} statements that no run executed may touch solc's memory "
              "(listed above); no interference on the executed paths."
              + (f" Which statements can run with this key is not decided: {unclear}." if unclear else ""))
        return 2
    if aside:
        print(f"VERDICT: no interference on the executed paths; {aside} other statements that may touch "
              "solc's memory cannot run with this key: no call reaches them, whatever its data (listed above).")
        return 0
    print("VERDICT: no interference on the executed paths."); return 0


if __name__ == "__main__":
    sys.exit(main())
