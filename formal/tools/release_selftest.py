#!/usr/bin/env python3
"""Run tools/release.py where the answer is known.

    tools/release_selftest.py SOLC [KEY.sol VERIFIER.sol]

A check before a deployment is worth what it refuses. So most cases here are pairs that must be
refused, each for the reasons written beside it and for no other. The recorded contracts of
corpus/pin-outputs all have the public test setup: `setup` is among the reasons for every one of them.
The only pair that must pass is the deployed Nightfall pair. It is run if its two files are given and
its key is in .toolchain/nightfall-key (corpus/nightfall-key/README.md).

The questions about the proofs and about uncommitted changes are not about the pair. Building a library
with a gap for them would take long, so here the functions that ask them get small inputs: a file with
a forbidden word, a fingerprint that is not the recorded one, a statement without its theorem, a
repository with a change.

It uses the program as it is built; tools/gates.py builds it first. Exit code 0 if every answer is as
expected.
"""
import concurrent.futures as cf
import json, pathlib, re, subprocess, sys, tempfile, types

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE / "spillcheck")]  # works under `python3 -I`
import gates  # noqa: E402
import release  # noqa: E402
from selftest import planted  # noqa: E402

PIN = release.ROOT / "corpus/pin-outputs"
V, K = "Halo2Verifier.sol", "Halo2VerifyingKey.sol"
Q = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab


def pair(name, solc, key_dir, key, verifier, reasons, code=1, says="statements never executed"):
    """One pair: it must be refused for exactly these reasons and with this exit code, or pass if there
    are no reasons. `says` is a text that the report must have."""
    a = types.SimpleNamespace(key_dir=key_dir, key=key, verifier=verifier, solc=solc, runs=200)
    got, lines = release.check(a)
    want = "DO NOT DEPLOY: " + ", ".join(reasons) if reasons else "MAY BE DEPLOYED"
    ok = lines[-1].startswith(want) and got == (code if reasons else 0) and (not reasons or lines[-1] == want)
    if ok and not any(says in l for l in lines): ok, want = False, f"`{says}` in the report"
    return ok, [f"{'ok' if ok else 'FAIL'}: {name}: {lines[-1]}" + ("" if ok else f"; expected {want}")] + \
        ([] if ok else ["    " + l[:300] for l in lines])


def edited(path, folder, old, new):
    """A copy of the file in which `old`, which occurs once, is `new`."""
    s = path.read_text()
    assert s.count(old) == 1, (path, old, s.count(old))
    f = pathlib.Path(folder) / path.name
    f.parent.mkdir(exist_ok=True)
    f.write_text(s.replace(old, new))
    return f


def with_setup(words, folder, key=PIN / "poseidon" / K):
    """The key contract with other words for minus the setup's secret point."""
    s = key.read_text()
    for i, w in enumerate(words):
        s, n = re.subn(rf"(mstore\(add\(payload, {32 * (24 + i):#06x}\), )0x[0-9a-f]{{64}}", rf"\g<1>{w:#066x}", s)
        assert n == 1, i
    f = pathlib.Path(folder) / K
    f.parent.mkdir(exist_ok=True)
    f.write_text(s)
    return f


def fp2_sqrt(c):
    """A square root in Fp2, by the norm. The field's prime is 3 modulo 4."""
    root = lambda n: next((r for r in [pow(n, (Q + 1) // 4, Q)] if r * r % Q == n % Q), None)
    n = root(c[0] * c[0] + c[1] * c[1])
    for t in (n, -n % Q):
        a = root((c[0] + t) * pow(2, -1, Q))
        if a:
            r = (a, c[1] * pow(2 * a, -1, Q) % Q)
            if (r[0] * r[0] - r[1] * r[1] - c[0]) % Q == 0: return r


def minus_point(compressed):
    """Minus the point of G2 whose 96-byte form is given, as the eight words of a key contract. Not the
    code of the Lean program: this one decompresses, that one compresses."""
    b = bytes.fromhex(compressed)
    x = (int.from_bytes(b[48:], "big"), int.from_bytes(b[:48], "big") % 2 ** 381)
    mul = lambda p, q: ((p[0] * q[0] - p[1] * q[1]) % Q, (p[0] * q[1] + p[1] * q[0]) % Q)
    c = mul(mul(x, x), x)
    y = fp2_sqrt(((c[0] + 4) % Q, (c[1] + 4) % Q))
    if (2 * y[1] > Q) == bool(b[0] & 0x20):  # this is the point's own y: take the other
        y = (-y[0] % Q, -y[1] % Q)
    return [w for z in (*x, *y) for w in (z >> 256, z % 2 ** 256)]


def negated(words):
    """The words of the same point with the other `y`."""
    y = [-(words[i] * 2 ** 256 + words[i + 1]) % Q for i in (4, 6)]
    return words[:4] + [w for z in y for w in (z >> 256, z % 2 ** 256)]


def setup(name, key, ok_expected, part):
    """The question about the setup alone: the answer, and a part of what it says."""
    code, out = release.run([release.ROOT / ".lake/build/bin" / release.PROGRAM, "--setup", key])
    ok = (code == 0) == ok_expected and part in out
    return ok, [f"{'ok' if ok else 'FAIL'}: {name}: {out.strip()[:150]}"]


def second_contract(folder):
    """A key contract whose "name" is another contract and the start of a second one."""
    s = (PIN / "poseidon" / K).read_text()
    f = pathlib.Path(folder) / K
    f.parent.mkdir(exist_ok=True)
    f.write_text(s.replace("contract Halo2VerifyingKey", "contract A{}contract/**/Halo2VerifyingKey"))
    return f


def names(name, key, part):
    """The question about the texts for a changed key contract of `poseidon`: refused, saying `part`."""
    pos = PIN / "poseidon"
    code, out = release.run([release.ROOT / ".lake/build/bin" / release.PROGRAM, pos, key, pos / V])
    line = next((l for l in out.splitlines() if l.startswith("FAIL: text")), "no failure of `text`")
    ok = code == 1 and part in line and "EQUAL" not in out
    return ok, [f"{'ok' if ok else 'FAIL'}: {name}: {line[:150]}"]


def controls(folder):
    """The answers about the proofs, about uncommitted changes and about spillcheck's output, on small
    inputs: (whether each is as it should be, a line)."""
    folder = pathlib.Path(folder)
    repo = folder / "repo"
    repo.mkdir(parents=True)
    git = lambda *c: subprocess.run(["git", "-C", str(repo), "-c", "user.name=t", "-c", "user.email=t",
                                     "-c", "commit.gpgsign=false", *c], check=True, capture_output=True)
    git("init", "-q"); (repo / "a").write_text("1"); git("add", "a"); git("commit", "-qm", "a")
    clean = release.uncommitted(repo)
    (repo / "b").write_text("1"); untracked = release.uncommitted(repo)
    (repo / "a").write_text("2"); dirty = release.uncommitted(repo)
    yes, no = (0, ["MAY BE DEPLOYED"]), (1, ["DO NOT DEPLOY: setup"])

    now = gates.fingerprints()
    prints = folder / "statements.sha256"
    prints.write_text("".join(f"{h}  {t}\n" for t, h in now.items()))
    same = gates.changed_files(now, prints)
    prints.write_text("".join(f"{'0' * 64 if t == gates.HEADLINE else h}  {t}\n" for t, h in now.items()))

    text = (gates.ROOT / "Midfall/Statements.lean").read_text()
    pins = (gates.ROOT / gates.HEADLINE).read_text()
    more = text.replace("end Statements", "def New (gen : Generator) : Prop := True\n\nend Statements")
    line = "example : Statements.Lowering Midfall.gen :="
    weaker = pins.replace(line, "example (h : Extra) : Statements.Lowering Midfall.gen :=")
    word = lambda code: [b.split(": ")[1] for b in gates.forbidden("f", code)]
    clean_run = "statements never executed (IR lines): [7]\nVERDICT: no interference on the executed paths."
    ran = release.memory_report(0, clean_run)
    odd = release.memory_report(2, "a detail\nVERDICT: NOT CHECKED: 1 runs do not end in `return true`.")
    cases = [
        ("a clean checkout", clean == ([], 0) and release.judged(*yes, clean[0], False) == yes),
        ("a file that git does not track", untracked == ([], 1)),
        ("a changed file", dirty == ([" M a"], 1) and
         release.judged(*yes, dirty[0], False) == (1, ["DO NOT DEPLOY: uncommitted changes"])),
        ("a changed file and another reason",
         release.judged(*no, dirty[0], False) == (1, ["DO NOT DEPLOY: setup, uncommitted changes"])),
        ("a changed file, allowed", release.judged(*yes, dirty[0], True)[0] == 0 and
         "UNCOMMITTED" in release.judged(*yes, dirty[0], True)[1][-1]),
        ("no repository", bool(release.uncommitted(folder / "none")[0])),
        ("a trusted file changed", not same and
         gates.changed_files(now, prints) == [f"{gates.HEADLINE} changed: needs the user's approval"]),
        ("each statement has its theorem", gates.headline(text, pins) == []),
        ("a statement without a theorem", len(gates.headline(more, pins)) == 1),
        ("a theorem with a hypothesis more", pins != weaker and len(gates.headline(text, weaker)) == 1),
        ("a gap in a proof", word("theorem a : False := sorry") == ["sorry"]),
        ("the kernel switched off", word("set_option debug.skipKernelTC true in") == ["debug.skipKernelTC"]),
        ("the same behind the character `\"`", word("def q := '\"'\nunsafe def a := '\"'") == ["unsafe"]),
        ("the words in comments and texts", word('/- sorry -/ def a := "opaque" -- partial') == []),
        ("what was not executed is said", ran[0] == 0 and "note: memory: " + clean_run.split("\n")[0] in ran[1]),
        ("all that spillcheck said, when it did not check", odd[0] == 2 and "    | a detail" in odd[1]),
    ]
    return [(ok, [f"{'ok' if ok else 'FAIL'}: {name}"]) for name, ok in cases]


def main():
    solc = pathlib.Path(sys.argv[1]).resolve()
    pos, dec = PIN / "poseidon", PIN / "ivc-decider"
    point = lambda bundle: json.loads((release.ROOT / "corpus/conformance" / bundle / "params.json")
                                      .read_text())["s_g2_compressed_hex"]
    with tempfile.TemporaryDirectory() as tmp:
        t = pathlib.Path(tmp)
        midnight = minus_point(point("ivc"))
        title = edited(pos / V, t / "title", "/// @title Halo2 BLS12-381", "/// @title  Halo2 BLS12-381")
        jobs = [
            (setup, "Filecoin's point", with_setup(minus_point(point("poseidon")), t / "f"), True, "Filecoin"),
            (setup, "Midnight's point", with_setup(midnight, t / "m"), True, "Midnight"),
            (setup, "the test point", pos / K, False, "TEST SETUP"),
            (setup, "minus an approved point", with_setup(negated(midnight), t / "n"), False, "UNKNOWN"),
            (setup, "a point off the curve", with_setup(
                midnight[:7] + [midnight[7] ^ 1], t / "o"), False, "not on the curve"),
            (names, "a contract name that is not one", second_contract(t / "c"), "no line `contract NAME {`"),
            (pair, "a recorded pair, test setup", solc, pos, pos / K, pos / V, ["setup"]),
            (pair, "the same with an accumulator", solc, dec, dec / K, dec / V, ["setup"]),
            (pair, "another circuit's key", solc, PIN / "sha-preimage", pos / K, pos / V, ["text", "reading", "setup"]),
            (pair, "a comment changed", solc, pos, pos / K, title, ["text", "setup"]),
            (pair, "a store into solc's memory", solc, dec, dec / K, planted(dec / V, t),
             ["text", "reading", "setup", "memory"], 1, "use of the window in time order"),
        ]
        if len(sys.argv) > 3:
            key, ver = (pathlib.Path(p).resolve() for p in sys.argv[2:4])
            own = release.ROOT / ".toolchain/nightfall-key"
            if (own / "vk.json").exists():
                jobs += [(pair, "the deployed Nightfall pair", solc, own, key, ver, []),
                         # its code hash is not the one in the verifier, so no run of spillcheck ends well
                         (pair, "the same with another approved setup in the key contract", solc, own,
                          with_setup(midnight, t / "x", key), ver, ["text", "reading", "memory"], 2)]
            else: print("the deployed Nightfall pair: SKIPPED (no .toolchain/nightfall-key)")
        else: print("the deployed Nightfall pair: SKIPPED (not given)")
        with cf.ThreadPoolExecutor(3) as ex:
            res = controls(t / "controls") + list(ex.map(lambda j: j[0](*j[1:]), jobs))
    for _, lines in res: print("\n".join(lines))
    return 0 if all(ok for ok, _ in res) else 1


if __name__ == "__main__":
    sys.exit(main())
