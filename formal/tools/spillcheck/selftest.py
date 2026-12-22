#!/usr/bin/env python3
"""Run spillcheck where the answer is known, and on a deployed pair if one is given.

usage: selftest.py SOLC CORPUS [KEY.sol VERIFIER.sol]

The controls matter most: a contract with a planted overlap must be reported, and a run that stops
before the code in question must not count as a check. Exit code 0 if every answer is as expected.
"""
import concurrent.futures as cf
import pathlib, subprocess, sys, tempfile

HERE = pathlib.Path(__file__).resolve().parent
# Public inputs 8 and 14 of ivc-decider are the flags "this point is the identity".
FLAGS = ["--words", "8=0,14=0", "--words", "8=1,14=1"]
VERDICT = {0: "VERDICT: no interference", 1: "VERDICT: INTERFERENCE", 2: "VERDICT: NOT CHECKED"}
LOOP = "for { } lt(q_pc, q_end) { } {"  # the quotient's interpreter; solc keeps variables around it


def check(name, solc, verifier, key, expected, extra=()):
    p = subprocess.run([sys.executable, "-I", str(HERE / "spillcheck.py"), solc, str(verifier),
                        str(key), *extra], text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    last = (p.stdout.strip().splitlines() or [""])[-1][:120]
    # the verdict is compared too: 1 is also Python's exit code for a crash
    ok = p.returncode == expected and last.startswith(VERDICT[expected])
    return ok, f"{'ok' if ok else 'FAIL'}: {name}: exit {p.returncode}, expected {expected}: {last}"


def planted(verifier, folder):
    """The contract with one store into solc's part of memory, just before the interpreter."""
    s = verifier.read_text()
    assert s.count(LOOP) == 1
    f = pathlib.Path(folder) / verifier.parent.name / verifier.name
    f.parent.mkdir()
    f.write_text(s.replace(LOOP, "mstore(0x300, 5)\n" + LOOP))
    return f


def main():
    solc, corpus = sys.argv[1], pathlib.Path(sys.argv[2])
    pair, dec = corpus / "ivc-decider--acc-point-pair", corpus / "ivc-decider"
    V, K = "Halo2Verifier.sol", "Halo2VerifyingKey.sol"
    with tempfile.TemporaryDirectory() as tmp:
        jobs = [("point pair", pair / V, pair / K, 0),
                ("point and scalar", dec / V, dec / K, 0, FLAGS),
                ("control: a run that stops early", dec / V, dec / K, 2),
                ("control: planted, point pair", planted(pair / V, tmp), pair / K, 1),
                ("control: planted, point and scalar", planted(dec / V, tmp), dec / K, 1, FLAGS)]
        if len(sys.argv) > 3:
            jobs.append(("deployed pair", sys.argv[4], sys.argv[3], 0))
        with cf.ThreadPoolExecutor(3) as ex:
            res = list(ex.map(lambda j: check(j[0], solc, *j[1:]), jobs))
    for _, line in res:
        print(line)
    return 0 if all(ok for ok, _ in res) else 1


if __name__ == "__main__":
    sys.exit(main())
