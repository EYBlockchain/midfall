#!/usr/bin/env python3
"""Run tools/release.py where the answer is known.

    tools/release_selftest.py SOLC [KEY.sol VERIFIER.sol]

A check before a deployment is worth what it refuses. So most cases here are pairs that must be
refused, each for the reasons written beside it and for no other. The recorded contracts of
corpus/pin-outputs all have the public test setup: `setup` is among the reasons for every one of them.
The only pair that must pass is the deployed Nightfall pair. It is run if its two files are given and
its key is in .toolchain/nightfall-key (corpus/nightfall-key/README.md).

It uses the program as it is built; tools/gates.py builds it first. Exit code 0 if every answer is as
expected.
"""
import concurrent.futures as cf
import json, pathlib, re, sys, tempfile, types

HERE = pathlib.Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE / "spillcheck")]  # works under `python3 -I`
import release  # noqa: E402
from selftest import planted  # noqa: E402

PIN = release.ROOT / "corpus/pin-outputs"
V, K = "Halo2Verifier.sol", "Halo2VerifyingKey.sol"
Q = 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab


def pair(name, solc, key_dir, key, verifier, reasons, code=1):
    """One pair: it must be refused for exactly these reasons and with this exit code, or pass if there
    are no reasons."""
    a = types.SimpleNamespace(key_dir=key_dir, key=key, verifier=verifier, solc=solc, runs=200)
    got, lines = release.check(a)
    want = "DO NOT DEPLOY: " + ", ".join(reasons) if reasons else "MAY BE DEPLOYED"
    ok = lines[-1].startswith(want) and got == (code if reasons else 0) and (not reasons or lines[-1] == want)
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
            (pair, "a recorded pair, test setup", solc, pos, pos / K, pos / V, ["setup"]),
            (pair, "the same with an accumulator", solc, dec, dec / K, dec / V, ["setup"]),
            (pair, "another circuit's key", solc, PIN / "sha-preimage", pos / K, pos / V, ["text", "reading", "setup"]),
            (pair, "a comment changed", solc, pos, pos / K, title, ["text", "setup"]),
            (pair, "a store into solc's memory", solc, dec, dec / K, planted(dec / V, t),
             ["text", "reading", "setup", "memory"]),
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
            res = list(ex.map(lambda j: j[0](*j[1:]), jobs))
    for _, lines in res: print("\n".join(lines))
    return 0 if all(ok for ok, _ in res) else 1


if __name__ == "__main__":
    sys.exit(main())
