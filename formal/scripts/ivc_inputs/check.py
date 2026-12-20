#!/usr/bin/env python3
"""Check the frozen F2 input capture. This provenance check is separate from Lean."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
from Crypto.Hash import keccak

HERE = Path(__file__).resolve().parent
REV = "e4a2f045556218f24848a935c125a9a2f1d714df"
P = int("1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaab", 16)
R = int("73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001", 16)
SEED = b"midfall:ivc:public:test:srs:v1!!"
TAG = bytes.fromhex("70616972696e672d62617463682d6163632d6b7a670000000000000000").rjust(32, b"\0")
FILES = ("alpha-preimage.bin", "calldata.bin", "carried-pairing.bin", "instances.bin",
         "leaves.bin", "outer-pairing.bin", "padded.bin", "pairing.bin", "proof.bin", "result.json")
DATA = {"vk.json", "cs.json", "leaf_vk.json", "leaf_cs.json", "params.json"} | {
    f"{role}/{name}" for role in ("good", "bad-inner") for name in FILES
}


def check(condition, message):
    if not condition:
        raise ValueError(message)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def n(bs):
    return int.from_bytes(bs, "big")


def word(i):
    return i.to_bytes(32, "big")


def leaf_bundle(bs, result):
    magic = b"IVC_LEAF_BUNDLE_V1" + (2).to_bytes(4, "little")
    check(bs.startswith(magic), "leaf count")
    pos = len(magic)
    leaves = []
    for _ in range(2):
        size = int.from_bytes(bs[pos+64:pos+68], "little")
        check(48 <= size <= len(bs)-pos-68, "truncated leaf")
        leaves.append((bs[pos:pos+64], bs[pos+68:pos+68+size]))
        pos += 68 + size
    check(bs[pos:].hex() == result["carried_lhs"] + result["carried_rhs"], "collapsed points")
    return leaves


def g1(bs):
    x, y = n(bs[:64]), n(bs[64:])
    check(len(bs) == 128 and x < P and y < P and (y*y-x**3-4) % P == 0, "G1 coordinates")
    return (x + (1 << 383) + ((y > P-y) << 381)).to_bytes(48, "big").hex()


def g2(bs, negative=False):
    a, b, c, d = (n(bs[i:i+64]) for i in range(0, 256, 64))
    check(len(bs) == 256 and max(a, b, c, d) < P, "G2 coordinates")
    check((c*c-d*d-a**3+3*a*b*b-4) % P == 0 and
          (2*c*d-3*a*a*b+b**3-4) % P == 0, "G2 equation")
    y = d or c
    if negative:
        y = (-y) % P
    return ((b + (1 << 383) + ((y > P-y) << 381)).to_bytes(48, "big") + a.to_bytes(48, "big")).hex()


def case(path, params, vk, ok):
    result = read(path/"result.json")
    check(result["outer"] is True and result["carried"] is ok and result["batched"] is ok, "verdict")
    leaves = leaf_bundle((path/"leaves.bin").read_bytes(), result)
    raw = (path/"proof.bin").read_bytes()
    padded = (path/"padded.bin").read_bytes()
    inputs = (path/"instances.bin").read_bytes()
    call = (path/"calldata.bin").read_bytes()
    check(len(inputs) == 512 and len(raw) == 5056 and len(padded) == 7776, "F2 widths")
    check(call == bytes.fromhex("1e8e1e13") + word(64) + word(96+len(padded)) +
          word(len(padded)) + padded + word(16) + inputs, "ABI")
    pi = [n(inputs[i:i+32]) for i in range(0, len(inputs), 32)]
    check(max(pi) < R, "instance field")
    points = {}
    for kind in ("outer", "carried", ""):
        query = (path/(kind+"-pairing.bin" if kind else "pairing.bin")).read_bytes()
        check(len(query) == 768 and g2(query[128:384]) == params["g2_compressed_hex"] and
              g2(query[512:], True) == params["s_g2_compressed_hex"], "G2 query")
        right, left = query[:128], query[384:512]
        prefix = kind + "_" if kind else ""
        check(g1(right) == result[prefix+"rhs"] and g1(left) == result[prefix+"lhs"], "G1 query")
        points[kind] = (right, left)
    for off, point in zip((4, 10), reversed(points["carried"])):
        check(pi[off+4:off+6] == [0, 1], "point flags or scalar")
        for i in (0, 1):
            lo, hi = pi[off+2*i:off+2*i+2]
            check(lo < 2**224 and hi < 2**168 and lo+(hi << 224) < P and
                  (lo+(hi << 224)+1) % P == n(point[64*i:64*i+64]), "carried coordinates")
    pre = (path/"alpha-preimage.bin").read_bytes()
    check(pre == TAG + bytes.fromhex(vk["transcript_repr_be_hex"]) +
          b"".join(points["outer"] + points["carried"]), "batch preimage")
    h = keccak.new(digest_bits=256, data=pre).digest()
    check(h.hex() == result["hash_be_hex"] and word(n(h) % R or 1).hex() == result["alpha_be_hex"],
          "batch challenge")
    return leaves, inputs, raw


def validate(root, record=False):
    files = {str(f.relative_to(root)) for f in root.rglob("*") if f.is_file()}
    check(files == (DATA if record else DATA | {"build.json"}), "unexpected or missing files")
    check(not any(p.is_symlink() for p in root.rglob("*")), "symbolic link in fixture")
    p, v, leaf = (read(root/name) for name in ("params.json", "vk.json", "leaf_vk.json"))
    check(p["srs_kind"] == "public-test-only" and p["seed_hex"] == SEED.hex() and
          1 < int(p["trapdoor_s_be_hex"], 16) < R, "public setup")
    check(p["k"] == v["k"] == 20 and p["ivc_k"] == leaf["k"] == 19 and
          p["num_instances"] == v["nb_public_inputs"] == 16 and p["final_acc_offset"] == 4,
          "domain and suffix")
    check(p["accumulator"] == dict(kind="pointAndScalar", offset=4, num_limbs=7,
          limb_bits=56, payload_words=12, fixed_scalar_tail=[]), "unsupported encoding")
    for what in ("g2_compressed_hex", "s_g2_compressed_hex"):
        check(p[what] == p["ivc_"+what], "incompatible setups")
    a, pi, proof = case(root/"good", p, v, True)
    b, pj, changed = case(root/"bad-inner", p, v, False)
    check(pi[:128] == pj[:128] and pi[128:] != pj[128:] and proof != changed, "outer replacement")
    check(a[1] == b[1] and a[0][0] == b[0][0] and a[0][1][:-48] == b[0][1][:-48] and
          a[0][1][-48:] != b[0][1][-48:] and b[0][1][-48:].hex() == p["g1_compressed_hex"],
          "expected replacement of the first leaf's last point")
    return {
        "schema": 1, "source_revision": REV, "kind": "PUBLIC TEST INPUTS ONLY",
        "test": "ivc_source_inputs::source_inputs",
        "features": ["evm", "truncated-challenges", "in-circuit-fewer-point-sets"],
        "outer_single_h": False, "outer_fewer_point_sets": False,
        "rng": {"setup": p["rng"], "seed_hex": p["seed_hex"], "proofs": "OsRng"},
        "srs_sha256": p["srs_sha256"], "ivc_srs_sha256": p["ivc_srs_sha256"],
        "mutation": {"leaf": 0, "offset": len(a[0][1])-48,
                     "before": a[0][1][-48:].hex(), "after": b[0][1][-48:].hex()},
        "producer_sha256": {name: digest(HERE/name) for name in
                            ("make.py", "inputs.rs.in", "test-srs.lock")},
        "sha256": {name: digest(root/name) for name in sorted(DATA)},
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bundle", type=Path)
    parser.add_argument("--record", type=Path, help="successful native test log of a fresh capture")
    opt = parser.parse_args()
    expected = validate(opt.bundle, opt.record is not None)
    manifest = opt.bundle/"build.json"
    if opt.record:
        log = opt.record.read_text()
        for marker in ("PUBLIC-TEST-SRS checked k20/k19", "MIDFALL_NATIVE_INPUTS_COMPLETE",
                       "test result: ok. 1 passed; 0 failed"):
            check(log.count(marker) == 1, "incomplete native run")
        with manifest.open("x") as f:
            json.dump(expected, f, indent=2, sort_keys=True)
            f.write("\n")
    check(read(manifest) == expected, "F2 manifest mismatch")
    print(f"Verified {len(DATA)} files and the F2 mutation, ABI, challenge and paired query encodings.")


if __name__ == "__main__":
    main()
