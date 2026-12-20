#!/usr/bin/env python3
"""Build a native-only input entry point in a disposable upstream checkout."""
from hashlib import sha256
from pathlib import Path
import sys

tests = Path(sys.argv[1]).resolve() / "proofs/solidity-verifier/tests"
here = Path(__file__).resolve().parent
if (here.parents[2] / "proofs/solidity-verifier/tests").resolve() == tests:
    raise SystemExit("use the separate archive produced by export.sh")
data = (tests/"ivc_keccak_solidity.rs").read_bytes()
if sha256(data).hexdigest() != "6e9b8ed9d4824bb5eb32ed6e708f0af0095ff3ba74001d3672abc8dda26bcad6":
    raise SystemExit("unexpected IVC test revision")
src = data.decode()


def between(start, stop):
    a = src.index(start)
    return src[a:src.index(stop, a)]


prove = between("    let (ivc_cs, ivc_domain) = ivc_constraint_system(IvcCircuit::<Chain>::arch(), IVC_K);",
                "    assert_ivc_aggregation_quotient_manifest(&generator);")
discard = "    let decider_srs = load_decider_srs(DECIDER_K, decider_degree);"
if prove.count(discard) != 1:
    raise SystemExit("unexpected setup selection")
metadata = between("    let vk_json = common::conformance_json::verifying_key_json(",
                   '        "external_quotient": {')
metadata = metadata[:metadata.index('        "srs_kind":')] + metadata[metadata.index('        "srs_sha256":'):]
mutate = between("            let mut bad_leaf_witness = decider_witness.clone();",
                 "            // Inspect the existing on-chain path:")
tpl = (here / "inputs.rs.in").read_text()
proof = tpl.replace("    // {prove}", prove.replace(discard, ""))
proof = proof.replace("    // {metadata}", metadata.replace("WID.3 decider export", "I1 test setup"))
proof = proof.replace("    // {mutate}", mutate.replace("bad_leaf_witness,", "bad_leaf_witness.clone(),"))
(tests/"ivc_source_inputs.rs").write_text(src + "\n" + proof)
