# Calls without an accumulator, with Rust's verdicts

The theorems compare the contract with the Lean *port* of the Rust verifier. That the port does what Rust
does is tested, not proved. These files are that test for circuits without an accumulator.
(`../accumulator-proofs` has those with one.)

Each file has the calls for the key of the same name in `../pin-outputs`: one valid proof, and copies of it with one
place changed (a point negated, a scalar raised by one, an identity, a public input, the length, the selector). There
are 698 calls for 18 keys; `calls.txt` is the list of the files, which `tools/gates.py` checks. The form of a file is the one that `../accumulator-proofs/README.md` describes. For these
keys the answer `accumulator` is always `none`: there is none.

**To run the test**, in `formal/`:

    lake build midfall-accumulator-proofs
    .lake/build/bin/midfall-accumulator-proofs corpus/pin-outputs/<key> corpus/plain-proofs/<key>.json

It runs each call on the port and on the two generated contracts, the one with the interpreter and the one with the direct
quotient. `tools/gates.py` runs all of them.

**`ethereum-signature`** needs `--refused` before the two paths: our generator refuses this key, because Rust's verifier
panics on its valid proof (finding A5 of `../../docs/contract-improvements.md`). So only the port is compared. It panics
too, and no call is accepted.

**`poseidon--no-truncated-challenges`** (34 calls, one accepted; added on 2026-12-23) is the only key here whose
challenges are not cut to 128 bits. The other option of the verifier would otherwise be tested on texts only. Control: the
same calls on the key `poseidon`, which cuts them, give a difference on the valid proof.

**To make the files again:** `pin-corpus.base proofs OUT` with the program of `../direct-outputs/README.md`, which writes
`OUT/<key>/calls.json`; for `poseidon--no-truncated-challenges`, the program built with `--no-default-features`, and
`proofs OUT --no-truncated-challenges`. The bytes differ each time: the pinned prover takes a random number from the operating system. The
names and the verdicts are the same (checked with two runs).

The setup is a PUBLIC TEST SETUP: whoever has this file can forge proofs for it.
