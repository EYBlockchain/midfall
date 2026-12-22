# Calls whose public inputs carry an accumulator, with Rust's verdicts

The theorems compare the contract with the Lean *port* of the Rust verifier. That the port does what Rust
does is tested, not proved. These files are that test for calls with an accumulator. (`../conformance`
and `../native-verify` have proofs without one.)

Each file has the calls for one key of `../pin-outputs`:

| File | Accumulator | Calls | Accepted |
|---|---|---|---|
| `public-words-8--acc-point-pair.json` | two points, as Nightfall's | 33 | 2 |
| `public-words-12--acc-point-and-scalar.json` | a point and a scalar for each side | 40 | 6 |
| `public-words--acc-point-and-scalar-fixed-tail.json` | the same, then scalars of fixed bases | 47 | 7 |

**A call** has a name, the calldata, and three answers from Rust:
* `proof`: the pinned verifier on the proof, after the calldata is turned back into a native proof;
* `accumulator`: `Accumulator::check`; `none` when the public inputs are not an accumulator;
* `contract`: the compiled contract in `revm`, with its precompiles.

A call that changes another one gives its name (`of`) and the words that differ (`set`).

**The cases** are: valid accumulators, also with identities and zero scalars; the two sides exchanged; a
wrong side; coordinates out of range; points off the curve and outside the subgroup; a wrong or missing
tail. Each of these has a *valid proof*, because the circuit takes any public inputs. So the accumulator
alone decides. The other calls change one word of a valid call: a public input, a point, a scalar, the
selector or the length.

**To run the test**, in `formal/`:

    lake build midfall-accumulator-proofs
    .lake/build/bin/midfall-accumulator-proofs --pairing
    .lake/build/bin/midfall-accumulator-proofs corpus/pin-outputs/<key> corpus/accumulator-proofs/<key>.json

The third key needs `--refused` before the two paths: our generator refuses a tail of fixed bases, so
there only the port is compared. `tools/gates.py` runs all of them.

**To make the files again:** `pin-corpus.base accumulator-proofs OUT` with the program in
`../pin-outputs/helper`, which writes `OUT/<key>/calls.json`. The bytes differ each time: the pinned prover
takes a random number from the operating system (`proofs/src/plonk/prover.rs:126`). The names and the
verdicts are the same (checked with two runs, and the test passes on both).

**Result (2026-12-22):** no difference on the 120 calls. On Nightfall's own proofs, see
`../nightfall-key/README.md`.

The setup is a PUBLIC TEST SETUP: whoever has this file can forge proofs for it.
