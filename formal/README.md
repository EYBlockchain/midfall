# formal

A certified generator, in Lean 4, of the Solidity verifier that `proofs/solidity-verifier` emits. It
is proved, for every input, that the contract it prints accepts exactly the proofs that the Rust
halo2 verifier accepts, outside three rare events (`Midfall/Statements.lean`,
`Midfall/Proofs/Main.lean`). That its text is the Rust generator's, byte for byte, is a test.
The design is in `docs/`: start with `docs/ARCHITECTURE.md` (what is claimed, what is trusted,
what is done), then `docs/PLAN.md` (phases, decisions) and `docs/SPEC.md` (statements and proof
architecture). `docs/design.pdf` is a ten-page introduction. Decisions are in `docs/adr/`,
terms in `GLOSSARY.md`, findings on the contract and the Rust generator in
`docs/contract-improvements.md`, the reports of the review points in `docs/reviews.md`.

The Lean port of the Rust verifier (the Reference verifier, ADR 0006) was copied from the earlier
project. What was copied, from where, and what it contains is in
`docs/reference-port-inventory.md`.

## Build

The toolchain is in `.toolchain/` (there is no elan). Put it first on `PATH`:

```sh
cd formal
export PATH="$PWD/.toolchain/lean-4.35.0-darwin_aarch64/bin:$PATH"
lake build                                              # library and conformance runner
lake exe midfall-conformance corpus/conformance/poseidon   # replay a Rust trace
```

Dependencies (mathlib, ArkLib, VCVio, CompPoly, batteries, …) are not fetched. They sit
prebuilt in `.lake/packages/`, a copy-on-write clone of the earlier project's packages,
checked out at the revisions in `lake-manifest.json`. Do not run `lake update` or
`lake exe cache get`. To set them up on a fresh checkout, with `BASELINE` a checkout of the branch
`formal/baseline`:

```sh
cp -cR $BASELINE/formal/.lake/packages .lake/packages
cp -cR $BASELINE/formal/vendor/yul-semantics vendor/yul-semantics
```

A clean build of this package takes about 45 s and compiles no dependency. If
`lake build` starts compiling mathlib or ArkLib files, stop it: the manifest or a
package checkout no longer matches.

## Checks

`tools/gates.py` runs everything a change must pass: no `sorry` or non-standard axiom, the import
rules, the fingerprint of the trusted files, the builds, and the test programs in parallel. With
the two deployed Nightfall contracts it also compares and checks them:

```sh
tools/gates.py --key <Halo2VerifyingKey….sol> --verifier <Halo2Verifier….sol>
```

If Nightfall's key is in `.toolchain/nightfall-key`, the generator is also run on it, and its two
texts are compared with these files (`corpus/nightfall-key/README.md`).

**The Nightfall contracts:** `docs/NIGHTFALL.md` has the result for block sizes 8 and 64, the commands to
repeat it, and what it does not show. To write the contracts of the certified generator for any key:
`.lake/build/bin/midfall-generate <directory of the key> <output directory>`.

## A new circuit

That the Lean generator prints the Rust generator's contract is checked by comparing the files, for
each key. When both texts are equal, the theorems speak of the Rust contract.

1. In Rust, write the key and the two contracts to `DIR/<circuit>/`, with the function `emit` of
   `corpus/pin-outputs/helper/src/main.rs` (the pinned generator, `33281c58`). `DIR` holds one folder
   for each circuit.
2. Run the Lean generator on the key and compare, byte for byte:

```sh
lake build midfall-corpus
.lake/build/bin/midfall-corpus --stage DIR
```

Look for `both texts EQUAL` on the line of each circuit. When a text differs, the line says where, and
the exit code is 1; the same when the generator refuses the key. `skipped` means that the options are
outside version 1 and that nothing was compared. In these cases no theorem speaks of the contract. For a contract with other names than Rust's, such as
Nightfall's, see `corpus/nightfall-key/README.md`.

## Layout

```
lakefile.toml  lake-manifest.json  lean-toolchain
Midfall.lean                 root of the library
Midfall/
  Reference/                 the Lean port of the Rust verifier
    Exec/                      executable port (verifier, transcript, KZG, …) and transcript theory
    Theory/                    relation, degree bounds
    Common/                    bytes, codecs, Keccak, the abstract pairing interface
    Calldata/                  the contract's calldata codec and its layout types
  Statements.lean            the statements, each about a generator
  Ir/  Gen/                  the code type, its check and builders; the printer
  Proofs/  Examples/         the proofs; worked examples
  Spec/                      Solidity shell, artifacts, exclusions, supported class
    Assumptions/             named hypotheses: Eip2537.Holds, codec laws, field facts
    Externals.lean           byte model of the EIP-2537 and EIP-198 precompiles
test/conformance/            runner that replays Rust transcripts against the port
test/corpus/                 the recorded circuits as generator inputs
test/nightfall/              the deployed Nightfall contracts, printed from Lean and checked
tools/gates.py               every check, in one command
corpus/conformance/          exported Rust bundles it reads
vendor/yul-semantics/        pinned fork of powdr-labs/yul-semantics (ADR 0005)
corpus/pin-outputs/          34 outputs of the Rust generator at the pin (MANIFEST.md)
corpus/nightfall-key/        how to rebuild the key of the deployed Nightfall contracts
test/text/  test/qvm/        comparisons with the deployed contract, which is read in place
docs/                        design: ARCHITECTURE first, then PLAN, SPEC, ADRs, inventories
prototype*/                  prototypes, kept as a record (separate Lake packages)
```

`docs/ARCHITECTURE.md` §8 says what is proved, what is tested and what is trusted.
