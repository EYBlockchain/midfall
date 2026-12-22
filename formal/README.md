# formal

A Lean 4 development that will prove that the Solidity verifier emitted by
`proofs/solidity-verifier` accepts exactly the proofs the Rust halo2 verifier accepts.
The design is in `docs/`: start with `docs/ARCHITECTURE.md` (what is claimed, what is trusted,
what is done), then `docs/PLAN.md` (phases, decisions) and `docs/SPEC.md` (statements and proof
architecture). `docs/design.pdf` is an eight-page introduction. Decisions are in `docs/adr/`,
terms in `GLOSSARY.md`, findings on the contract and the Rust generator in
`docs/contract-improvements.md`.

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
`lake exe cache get`. To set them up on a fresh checkout:

```sh
cp -cR /Users/juliencoolen/midfall/formal/.lake/packages .lake/packages
cp -cR /Users/juliencoolen/midfall/formal/vendor/yul-semantics vendor/yul-semantics
```

A clean build of this package takes about 45 s and compiles no dependency. If
`lake build` starts compiling mathlib or ArkLib files, stop it: the manifest or a
package checkout no longer matches.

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
corpus/conformance/          exported Rust bundles it reads
vendor/yul-semantics/        pinned fork of powdr-labs/yul-semantics (ADR 0005)
corpus/pin-outputs/          34 outputs of the Rust generator at the pin (MANIFEST.md)
test/text/  test/qvm/        comparisons with the deployed contract, which is read in place
docs/                        design: ARCHITECTURE first, then PLAN, SPEC, ADRs, inventories
prototype*/                  prototypes, kept as a record (separate Lake packages)
```

`docs/ARCHITECTURE.md` §9 says which parts of the tree are proved, tested or still planned.
