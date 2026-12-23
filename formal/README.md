# formal

A certified generator, in Lean 4, of the Solidity verifier that `proofs/solidity-verifier` emits. It
is proved, for every input, that the contract it prints accepts exactly the proofs that the Rust
halo2 verifier accepts, outside three excluded events (`Midfall/Statements.lean`,
`Midfall/Proofs/Main.lean`). One of the three, on which the Rust verifier panics, is no exception when the contract
is compared with that verifier made to multiply where it divides (`SoundDespiteFailuresZeroSafe`). That its text is the Rust generator's, byte for byte, is a test.
The design is in `docs/`: start with `docs/ARCHITECTURE.md` (what is claimed, what is trusted,
what is done), then `docs/PLAN.md` (phases, decisions) and `docs/SPEC.md` (statements and proof
architecture). `docs/design.pdf` is the full account: the fourteen statements in Lean and in words, the design, the proofs
and their techniques, with code, a critical assessment and a comparison with other projects (source:
`docs/design.tex` and `docs/design/`; `tools/listings.py` checks its quotations). Decisions are in `docs/adr/`,
terms in `GLOSSARY.md`, findings on the contract and the Rust generator in
`docs/contract-improvements.md`, the reports of the review points in `docs/reviews.md`.

The Lean port of the Rust verifier (the Reference verifier, ADR 0006) was copied from the earlier
project. What was copied, from where, and what it contains is in
`docs/reference-port-inventory.md`.

## Build

There are two ways to get the toolchain and the dependencies. On the machine where this was developed
they are copies in `.toolchain/` and `.lake/packages/`, and nothing is downloaded; this section
describes that way. The CI (`.github/workflows/formal.yml`) downloads them: it installs Lean with
`elan`, gets mathlib with `lake exe cache get` and compiles the other dependencies. The workflow has not
run yet, so the second way is untested.

Put the toolchain first on `PATH`:

```sh
cd formal
export PATH="$PWD/.toolchain/lean-4.36.0-darwin_aarch64/bin:$PATH"
lake build                                              # library and conformance runner
lake exe midfall-conformance corpus/conformance/poseidon   # replay a Rust trace
lake exe midfall-accumulator-proofs corpus/pin-outputs/public-words-8--acc-point-pair \
  corpus/accumulator-proofs/public-words-8--acc-point-pair.json   # calls with an accumulator
lake exe midfall-function-runs corpus/function-runs/runs.txt   # single functions against Rust's own
```

Dependencies (mathlib, ArkLib, VCVio, CompPoly, batteries, …) are not fetched. They sit
prebuilt in `.lake/packages/`, a copy-on-write clone of the earlier project's packages,
checked out at the revisions in `lake-manifest.json`. Never run `lake update`, which would change the
revisions, and do not run `lake exe cache get` over these copies. To set them up on a fresh checkout,
with `BASELINE` a checkout of the branch `formal/baseline`:

```sh
cp -cR $BASELINE/formal/.lake/packages .lake/packages
cp -cR $BASELINE/formal/vendor/yul-semantics vendor/yul-semantics
```

A clean build of this package compiles about 560 files and no dependency. It takes some 40 minutes of
processor time: 397 s with six threads on a ten-core machine (measured on 2026-12-22, with other work
running). If `lake build` starts compiling mathlib or ArkLib files, stop it: the manifest or a package
checkout no longer matches.

## Checks

`tools/gates.py` runs everything a change must pass:

* no `sorry` and no non-standard axiom; none of the words that could keep a declaration from Lean's
  kernel or run other code than the proved one (`skipKernelTC`, `debug.` options, `unsafe`, `implemented_by`,
  `extern`, `partial` and others); the import rules;
* a theorem for each statement: `Midfall/Proofs/Headline.lean` says of each statement which theorem proves it,
  and does not build if a theorem has another type;
* the fingerprints of the trusted files, of the files that fix the build (`lakefile.toml`,
  `lake-manifest.json`, `lean-toolchain`) and of each trusted definition (`docs/TRUSTED-DEFINITIONS.md`), with
  the constants of other packages that the statements mention;
* the names in the docstrings (`tools/names.py`) and the quotations of the design document
  (`tools/listings.py`);
* the recorded Rust outputs against their hashes (`tools/manifest.py`), and the recorded circuits and calls
  against their lists: one that is missing or cannot be read is a failure;
* the builds, the test programs in parallel, and the list of declarations that nothing uses
  (`tools/Reach.lean` against `tools/unused.txt`, which may only shrink).

What did not run is listed at the end with its reason, and the last line then says "ALL OK, but N checks did
not run". `--strict` makes that a failure. `--recheck` gives every declaration to Lean's kernel a second time
(`tools/Recheck.lean`; about 5 minutes and 3.6 GB, so it is off by default); only this finds a declaration
that was added with the kernel's check off and with the word for it hidden. With the two deployed
Nightfall contracts the gates also compare and check them:

```sh
tools/gates.py --key <Halo2VerifyingKey….sol> --verifier <Halo2Verifier….sol>
```

If Nightfall's key is in `.toolchain/nightfall-key`, the generator is also run on it, and its two
texts are compared with these files (`corpus/nightfall-key/README.md`).

`--accept-statements` writes the fingerprints after a change of a trusted file that its owner has
approved, and only then; `--definitions` runs the part about the trusted definitions alone, and
`--write-unused` writes `tools/unused.txt` again. The Rust-against-port test on generated keys
takes hours and is run by hand (`corpus/generated/README.md`).

**The Nightfall contracts:** `docs/NIGHTFALL.md` has the result for block sizes 8 and 64, the commands to
repeat it, and what it does not show. To write the contracts of the certified generator for any key:
`.lake/build/bin/midfall-generate [--direct] <directory of the key> <output directory>`. With `--direct`
the verifier has one function for each gate identity in place of the interpreter: less gas, more code
(`docs/adr/0009-the-direct-quotient-is-a-proved-option.md`). The Rust generator at the pin does not have
this option, so such a contract is not one that `tools/release.py` lets through.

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
the exit code is 1; the same when the generator refuses the key, when a file of the circuit cannot be read, and
when no circuit is there. `skipped` means that the options are outside version 1: nothing was compared, and
no theorem speaks of the contract.

To keep the circuit in `corpus/pin-outputs`, so that every run of the gates compares it, enter it in
`circuits.txt` (what must be there) and its files in `MANIFEST.md` (their hashes, `tools/manifest.py`). Without
the first `midfall-corpus` fails, and without the second `tools/gates.py` does.

For a
contract with other names than Rust's, such as Nightfall's, see `corpus/nightfall-key/README.md`.

## Before a deployment

The contract that goes on chain is the Rust generator's. The theorems are about the text that the Lean
generator prints. `tools/release.py` answers, for one pair of contracts, whether they are the same, and
two more questions:

```sh
tools/release.py KEY_DIR KEY.sol VERIFIER.sol --solc SOLC [--runs 200] [--allow-dirty]
```

`KEY_DIR` has the verifying key and the generator's settings in the format of `corpus/pin-outputs`,
written by the program in `corpus/pin-outputs/helper`. The answer is `MAY BE DEPLOYED` only if

* the theorems hold in this checkout and are the approved ones: the library builds, no declaration rests on
  another axiom than Lean's three (so there is no `sorry`), each statement has its theorem, and the
  trusted files and definitions have their recorded fingerprints. The other checks of `tools/gates.py` are not
  run;
* no tracked file of `formal/` has uncommitted changes, since the record of a deployment is a commit. With
  `--allow-dirty` the answer is given all the same, and says that there are changes;
* the Lean generator, run on the key, prints the same two files, byte for byte, up to the names of the
  contracts, and the trusted reader finds in them what the theorems speak of;
* the setup is one of the two approved ones. No theorem can say this: with a setup whose secret is
  known anyone can forge proofs, and the Rust verifier accepts them too (register, D6);
* `tools/spillcheck` finds no clash between solc's memory and the verifier's. This is a test, on the paths that
  ran, the constructor among them. A statement that no run executed counts against the contract, unless its
  text shows that it cannot touch solc's memory, or it cannot run with this key. The second is
  found by running the code once more with everything that depends on the call unknown. That is right if the
  key contract is the one examined and the tool reads Yul correctly. The answer is for this key;
  another key needs its own run (`tools/spillcheck/README.md`; register, F14).

It cannot see whether the bytecode on the chain was compiled from these files with these settings, nor
whether the key is the one of the intended circuit. It took half a minute for the Nightfall pair before it looked at the
axioms and the fingerprints; the time since then was not measured.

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
test/accumulator/            proofs with an accumulator: port, contract and Rust side by side
test/functions/              single functions of the port against Rust's own, on random inputs
test/nightfall/              the deployed Nightfall contracts, printed from Lean and checked
tools/gates.py               every check on a change, in one command
tools/release.py             may this pair of contracts be deployed?
tools/Recheck.lean           every declaration to Lean's kernel again (gates.py --recheck)
tools/manifest.py            are the recorded Rust outputs the listed ones?
tools/spillcheck/            does solc's memory clash with the verifier's in one compiled contract?
corpus/conformance/          exported Rust bundles it reads
vendor/yul-semantics/        pinned fork of powdr-labs/yul-semantics (ADR 0005)
corpus/pin-outputs/          34 outputs of the Rust generator at the pin (MANIFEST.md)
corpus/accumulator-proofs/   calls whose public inputs carry an accumulator, with Rust's verdicts
corpus/plain-proofs/         calls for circuits without an accumulator, with Rust's verdicts
corpus/function-runs/        those inputs with Rust's results, and results of Rust with planted errors
corpus/generated/            generated circuits with Rust's outputs, proofs and verdicts (PLAN §3, 127)
corpus/nightfall-key/        how to rebuild the key of the deployed Nightfall contracts, and to
                             take Nightfall's own proofs from its tests
test/text/  test/qvm/        comparisons with the deployed contract, which is read in place
docs/                        design: ARCHITECTURE first, then PLAN, SPEC, ADRs, inventories
tools/prototype-files.txt    the files of the seven prototypes, removed after commit a268dc8e
                             (`git show a268dc8e:formal/<path>` reads one; PLAN §3, decision 118)
```

`docs/ARCHITECTURE.md` §8 says what is proved, what is tested and what is trusted.
