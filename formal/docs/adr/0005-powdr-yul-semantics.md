# The vendored powdr Yul semantics is the semantics of record

Every theorem about emitted code is stated in a vendored fork of powdr-labs `yul-semantics`. Its
Keccak is already an oracle and its `staticcall` is relational, which fits abstract algebra, and
the weakest-precondition engine on `formal/baseline` is built on it. Upstream is small and calls
itself a draft, so we own the copy and test it against revm on everything we emit.

## Considered Options

- **EVMYulLean or one of its forks.** The best conformance record, but upstream is stale, the forks
  are diverging, and its precompiles run through Python and would have to be replaced by axioms.
- **A minimal semantics of our own.** Simplest to reason about, but an unvalidated trusted base.
- **Verity or Clear.** Verity's proved fragment excludes raw memory and precompile calls; Clear is
  archived and works on one fixed program at a time.

## Consequences

- Precompiles are modelled as functions, so execution is deterministic and both directions of the
  headline theorem can be proved.
- A verified Yul-to-bytecode compiler exists for this semantics, which keeps a path below the source
  text open. It rejects `gas()`, which the contract passes to every precompile call today.

## Note of 2026-12-23: what is tested against revm

The decision says that we test our copy "against revm on everything we emit". The tree does something
else (register, H16):

- The comparisons with revm are of `Meaning.run`, the word-level meaning of the generated code, with the
  compiled contract: 752 recorded calls (`midfall-accumulator-proofs`). They do not run the vendored
  semantics. `Lowering` proves that the meaning is what the vendored semantics says of the printed Yul, so
  they test the semantics only together with that theorem.
- For the shell around the assembly, the review of 2026-12-23 compared the vendored interpreter
  (`Interp.run` on `Shell.runtime`) with the compiled code in a small EVM written in Python: 8 builds with solc,
  7,602 comparisons, no difference. This was done once, and the program is not in the repository.
- As far as the review found, no test in the tree runs the vendored semantics against an EVM on the contracts we emit.
