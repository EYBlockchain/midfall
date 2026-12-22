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
