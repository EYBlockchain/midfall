# Byte identity with the Rust generator, with named exclusions

The contracts that matter are the ones the Rust generator already emits, which Nightfall deploys,
so the certified generator reproduces those files byte for byte instead of emitting a contract
designed for proof. That contract and the Rust verifier give different verdicts on three events,
so the headline theorem carries named exclusions. Generation can fail, as it does in Rust, and
coverage is proved separately over a condition on the input alone.

## Considered Options

- **A new proof-first contract with the same external interface** (the "clean mode" of the earlier
  `certified-compiler-v2` plan). It would give a theorem with no exclusions, but the contracts
  actually deployed would get no theorem.
- **A per-build validator over the Rust output** (the "compat mode" of that plan, and the
  `Compiler/` tree on `formal/baseline`). Rejected: it certifies outputs, not the generator.

## Consequences

- Byte identity is never a theorem. A CI gate runs both generators on a fixed corpus (this
  repository's fixtures and a fixture bundle exported from Nightfall) against one pinned commit of
  the Rust generator and fails on any byte difference.
- The Rust generator is not changed by this work. The pin is `33281c58`. Where the Rust output is
  wrong, the certified generator departs from it on purpose, and each departure is listed in
  `docs/contract-improvements.md`, the bug register.
- No departure in version 1. The Lagrange denominator table is not in the Rust generator's memory
  layout, and overwrites other data when public inputs and blinding rows are more than 173 together
  (finding F1). For such keys the certified generator returns an error. The earlier plan, to move the
  later slots up, was dropped (PLAN §3 decision 90).
- Exclusions in v1: a zero lookup denominator, a challenge `x` with `x^n = 1`, and an alpha
  collision in the batched accumulator pairing. Each is tracked in `docs/contract-improvements.md`;
  fixing one in Rust removes it.
- v1 covers: separate verifying-key contract; embedded quotient (the VM plus the inline and native
  blocks the generator picks); accumulator absent, point pair, or point and scalar; truncated
  challenges.
- v1 does not cover: embedded verifying key, the external quotient evaluator, single-H, fewer
  point sets, trace and gas-checkpoint renders, the direct quotient lowering until it is merged,
  and the May 2026 Sepolia demo, which the current generator cannot reproduce.

## Why byte identity is not a theorem (looked at again on 2026-12-22; PLAN §3 decision 98)

- **Stated for all keys, it is false.** For two recorded circuits Rust prints a contract and `gen`
  refuses the key: `ethereum-signature`, whose proofs the Rust verifier cannot check (it panics), and
  the accumulator with scalars for fixed bases (PLAN §3 decision 96). What could hold is one direction:
  if `gen` succeeds, Rust prints the same two texts.
- **That direction needs the Rust generator as a Lean object.** Written by hand, that object would be
  a second port, as `gen` is one. Its agreement with Rust would rest on an audit and on tests, like
  that of the Rust verifier's port (ADR 0006).
- **Or it needs a translation of the Rust code by a tool**, which is then trusted. The generator has
  19,000 lines of Rust without its test files, and 3,700 lines of templates that a macro (askama)
  turns into code. It builds text with some 450 uses of `format!`, tests included. Aeneas, the
  candidate, translates a subset of safe Rust and wants a model written by hand for each library
  function it does not know. It was not tried on this code, and is not on this machine.
  `docs/RUST-TEXT.md` has the study.
- **A given contract does not need it.** If `gen` prints the text of the contract for its key, the
  theorems speak of that contract. This was run for the 23 recorded circuits of the class and for
  the deployed Nightfall pair (PLAN §3 decision 97).
