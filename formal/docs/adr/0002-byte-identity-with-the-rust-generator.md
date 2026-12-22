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
- One departure today: the certified generator registers the Lagrange denominator table in its
  memory layout. While the table fits (`num_instances + |rotation_last| <= 174`) its output is
  byte-identical to the Rust output. Above that, it moves the later slots up, so its output differs
  from the Rust output in those addresses and in what is derived from them (bytecode operand
  widths, the key contract's length and code hash), and the Rust output is the broken one.
- Exclusions in v1: a zero lookup denominator, a challenge `x` with `x^n = 1`, and an alpha
  collision in the batched accumulator pairing. Each is tracked in `docs/contract-improvements.md`;
  fixing one in Rust removes it.
- v1 covers: separate verifying-key contract; embedded quotient (the VM plus the inline and native
  blocks the generator picks); accumulator absent, point pair, or point and scalar; truncated
  challenges.
- v1 does not cover: embedded verifying key, the external quotient evaluator, single-H, fewer
  point sets, trace and gas-checkpoint renders, the direct quotient lowering until it is merged,
  and the May 2026 Sepolia demo, which the current generator cannot reproduce.
