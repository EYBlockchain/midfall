# Abstract algebra, and the hash function as a parameter

The claim is equivalence with the Reference verifier and nothing about cryptographic soundness, so
the proofs need no concrete curve. Scalars are `ZMod r`, the groups and the pairing sit behind the
ArkLib-shaped interface the port already uses, the EIP-2537 precompiles are a named hypothesis
inhabited by a toy model, and Keccak is one abstract function shared by the Reference verifier's
transcript and the Yul builtin. The generator needs hash constants to be byte-identical, so it
takes the hash function as a parameter, is proved for every hash function, and is run with a
concrete Keccak.

## Considered Options

- **Mathlib only, dropping ArkLib.** Fewer dependencies. Rejected so that ArkLib's KZG theorems
  still apply if soundness comes into scope.
- **A real BLS12-381 instance** (ethereum/EthLib) that discharges the precompile hypothesis.
  Deferred; it can be added without touching the proofs.
- **A concrete Keccak in the theorems.** Rejected: it adds an assumption that the Yul builtin
  computes it and pulls kernel evaluation of hashes into proofs.

## Consequences

- The released theorem keeps the precompile hypothesis. The toy model shows it is satisfiable, not
  that the real curve satisfies it.
- "The concrete Keccak the generator is run with is the EVM's" is a named assumption. It fails
  closed: a wrong one would emit constants that differ from the Rust output.
- The Lean toolchain follows one pinned ArkLib revision, bumped deliberately.
