# The proof stops at the emitted Solidity text

No Lean semantics of Solidity exists and solc is not verified, so the theorem is about the exact
emitted `.sol` text. Its assembly blocks are given meaning by the Yul semantics, and its Solidity
shell (selector dispatch, ABI decoding of `bytes` and `uint256[]`, constants, immutables,
constructor checks) by a small model of our own, which is trusted and tested against solc.

## Considered Options

- **The Yul that solc prints with `--ir`, per build.** Removes the shell model, but that text is
  solc's output, so it would be imported and checked for each build.
- **The deployed bytecode.** Needs per-build validation of solc's optimised output, which cannot be
  done once for all inputs.

## Consequences

- Trusted below the text: the shell model, the Yul semantics, the compiler as each deployer
  configures it (Nightfall: solc 0.8.35, via-IR for the verifier only), and the EVM.
- Statements about calls are made over linked deployments, where the authorised verifying-key
  address holds exactly the generated payload. No collision-resistance assumption on the code hash
  is needed. That contract code does not change after deployment is a stated modelling fact.
- The generator builds a syntax tree that keeps comments and whitespace. Printing is byte-exact,
  and a round-trip theorem, proved once, ties the text to the tree.
