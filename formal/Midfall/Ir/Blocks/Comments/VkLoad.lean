import Midfall.Ir.Blocks.Comments.Helpers

/-!
# Midfall.Ir.Blocks.Comments.VkLoad: the comments printed in the key section

## Purpose
The comment lines that `Midfall.Ir.Blocks.VkLoad` prints: the banner of the key section, the
comments of the key check, of the header checks and of the calldata's shape, and the one before the
accumulator's early check. They are data, so that the builders read as code. Each definition is the
list of lines printed before one statement; its docstring says which and where it is in the
deployed contract. They are `abbrev`s, so that `simp` sees through them in the proofs about the
printed text, as it did when the lines were written in the builders. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `banner`: before the block.
* `keyCheck`, `keyCopy`: the key check and the key load.
* `header`: the header checks.
* `abiShape`, `calldataSize`, `abiStop`: the calldata's shape.
* `accPrecheck`: the accumulator's early check.

## Main statements
None (data only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
The line numbers are those of the deployed `Halo2VerifierFee12345B8.sol` (deployed lines 810–895).
-/
set_option autoImplicit false

namespace Midfall.Ir.Comments.VkLoad

/-- The banner of the key section, before its block (deployed lines 810–825). -/
abbrev banner : List Trivia :=
  [c' bar, c' "VK loading: either bake in the embedded VK bytes or fetch",
   c' "them from the linked AUTHORIZED_VK contract.", c' "",
   c' "This is the first verifier phase after helper definitions. Its",
   c' "job is to make the generated VK payload available at VK_MPTR in",
   c' "one canonical memory layout, regardless of whether this render",
   c' "embeds the VK directly or links a separate Halo2VerifyingKey",
   c' "contract.", c' "",
   c' "Later template partials treat VK_MPTR as already populated with:",
   c' "  - header words: vk_digest, domain data, accumulator metadata;",
   c' "  - BLS12-381 base points used by the final pairing;",
   c' "  - compact quotient VM constants/program bytes, when enabled;",
   c' "  - fixed and permutation commitments in 4-word G1 slots.", c' bar]

/-! ### The key check and the key load -/

/-- Before the check of the length and the hash of the key's code (deployed lines 827–835). -/
abbrev keyCheck : List Trivia :=
  [c' "Re-check the pinned VK dependency on every proof. The",
   c' "constructor check catches normal deployment mistakes, while",
   c' "this fresh check hardens forks or same-transaction edge",
   c' "cases where code at the authorized address could differ",
   c' "from the runtime originally pinned by this verifier.", c' "",
   c' "EXPECTED_VK_LENGTH includes the leading INVALID byte in the",
   c' "Halo2VerifyingKey runtime. EXPECTED_VK_CODEHASH_WORD is the",
   c' "full runtime hash, not only the payload hash."]

/-- Before the `extcodecopy` of the key (deployed lines 840–842). -/
abbrev keyCopy : List Trivia :=
  [c' "Runtime byte 0 is INVALID so direct calls cannot execute the",
   c' "payload. Copy from byte 1 into VK_MPTR to reconstruct the",
   c' "exact payload layout used by the embedded branch."]

/-! ### The header checks -/

/-- Before the first header check (deployed lines 844–849). -/
abbrev header : List Trivia :=
  [.blank, c' "Cross-check loaded VK header words against the verifier",
   c' "constants used by later parser, domain, and accumulator",
   c' "paths. Codehash pinning protects the external VK address;",
   c' "these checks catch generator drift before calldata parsing",
   c' "chooses a stale schema."]

/-! ### The calldata's shape -/

/-- Before the check of the proof's length (deployed lines 858–869). -/
abbrev abiShape : List Trivia :=
  [c' "", c' "The checks below validate the dynamic ABI envelope before the",
   c' "transcript parser starts walking raw calldata:",
   c' "  - proof bytes length equals the generated proof layout;",
   c' "  - instance array length equals the generated public input",
   c' "    count;",
   c' "  - total calldata length has no missing or trailing words.", c' "",
   c' "`success` is folded through `and` for consistency with later",
   c' "sections, then immediately enforced at the end of this block.",
   c' "A failure here means the verifier is not looking at the proof",
   c' "shape it was generated to parse."]

/-- Before the check of the calldata's size (deployed lines 872–874). -/
abbrev calldataSize : List Trivia :=
  [c' "Calldata must contain exactly the ABI selector, proof bytes,",
   c' "instance-array length, and generated number of instance",
   c' "words. Any trailing bytes fail closed."]

/-- Before the test of `success` that ends the block (deployed lines 879–880). -/
abbrev abiStop : List Trivia :=
  [c' "Stop before any transcript absorption if the ABI/proof shape",
   c' "is not exactly the generated one."]

/-! ### The accumulator's early check -/

/-- Before the call of `validate_public_accumulator` (deployed lines 883–895). -/
abbrev accPrecheck : List Trivia :=
  [c' "Fail malformed accumulator public inputs before transcript,",
   c' "quotient, PCS, and final pairing work. The late accumulator block",
   c' "only batches these already-validated G1 outputs into the final",
   c' "pairing equation.", c' "",
   c' "Accumulator validation decodes shifted public-input limbs into",
   c' "EIP-2537 G1 slots, checks canonical encodings, and routes points",
   c' "through G1MSM for curve/subgroup validation. Doing it here means",
   c' "invalid accumulator public inputs cannot influence transcript",
   c' "challenge derivation or waste gas in later quotient/PCS work.",
   c' "validate_public_accumulator returns a boolean to share the same",
   c' "success-plumbing style as other helper calls; this boundary is",
   c' "where the verifier converts failure to a revert."]

end Midfall.Ir.Comments.VkLoad
