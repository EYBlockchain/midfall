import Midfall.Ir.PCode

/-!
# Midfall.Ir.Blocks.Comments.Helpers: the comments printed in the Yul helpers

## Purpose
The comment lines that `Midfall.Ir.Helpers` prints before and inside the helpers from `scalar_inv`
to `squeeze_to`, and the banner rule that several sections print. They are data, so that the
builders read as code. Each definition is the list of lines printed before one function or one
statement; its docstring says which and where it is in the deployed contract. They are `abbrev`s,
so that `simp` sees through them in the proofs about the printed text, as it did when the lines
were written in the builders. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `bar`: the banner rule (in `Midfall.Ir`, as before).
* `scalarInv`, `scalarInvZero`, `modexpFrame`: `scalar_inv`.
* `transcriptInit`, `transcriptEmpty`, `commonWord`: the first transcript helpers.
* `g1`, `g1Copy`: `common_uncompressed_g1`.
* `squeeze`, `squeezeReseed`, `squeezeSample`: `squeeze_to`.

## Main statements
None (data only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
Template `proofs/solidity-verifier/templates/partials/verifier/AssemblyHelpers.yul`. The line
numbers are those of the deployed `Halo2VerifierFee12345B8.sol` (deployed lines 313–425).
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- The banner rule of the main template (63 `=`). The banners of the helpers, of the VK load, of
    the transcript, of the quotient, of the Lagrange block, of the linearization and of the opening
    print it. -/
def bar : String := "==============================================================="

namespace Comments.Helpers

/-! ### `scalar_inv` -/

/-- Before `function scalar_inv`: the banner of the helpers section, then the comment on the
    function, whose first line is shifted by the include tag's four spaces (deployed lines
    313–321). -/
abbrev scalarInv : List Trivia :=
  [c' bar, c' "Helpers: modexp, transcript, EIP-2537 calls", c' bar, .blank,
   .shifted 4 "Inverse of a Fr scalar via modexp(x, r-2, r). The verifier",
   c' "calls this only after transcript absorption is complete, so it",
   c' "reuses the dead transcript buffer just below VK_MPTR instead of",
   c' "a fixed post-VK address that can collide with live PCS scratch",
   c' "when the VK payload becomes smaller."]

/-- Before the test that the scalar is not zero (deployed lines 323–324). -/
abbrev scalarInvZero : List Trivia :=
  [c' "Zero has no multiplicative inverse in Fr; callers rely on a",
   c' "revert here rather than a bogus modexp result."]

/-- Before the first store of the `modexp` frame (deployed lines 327–328). -/
abbrev modexpFrame : List Trivia :=
  [c' "EIP-198 modexp frame:",
   c' "  [base_len, exp_len, mod_len, base, exponent, modulus]"]

/-! ### The first transcript helpers -/

/-- Before `function transcript_init`: the comment on the transcript buffer (deployed lines
    339–348). -/
abbrev transcriptInit : List Trivia :=
  [.blank, c' "---------- Streaming Keccak256 transcript helpers ----------", c' "",
   c' "The transcript buffer lives at",
   c' "memory[TRANSCRIPT_MPTR..buf_len). On verifier entry it starts",
   c' "empty. Each common(input) appends raw bytes. squeeze_*(buf_len)",
   c' "computes one Keccak digest, reseeds the buffer with that",
   c' "32-byte digest, and samples a Fq element as",
   c' "uint256(digest_be) mod r.", .blank]

/-- Before `buf_len := TRANSCRIPT_MPTR` (deployed line 350). -/
abbrev transcriptEmpty : List Trivia :=
  [c' "Empty transcript buffer starts exactly at TRANSCRIPT_MPTR."]

/-- Before `function common_word` (deployed lines 353–355). -/
abbrev commonWord : List Trivia :=
  [.blank, c' "Append one 32-byte big-endian field/transcript word at the",
   c' "current end of the transcript buffer."]

/-! ### `common_uncompressed_g1` -/

/-- Before `function common_uncompressed_g1`: the encoding absorbed and its canonicality (deployed
    lines 360–390). -/
abbrev g1 : List Trivia :=
  [.blank, c' "Absorb a BLS12-381 G1 point in EIP-2537 padded",
   c' "uncompressed form (4 calldata words = 128 bytes:",
   c' "x_hi || x_lo || y_hi || y_lo, each coord = 16 zero",
   c' "pad bytes + 48 big-endian field bytes) into the",
   c' "transcript buffer at `buf_len`.", c' "",
   c' "Matches the patched `Hashable<Keccak256> for",
   c' "midnight_curves::G1Projective::to_input` in",
   c' "midnight-proofs, which now emits the same 128-byte form",
   c' "(`midfall/proofs/src/transcript/implementors.rs`). The",
   c' "previous emitter hashed the 48-byte ZCash compressed",
   c' "encoding instead and ran a 384-bit `lex(y) > lex(p − y)`",
   c' "ladder + identity flag fixup to derive the sign bit on",
   c' "the fly; switching to the uncompressed form drops that",
   c' "ladder entirely.", c' "",
   c' "Canonicality: reject non-zero bytes in the top 16 bytes",
   c' "of each `_hi` calldata word and reject coordinates",
   c' "outside Fp. Normalizing those bytes before hashing would",
   c' "make multiple calldata encodings share one transcript.", c' "",
   c' "This helper does not run an independent curve/subgroup",
   c' "check. Instead, ProtocolPlan::validate rejects generated",
   c' "plans where an absorbed proof commitment would not later be",
   c' "consumed by an EIP-2537 G1MSM or pairing path, and those",
   c' "precompiles perform the curve/subgroup validation.", c' "",
   c' "The point's uncompressed form remains in calldata; the",
   c' "call site is responsible for `calldatacopy`-ing it into",
   c' "memory afterwards if it needs the on-curve coordinates."]

/-- Before the `calldatacopy` of the point into the transcript buffer (deployed lines 407–409). -/
abbrev g1Copy : List Trivia :=
  [.blank, c' "Memcpy the 4 calldata words (128 bytes) verbatim",
   c' "into the keccak buffer."]

/-! ### `squeeze_to` -/

/-- Before `function squeeze_to` (deployed lines 414–416). -/
abbrev squeeze : List Trivia :=
  [c' "One Keccak finalization + reseed. Returns the new buffer",
   c' "cursor (= TRANSCRIPT_MPTR + 32) and stores the squeezed Fq at",
   c' "`mptr`."]

/-- Before the store of the digest at the start of the buffer (deployed line 419). -/
abbrev squeezeReseed : List Trivia :=
  [c' "Reseed: write the 32-byte digest at start of buffer."]

/-- Before the store of the challenge (deployed line 422). -/
abbrev squeezeSample : List Trivia :=
  [c' "Sample Fq as uint256(keccak_digest_be) mod r."]

end Comments.Helpers

end Midfall.Ir
