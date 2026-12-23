import Midfall.Ir.PCode

/-!
# Midfall.Ir.Blocks.Comments.Accumulator: the comments printed in the accumulator's helpers

## Purpose
The comment lines that `Midfall.Ir.Blocks.Accumulator` prints before and inside the helpers that
decode and validate the public accumulator, kept as data so that the builders read as code. Each
definition is the list of lines printed before one function or one statement; its docstring says
which, and where it is in the deployed contract. The deployed contract has the point-pair encoding:
the comments of the point-and-scalar encoding and of the tail cite the template instead. They are
`abbrev`s, so that `simp` sees through them in the proofs about the printed text, as it did when
the lines were written in the builders. Layer 2 (`Ir`) of SPEC §5.3.

Where the text depends on the encoding, there is one definition for each; the builder chooses, as
it does for the code. The parts the encodings share are written once (`decodeHead`,
`decodeLayout`, `lhsScalarPtr`).

## Main definitions
* `decodeHead`, `decodeLayout`, `decodePointPair`, `decodePointAndScalar`: before the decoders.
* `mask`, `packed`, `limb`, `split`, `straddle`, `highLimb`: in `load_acc_coord_shifted`.
* `isPm1`: before `is_bls_p_minus_one`.
* `packing`, `packingWords`, `packingLastWord`, `packingBound`: `check_acc_coord_packing`.
* `coord`, `coordField`, `coordZero`, `coordCarry`, `coordHigh`: `load_acc_coord`.
* `pointPair`, `pointPairWords`, `pointPairZero`, `pointFlag`, `pointFlagWords`, `pointFlagBit`,
  `pointFlagIdentity`, `pointFlagZero`, `pointStore`: `load_acc_point`.
* `validate`, `limbBase`, `pointWordsPair`, `pointWordsFlag`, `accOffset`, `lhsScalarPtr`,
  `lhsLayoutPair`, `lhsLayoutFlag`, `scratch`: the start of `validate_public_accumulator`.
* `lhsScalarUnit`, `lhsRouteUnit`, `lhsScalarCarried`, `lhsIsId`, `lhsRoute`, `lhsMsm`: the left
  point's multiplication.
* `rhsPointPair`, `rhsCollapsed`, `rhsTail`, `rhsScalarPtr`, `pairPtr`: the right point.
* `rhsScalarUnit`, `rhsAdd`, `rhsScalarCarried`, `rhsKeep`, `nextPair`: its first pair.
* `tailStart`, `fixedScalar`, `fixedNegated`, `fixedZero`, `fixedAdvance`: the tail.
* `rhsMsmLen`, `rhsFold`, `rhsMsm`, `validateEnd`: the right side's multiplication.

## Main statements
None (data only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
Template `proofs/solidity-verifier/templates/partials/verifier/AccumulatorHelpers.yul`. The line
numbers are those of the deployed `Halo2VerifierFee12345B8.sol` (deployed lines 549–800).
-/
set_option autoImplicit false

namespace Midfall.Ir.Comments.Accumulator

/-! ### Before the decoders -/

/-- The first lines of the comment before the decoders; the first comment line is shifted by the
    include tag's four spaces (deployed lines 549–551). -/
abbrev decodeHead : List Trivia :=
  [.blank, .shifted 4 "---------- IVC accumulator public-input decoding ----------", c' ""]

/-- The last lines of the comment before the decoders, the layout of the public inputs; `point` is
    the line on the words of one point, which depends on the encoding (deployed lines 558–570). -/
abbrev decodeLayout (point : String) : List Trivia :=
  [c' "", c' "Public-input layout for one coordinate:",
   c' "  word 0: limb_0 | limb_1 << bits | ... up to limbs_per_word",
   c' "  word 1: next limbs, if any", c' "",
   c' "Public-input layout for one point:",
   c' point,
   c' "", c' "The limbs are little-endian in the represented integer even",
   c' "though calldata words are loaded as big 256-bit values. The loop",
   c' "below extracts each limb by shifting inside the packed word and",
   c' "reconstructs the full coordinate into the two-word EIP-2537",
   c' "representation expected by the BLS12-381 precompiles."]

/-- Before `function load_acc_coord_shifted`, for the point-pair encoding (template lines 1–34;
    deployed lines 549–570). -/
abbrev decodePointPair : List Trivia :=
  decodeHead ++
  [c' "The Moonlight wrap circuit constrains both accumulator points to",
   c' "be non-identity and exposes each one as its x and y coordinates,",
   c' "each through `AssignedField::as_public_input`: seven radix-2^56",
   c' "limbs of (coord - 1) are packed four-at-a-time into native field",
   c' "elements. There is no identity-flag word. Rebuild EIP-2537",
   c' "padded (x_hi, x_lo, y_hi, y_lo) words from that encoding."] ++
  decodeLayout "  x coordinate words, y coordinate words"

/-- Before `function load_acc_coord_shifted`, for the point-and-scalar encoding (template lines
    1–34). -/
abbrev decodePointAndScalar : List Trivia :=
  decodeHead ++
  [c' "`AssignedForeignPoint<BLS12-381>` exposes each base-field coordinate",
   c' "through `AssignedField::as_public_input`: seven radix-2^56 limbs of",
   c' "(coord - 1) are packed four-at-a-time into native field elements.",
   c' "The point's identity flag follows the y coordinate as its own",
   c' "public-input word. Rebuild EIP-2537 padded",
   c' "(x_hi, x_lo, y_hi, y_lo) words from that encoding."] ++
  decodeLayout "  x coordinate words, y coordinate words, identity flag word"

/-! ### `load_acc_coord_shifted` -/

/-- Before `let mask` (deployed lines 572–573). -/
abbrev mask : List Trivia :=
  [c' "Mask for one radix limb, e.g. 2^56 - 1 for the current",
   c' "BLS12-381 self-emulation parameters."]

/-- Before `let packed`, in the loop (deployed lines 576–577). -/
abbrev packed : List Trivia :=
  [c' "Limb words are little-endian packed inside each Fr", c' "public input."]

/-- Before `let limb` (deployed lines 579–581). -/
abbrev limb : List Trivia :=
  [c' "Select limb i from its packed field word. The mod/div",
   c' "pair maps a limb index to an intra-word limb slot and",
   c' "the calldata word containing it."]

/-- Before the test `lt(shift, 256)` (deployed lines 585–586). -/
abbrev split : List Trivia :=
  [c' "Split the reconstructed 384-bit coordinate into the",
   c' "EIP-2537 high/low words expected by the precompiles."]

/-- Before the overflow of a limb into `hi` (deployed lines 590–591). -/
abbrev straddle : List Trivia :=
  [c' "A limb can straddle the 256-bit low/high split.",
   c' "Move the overflow bits into hi."]

/-- Before the addition of a whole limb to `hi` (deployed line 596). -/
abbrev highLimb : List Trivia :=
  [c' "Once shift >= 256 the whole limb belongs to hi."]

/-! ### `is_bls_p_minus_one` -/

/-- Before `function is_bls_p_minus_one` (deployed lines 601–603). -/
abbrev isPm1 : List Trivia :=
  [.blank, c' "The shifted coordinate codec represents zero as p-1 before the",
   c' "final +1 below, so keep this sentinel explicit."]

/-! ### `check_acc_coord_packing` -/

/-- Before `function check_acc_coord_packing` (deployed lines 607–610). -/
abbrev packing : List Trivia :=
  [.blank, c' "Reject unused high bits in the packed public-input words. This",
   c' "makes each accumulator point encoding canonical before it reaches",
   c' "the precompile-based curve/subgroup validation."]

/-- Before `let coord_words` (deployed lines 613–614). -/
abbrev packingWords : List Trivia :=
  [c' "Number of packed native-field public-input words occupied by", c' "one coordinate."]

/-- Before `let remaining`, in the loop (deployed lines 617–619). -/
abbrev packingLastWord : List Trivia :=
  [c' "The final word may contain fewer than limbs_per_word",
   c' "limbs. Any unused high bits must be zero, otherwise the",
   c' "same coordinate would have multiple calldata encodings."]

/-- Before the bound on the packed word (deployed lines 627–628). -/
abbrev packingBound : List Trivia :=
  [c' "shl(used_bits, 1) == 2^used_bits. The packed word",
   c' "must be strictly less than that bound."]

/-! ### `load_acc_coord` -/

/-- Before `function load_acc_coord` (deployed lines 633–634). -/
abbrev coord : List Trivia :=
  [.blank, c' "Decode one shifted coordinate of a non-identity point."]

/-- Before the second argument of the `and` that tests the field bound, on lines of its own
    (deployed lines 640–641). -/
abbrev coordField : List String :=
  ["Coordinate must be in the BLS12-381 base field, i.e.",
   "<= p - 1 in split hi/lo form."]

/-- Before `hi := 0`, when the encoded value is `p - 1` (deployed line 647). -/
abbrev coordZero : List Trivia :=
  [c' "Shifted encoding maps p-1 back to zero."]

/-- Before `let next_lo`, the addition of one (deployed lines 652–653). -/
abbrev coordCarry : List Trivia :=
  [c' "All other coordinates are encoded as coord - 1, so add",
   c' "one back with carry into the high word."]

/-- Before the bound on the high word (deployed lines 658–661). -/
abbrev coordHigh : List Trivia :=
  [.blank, c' "EIP-2537 pads each 48-byte Fp coordinate to 64 bytes,",
   c' "so the high word must fit in its low 128 bits.",
   c' "This also catches impossible reconstructions above 384 bits."]

/-! ### `load_acc_point` -/

/-- Before `function load_acc_point`, for the point-pair encoding (deployed lines 664–669). -/
abbrev pointPair : List Trivia :=
  [.blank, c' "Decode a public accumulator point into an EIP-2537 4-word G1",
   c' "slot. This layout has no identity flag: the circuit constrains",
   c' "the point to be non-identity, so both coordinates are always",
   c' "decoded and the EIP-2537 infinity encoding is rejected. Points",
   c' "are curve/subgroup checked later by routing them through G1MSM."]

/-- Before `let limbs_per_word`, for the point-pair encoding (deployed line 671). -/
abbrev pointPairWords : List Trivia :=
  [c' "x and y occupy coord_words packed public-input words each."]

/-- Before `let decoded_zero`, for the point-pair encoding (deployed lines 683–686). -/
abbrev pointPairZero : List Trivia :=
  [c' "The coordinate codec maps encoded p-1 to decoded zero.",
   c' "EIP-2537 reserves affine (0,0) for the point at infinity,",
   c' "which the circuit never exposes here, so reject it rather",
   c' "than let G1MSM accept it as the identity."]

/-- Before `function load_acc_point`, for the point-and-scalar encoding (template lines 161–164). -/
abbrev pointFlag : List Trivia :=
  [.blank, c' "Decode a public accumulator point into an EIP-2537 4-word G1",
   c' "slot. Non-identity points are curve/subgroup checked later by",
   c' "routing them through G1MSM."]

/-- Before `let limbs_per_word`, for the point-and-scalar encoding (template lines 166–167). -/
abbrev pointFlagWords : List Trivia :=
  [c' "x and y occupy coord_words packed public-input words each;",
   c' "the identity flag word immediately follows y."]

/-- Before the test that the flag is a bit (template lines 171–172). -/
abbrev pointFlagBit : List Trivia :=
  [c' "The circuit constrains the flag as a bit. Anything else is a",
   c' "malformed public input rather than a non-identity point."]

/-- Before the stores of the identity, when the flag is set (template lines 177–182). -/
abbrev pointFlagIdentity : List Trivia :=
  [c' "When the flag is set the circuit leaves x and y",
   c' "unconstrained (\"can be anything\"), so they carry no",
   c' "meaning and must not be decoded or range-checked here.",
   c' "The proof itself still binds whatever words were",
   c' "supplied. EIP-2537 encodes G1 identity as four zero",
   c' "words: x_hi = x_lo = y_hi = y_lo = 0."]

/-- Before `let decoded_zero`, for the point-and-scalar encoding (template lines 198–201). -/
abbrev pointFlagZero : List Trivia :=
  [c' "The coordinate codec maps encoded p-1 to decoded",
   c' "zero. EIP-2537 reserves affine (0,0) for the point at",
   c' "infinity, so a decoded infinity is only valid when the",
   c' "identity flag word is set."]

/-- Before the four stores of the point, in both encodings (deployed lines 689–690). -/
abbrev pointStore : List Trivia :=
  [c' "Store the affine point in the exact precompile input",
   c' "layout: x_hi, x_lo, y_hi, y_lo."]

/-! ### The start of `validate_public_accumulator` -/

/-- Before `function validate_public_accumulator` (deployed lines 696–707). -/
abbrev validate : List Trivia :=
  [c' "Validate and prepare the public accumulator equation before the",
   c' "main transcript starts. This fails malformed public inputs early",
   c' "and writes ACC_LHS_MPTR / ACC_RHS_MPTR for final pairing batching.", c' "",
   c' "The accumulator public input represents an equality of two G1",
   c' "commitments used by the recursive KZG accumulator. This helper:",
   c' "  1. decodes carried public G1 points from shifted limbs;",
   c' "  2. forces every decoded point through EIP-2537 G1MSM so the",
   c' "     precompile validates curve/subgroup membership;",
   c' "  3. folds the RHS carried point and fixed-base scalar tail into",
   c' "     ACC_RHS_MPTR, leaving ACC_LHS_MPTR / ACC_RHS_MPTR ready for",
   c' "     randomized batching in FinalPairing.yul."]

/-- Before `let limb_base` (deployed lines 712–713). -/
abbrev limbBase : List Trivia :=
  [c' "The BLS12-381 self-emulation currently exposes Fp",
   c' "coordinates as 7 radix-2^56 limbs."]

/-- Before `let point_words`, for the point-pair encoding (deployed lines 717–718). -/
abbrev pointWordsPair : List Trivia :=
  [c' "One public point is its x and y coordinate words. This",
   c' "layout carries no identity flag word."]

/-- Before `let point_words`, for the point-and-scalar encoding (template lines 241–242). -/
abbrev pointWordsFlag : List Trivia :=
  [c' "One public point is its x and y coordinate words followed",
   c' "by the identity flag word."]

/-- Before `let acc_instance_ptr` (deployed lines 720–721). -/
abbrev accOffset : List Trivia :=
  [c' "acc_offset is generated from the VK/protocol shape and",
   c' "points into the ABI `instances` array."]

/-- The last two lines before `let lhs_scalar_ptr`, in both encodings (deployed lines 726–727). -/
abbrev lhsScalarPtr : List Trivia :=
  [c' "The scalar pointer is computed unconditionally; the rendered",
   c' "branch below decides whether to read it or use scalar 1."]

/-- Before `let lhs_scalar_ptr`, for the point-pair encoding (deployed lines 723–727). -/
abbrev lhsLayoutPair : List Trivia :=
  [.blank] ++
  [c' "LHS layout: point limbs (x,y) only. Point pairs carry no",
   c' "scalar word; the LHS scalar is an implicit one."] ++ lhsScalarPtr

/-- Before `let lhs_scalar_ptr`, for the point-and-scalar encoding (template lines 252–256). -/
abbrev lhsLayoutFlag : List Trivia :=
  [.blank] ++
  [c' "LHS layout: point limbs (x,y), identity flag, then the",
   c' "explicit LHS scalar word."] ++ lhsScalarPtr

/-- Before `let acc_scratch` (deployed lines 731–732). -/
abbrev scratch : List Trivia :=
  [c' "Shared scratch for one-pair LHS validation and the later",
   c' "variable-length RHS MSM."]

/-! ### The left point's multiplication -/

/-- Before `let lhs_scalar := 1`, for the point-pair encoding (deployed lines 735–736). -/
abbrev lhsScalarUnit : List Trivia :=
  [c' "Already-collapsed point-pair layout: carried scalars are", c' "implicit one."]

/-- Before the copy of the left point into the scratch, for the point-pair encoding (deployed lines
    738–741). -/
abbrev lhsRouteUnit : List Trivia :=
  [c' "Route the decoded LHS point through G1MSM with its",
   c' "implicit unit scalar; the precompile is the",
   c' "on-curve/subgroup validator for this public-input point.",
   c' "Identity points were already rejected by load_acc_point."]

/-- Before `let lhs_scalar`, read from calldata, for the point-and-scalar encoding (template lines
    270–271). -/
abbrev lhsScalarCarried : List Trivia :=
  [c' "Carried-scalar layout: the circuit exposes the scalar",
   c' "that multiplies the carried LHS point."]

/-- Before `pop(lhs_is_id)`, for the point-and-scalar encoding (template lines 284–285). -/
abbrev lhsIsId : List Trivia :=
  [c' "Identity status is useful for decoding checks above, but",
   c' "validation still goes through G1MSM for all points."]

/-- Before the copy of the left point into the scratch, for the point-and-scalar encoding (template
    lines 287–291). -/
abbrev lhsRoute : List Trivia :=
  [c' "Always route the decoded carried point through G1MSM,",
   c' "even for identity points and zero/one scalars. The",
   c' "precompile is the on-curve/subgroup validator for this",
   c' "public-input point; skipping it would let a malformed",
   c' "non-identity point hide behind scalar 0."]

/-- Before the call of the left side's multiplication, in both encodings (deployed lines
    745–747). -/
abbrev lhsMsm : List Trivia :=
  [c' "Single-pair MSM output overwrites ACC_LHS_MPTR with",
   c' "lhs_scalar * decoded_lhs. If lhs_scalar is one, this",
   c' "is also a curve/subgroup validation round-trip."]

/-! ### The right point -/

/-- Before `let rhs_instance_ptr`, for the point-pair encoding (deployed lines 752–755). -/
abbrev rhsPointPair : List Trivia :=
  [c' "RHS layout for this generated verifier is an already",
   c' "collapsed point pair: lhs point (x,y), rhs point (x,y).",
   c' "Neither point carries an identity flag, both carried scalars",
   c' "are implicit one, and there is no fixed-base scalar tail."]

/-- Before `let rhs_instance_ptr`, for the point-and-scalar encoding without a tail (template lines
    306–310). -/
abbrev rhsCollapsed : List Trivia :=
  [c' "RHS layout for this generated verifier is fully collapsed:",
   c' "point limbs (x,y), identity flag, scalar. There is no",
   c' "fixed-base scalar tail; fixed-base contributions were",
   c' "already folded into ACC_RHS by the circuit/native",
   c' "accumulator construction."]

/-- Before `let rhs_instance_ptr`, for the point-and-scalar encoding with a tail (template lines
    318–322). -/
abbrev rhsTail : List Trivia :=
  [c' "RHS layout for this generated verifier is partially",
   c' "collapsed: point limbs (x,y), identity flag, scalar, then",
   c' "fixed-base scalars in BTreeMap key order (`-G`, fixed_i, perm_i",
   c' "lexicographically by name). Each tail scalar is consumed",
   c' "below and appended to the RHS MSM with its generated base."]

/-- Before `let rhs_scalar_ptr`, for the point-and-scalar encoding (template lines 330–332). -/
abbrev rhsScalarPtr : List Trivia :=
  [c' "RHS scalar, when present, immediately follows the RHS point",
   c' "limbs and identity flag. The fixed-base scalar tail starts",
   c' "after it."]

/-- Before `let acc_pair_ptr` (deployed lines 759–760). -/
abbrev pairPtr : List Trivia :=
  [c' "acc_pair_ptr appends (G1, scalar) pairs into acc_scratch for",
   c' "one final RHS MSM."]

/-! ### The first pair of the right side's multiplication -/

/-- Before `let rhs_scalar := 1`, for the point-pair encoding (deployed line 763). -/
abbrev rhsScalarUnit : List Trivia :=
  [c' "Implicit unit scalar for already-collapsed point pairs."]

/-- Before the copy of the right point, for the point-pair encoding (deployed lines 765–767). -/
abbrev rhsAdd : List Trivia :=
  [c' "Add the carried RHS point to the MSM input with its",
   c' "implicit unit scalar so EIP-2537 validates it before it",
   c' "reaches the pairing batch."]

/-- Before `let rhs_scalar`, read from calldata, for the point-and-scalar encoding (template line
    346). -/
abbrev rhsScalarCarried : List Trivia :=
  [c' "Explicit carried RHS scalar."]

/-- Before the copy of the right point, for the point-and-scalar encoding (template lines
    358–361). -/
abbrev rhsKeep : List Trivia :=
  [c' "Keep the carried RHS point in the MSM input even when",
   c' "it is encoded as identity or has scalar 0/1, so EIP-2537",
   c' "validates every decoded public accumulator point before",
   c' "it can affect, or be erased from, the pairing batch."]

/-- Before the step of `acc_pair_ptr` past the right point's pair (deployed line 770). -/
abbrev nextPair : List Trivia :=
  [c' "Move to the next (G1, scalar) pair slot."]

/-! ### The tail -/

/-- Before `let fixed_scalar_ptr`, when there is a tail (template line 370). -/
abbrev tailStart : List Trivia :=
  [c' "Fixed-base tail starts after the explicit RHS scalar."]

/-- Before the read of scalar `t` of the tail, whose base is at the address written `base` in the
    key (template lines 378–380). -/
abbrev fixedScalar (t : Nat) (base : String) : List Trivia :=
  [c' s!"Generated fixed-base scalar {t}. The",
   c' "corresponding base point is embedded in verifier memory at",
   c' (base ++ ".")]

/-- Before the negation of a scalar of the tail (template lines 383–384). -/
abbrev fixedNegated : List Trivia :=
  [c' "Some accumulator bases are represented with a negated scalar",
   c' "so the MSM can reuse the generated positive base point."]

/-- Before the copy of a base of the tail, when its scalar is not 0 (template lines 388–389). -/
abbrev fixedZero : List Trivia :=
  [c' "Zero scalars do not need a pair in the RHS MSM. Nonzero",
   c' "tail scalars append their generated fixed base."]

/-- Before the step of `fixed_scalar_ptr` (template lines 394–395). -/
abbrev fixedAdvance : List Trivia :=
  [c' "Advance to the next public tail scalar regardless of whether",
   c' "this one was zero and omitted from the MSM input."]

/-! ### The right side's multiplication -/

/-- Before `let acc_msm_len` (deployed lines 773–775). -/
abbrev rhsMsmLen : List Trivia :=
  [c' "Total byte length of the appended RHS MSM input pairs. This",
   c' "is at least one pair because the carried RHS point is always",
   c' "appended; keep the guard for synthetic render configurations."]

/-- Before the test of `out`, inside the test of `acc_msm_len` (deployed lines 778–780). -/
abbrev rhsFold : List Trivia :=
  [c' "Fold the carried RHS point and any generated fixed-base",
   c' "tail into ACC_RHS_MPTR. The later final pairing block",
   c' "randomizes this equation together with the KZG pairing."]

/-- Before the call of the right side's multiplication (deployed lines 782–787). -/
abbrev rhsMsm : List Trivia :=
  [c' "Output overwrites ACC_RHS_MPTR with:",
   c' "  rhs_scalar * carried_rhs",
   c' "+ sum_i fixed_scalar_i * fixed_base_i", c' "",
   c' "The precompile also validates every nonzero fixed",
   c' "base embedded by codegen and the carried RHS point."]

/-- After the last statement of `validate_public_accumulator` (deployed lines 799–800). -/
abbrev validateEnd : List Trivia :=
  [c' "The caller checks `out` and reverts before transcript work if",
   c' "any decode, canonicality, or precompile validation failed."]

end Midfall.Ir.Comments.Accumulator
