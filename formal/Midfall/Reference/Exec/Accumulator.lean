import Midfall.Reference.Common.Bytes
import Midfall.Reference.Common.Codec
import Midfall.Reference.Common.Curve
import Midfall.Spec.Assumptions.Pairing
import Midfall.Spec.Assumptions.Codec
import Midfall.Reference.Exec.Arith
import Midfall.Reference.Exec.Error
import Midfall.Reference.Exec.Features
import Midfall.Reference.Exec.Kzg.Msm
import Midfall.Reference.Exec.Kzg.Params
import Midfall.Reference.Exec.Kzg.Utils
import Midfall.Reference.Exec.Query

/-!
# Midfall.Reference.Exec.Accumulator: the off-circuit KZG accumulator and its public-input codec

## Purpose
Ports the off-circuit accumulator of the circuits crate (`Accumulator`, its MSM type `Msm`,
`check`, `from_dual_msm`, `accumulate` and the public-input encoding `as_public_input`), the
accumulator encoding of the Solidity generator (`AccumulatorEncoding`), and the contract's
reader of one accumulator coordinate (`decodeAccCoord`, a port of the template function
`load_acc_coord`). Reference layer: the Rust verifier as Lean functions (docs/SPEC.md §2.3,
§3). The accumulator part of the verdict, `accumulatorOk` in
`Midfall/Reference/AccumulatorVerdict.lean`, is built on `KzgAcc.check`, `AccMsm`, the
fixed-base names and the coordinate codec of this file, and proves its round trips with the
lemmas here. Also imported by `Reference/Verdict.lean` (`frWord`), `Reference/Calldata/Codec.lean`
and `Spec/Input.lean`; `Spec/Exclusions.lean` uses `KzgAcc` and `accPairingBatchDomainTag`.

Two scalars batch the accumulator with the proof, and they differ. Rust's
`Accumulator::accumulate` derives `r` from a Poseidon sponge over the accumulators' public
inputs and truncates its powers under `truncated-challenges` (`accumulator.rs:223-239`). The
contract derives `alpha = keccak256(tag || kzg_rhs || kzg_lhs || acc_rhs || acc_lhs) mod r`,
with 0 replaced by 1, and does not truncate it (`FinalPairing.yul:16-28`). The sponge is not
ported: `KzgAcc.accumulate` takes its scalar as an argument, and the contract's derivation is
`batchAlpha` in `Spec/Exclusions.lean`. The verdict does not batch: it applies Rust's
`Accumulator::check` to the accumulator alone (docs/SPEC.md §2.3, `accumulatorOk`). The
contract also routes every decoded accumulator point through the EIP-2537 G1MSM precompile,
which checks curve and subgroup membership on points Rust never validates
(`AccumulatorHelpers.yul:219-226`, `:293-301`, `:403-423`).

## Main definitions
* `accLimbBits`, `accLimbs`, `accFpModulus`, `accFpHi`, `accFpMinusOneLo`,
  `accPairingBatchDomainTag`: the limb shape (7 limbs of 56 bits), the base-field modulus and
  its two-word split, and the pairing-batch domain tag
  (`proofs/solidity-verifier/src/lowering/layout/mod.rs:128-161`, `Constants.sol:176-177`).
* `AccumulatorEncodingKind`, `AccumulatorEncoding` and its `new`, `pointPair`,
  `limbsPerInstance`, `coordinateWords`, `limbShapeOk`: the generator's accumulator
  configuration (`proofs/solidity-verifier/src/api.rs:44-118`, `:159-194`).
* `biToLimbs`, `biFromLimbs`, `encodeAccCoordWords`: the foreign-field encoder of one
  coordinate (`circuits/src/field/foreign/util.rs:81-106`, `field_chip.rs:124-139`).
* `checkAccCoordPacking`, `loadAccCoordShifted`, `isBlsPMinusOne`, `decodeAccCoord`: the
  contract's reader of one coordinate (`AccumulatorHelpers.yul:35-127`).
* `coordOfEip`, `frWord`: a coordinate of an EIP-2537 point as a number, and the 256-bit word
  of a scalar.
* `AccMsm` with `new`, `fromTerms`, `lookupFixedBase`, `eval`, `evalChecked`,
  `accumulateWithR`, `collapse`, `asPublicInputPoint`, `asPublicInput`: the circuits crate's
  off-circuit `Msm` (`circuits/src/verifier/msm.rs:40-221`); `accMapInsert`,
  `accMapInsertAdd`: its `BTreeMap` as a name-sorted array.
* `fixedCommitmentName`, `permCommitmentName`, `fixedBaseNames`: the fixed-base names
  (`circuits/src/verifier/mod.rs:89-97`, `:135-160`).
* `KzgAcc` with `new`, `fromDualMsm`, `check`, `trivial`, `collapse`, `fullyCollapse`,
  `accumulate`, `asPublicInput`, and `encodeAccInstances`: the off-circuit `Accumulator`
  (`circuits/src/verifier/accumulator.rs:64-261`).
* `accGenX`, `accGenY` and the `acc…Kats_ok` Booleans: known-answer checks, run by
  `#guard`.

## Main statements
* `frWord_toNat`, `frWord_toNat_lt`, `natCast_frWord_toNat`: the word of a scalar reads back
  as the scalar, when the modulus is below 2^256.
* `evalChecked_eq_ok`, `evalChecked_of`: the checked MSM evaluation, when it succeeds, is the
  value `eval`, and it succeeds when every fixed-base name is present and the bases and
  scalars have the same length.
* `biFromLimbs_biToLimbs`: splitting a number into limbs and packing them back gives the
  number, when it fits the limbs.
* `eipCoordFrame`, `eipFrame`, `coordOfEip_frame`: the two 256-bit words the contract builds
  for a coordinate are the 16 zero bytes and 48 big-endian bytes of the EIP-2537 form, and
  `coordOfEip` reads the coordinates back from that form.
* `loadAccCoordShifted_encode`, `encodeAccCoordWords_packingOk`: for the 7 by 56 shape, the
  contract's limb loader returns the shifted value the encoder packed, and the encoder's words
  pass the packing check.
* `decodeAccCoord_accepts_of_lt`, `isBlsPMinusOne_at_pred`, `isBlsPMinusOne_ne_of_lt_pred`:
  the range check accepts every value below the modulus; the sentinel test fires at the
  modulus minus one and nowhere below.
* `decodeAccCoord_encode`: for the 7 by 56 shape, reading the encoder's words of a coordinate
  below the modulus returns that coordinate, as its two-word split.
* `decodeAccCoord_congr`: the coordinate reader depends only on the words of its own block.
* `encodeAccCoordWords_size`, `AccMsm.asPublicInputPoint_size`, `encodeAccInstances_collapsed`,
  `getD_append_offset`, `toList_eq_range_getD`: the sizes and the block layout of the encoded
  public inputs of a collapsed accumulator, and index transfers used by the round trips of
  `AccumulatorVerdict.lean`.
* The `…_witness` and `…_needs_…` theorems: each main lemma holds on a concrete input, and
  fails on a concrete input without the hypothesis named.

## Proof strategy
Limb codec: positional notation (`ofLowDigits`) is the common form. `biFromLimbs` and the
loader's sum are both rewritten to it (`biFromLimbs_eq_ofLowDigits`,
`foldl_range_add_pow_eq_ofLowDigits`), and `ofLowDigits_digit` reads one digit back. For the
7 by 56 shape `encodeAccCoordWords_core` computes the two emitted words as the two limb chunks
of the shifted value; the loader identity and the packing check are read off it.

Range check: it is stated as the contract states it, a comparison of `(hi, lo)` against the
split of `p - 1`. Moving between `v < p` and a comparison of high words with the generic
division lemmas exceeds the kernel's recursion limit here, because their divisor is a 2^256
numeral; the proof instead uses closed equations about the split of `p` (`plimb_split` and
the other `plimb_…` lemmas, each a `decide`) and only `Nat.div_add_mod` and
`Nat.div_lt_of_lt_mul` at the literal `2 ^ 256`. `simp` evaluates `2 ^ 256` while normalising
a `decide` goal, so a hypothesis stated with the unevaluated power stops matching; the Bool
read-backs therefore use `simp only [decide_eq_true_eq]` (or `not_decide`). Statements that
need `2 ^ 384` evaluated raise `exponentiation.threshold` locally.

## Assumptions
* The batching scalar of `KzgAcc.accumulate` is an argument; Rust's Poseidon sponge is not
  ported (docs/port-audit.md review table, `KzgAcc.accumulate`; docs/reference-port-inventory.md
  §8).
* The curve enters only through `G1Codec` (the EIP-2537 form of a point) and
  `AdmissiblePairing` (the identity test and the pairing). `accFpModulus` is
  `Midfall.Assumptions.pBase` (`Spec/Assumptions/Pairing.lean`).
* `asPublicInputPoint` reads coordinates from `G1Codec.toEip`; that this form is the 16 zero
  bytes and 48 big-endian bytes of each coordinate is the law `G1CodecLaws.eipShape`
  (`Spec/Assumptions/Codec.lean`), a hypothesis of the theorems that need it.
* Rust panics that are not on the verdict path are recorded where they are ported
  (docs/port-audit.md F11).

## References
docs/SPEC.md §2.3 (`accumulatorOk`), §3. Rust: `circuits/src/verifier/accumulator.rs:64-261`,
`circuits/src/verifier/msm.rs:40-221`, `circuits/src/verifier/mod.rs:89-160`,
`circuits/src/field/foreign/field_chip.rs:124-139`, `circuits/src/ecc/foreign/ecc_chip.rs:
222-239`, `circuits/src/field/foreign/util.rs:78-106`, `aggregation/src/ivc/verifier.rs:55-151`,
`proofs/solidity-verifier/src/api.rs:14-240`, `proofs/solidity-verifier/src/lowering/layout/
mod.rs:128-161`; templates `proofs/solidity-verifier/templates/partials/verifier/
AccumulatorHelpers.yul`, `FinalPairing.yul`, `Constants.sol`. docs/port-audit.md F11, G5d,
"Known items", "Item 4" and the review table rows for `Exec/Accumulator.lean`. Port
conventions R1 to R10: module docstring of `Midfall/Reference/Exec/Arith.lean`.
-/

namespace Midfall.Halo2

-- Only p is a file-level variable: it is pinned by every signature that mentions
-- `Fr p`. The group binders are written out per declaration, exactly as in
-- Exec/Kzg/Msm.lean, because Lean threads a `variable` into a declaration only
-- when the signature pins it and G₂/Gₜ are phantoms.
variable {p : ℕ} [Fact (Nat.Prime p)]


/-! ## 1. The public-input layout constants

The contract's accumulator decoder is hard-wired to Midnight's BLS12-381
self-emulation: seven radix-2^56 limbs per base-field coordinate, four limbs
packed per native scalar word, one identity-flag word per point, and two
carried scalars in the point-and-scalar layout. Only the limb shape is kept as
constants here; the word counts the verdict uses are in `Reference.readAccA` /
`readAccB` (Reference/AccumulatorVerdict.lean) and `Spec.accPayloadWords`
(Spec/Supported.lean). -/

/-- rust: proofs/solidity-verifier/src/lowering/layout/mod.rs:136
    (accumulator::LIMB_BITS), and api.rs:86 (SUPPORTED_NUM_LIMB_BITS). -/
def accLimbBits : Nat := 56

/-- rust: proofs/solidity-verifier/src/lowering/layout/mod.rs:137
    (accumulator::LIMBS), and api.rs:84 (SUPPORTED_NUM_LIMBS). -/
def accLimbs : Nat := 7

/-- The BLS12-381 base-field modulus. The accumulator limb codec is the only
    place in Exec that needs Fp rather than Fr, because the shifted-limb layout
    encodes and range-checks base-field coordinates. It is taken from
    `Midfall.Assumptions.pBase` (Spec/Assumptions/Pairing.lean) rather than
    restated here: a modulus typed into a second file can be the wrong curve's,
    and the BLS12-381 and BLS12-377 moduli are easy to confuse. -/
def accFpModulus : Nat := Midfall.Assumptions.pBase

/-- rust: templates/partials/verifier/Constants.sol:176 (BLS_P_HI), i.e. the
    high word of p in the EIP-2537 two-word split. -/
def accFpHi : Nat := accFpModulus / 2^256

/-- rust: templates/partials/verifier/Constants.sol:177 (BLS_P_MINUS_ONE_LO),
    the low word of p - 1. -/
def accFpMinusOneLo : Nat := (accFpModulus - 1) % 2^256

/-- rust: proofs/solidity-verifier/src/lowering/layout/mod.rs:149-150
    (PAIRING_BATCH_DOMAIN_TAG_HEX). The Rust comment at :148 says "right-padded
    to one EVM word", which is wrong about the value: this is a 29-byte numeric
    literal - ASCII "pairing-batch-acc-kzg" followed by eight zero bytes - and
    `mstore` (FinalPairing.yul:19) left-pads it, so the word actually hashed
    into alpha is `00 00 00 || "pairing-batch-acc-kzg" || 00*8`, not
    right-padded ASCII. A reimplementation that right-pads disagrees with the
    deployed verifier on every accept/reject decision. The one user on the
    verdict path is `batchPreimage` (Spec/Exclusions.lean). -/
def accPairingBatchDomainTag : Word256 :=
  BitVec.ofNat 256 0x70616972696e672d62617463682d6163632d6b7a670000000000000000

/-! ## 2. `AccumulatorEncoding`: the generator config that `Spec.AccSupported`
(Spec/Supported.lean) quantifies over.

Rust's word-count functions (`point_words`, `point_pair_words`, `has_carried_scalars`,
`fixed_payload_words`, `fully_collapsed_public_input_words`, `fixed_scalar_count`,
api.rs:120-213) are not ported here; the word counts the verdict uses are in
`Reference.readAccA` / `readAccB` and `Spec.accPayloadWords`. What is here is the
limb shape the coordinate codec below needs. -/

/-- rust: proofs/solidity-verifier/src/api.rs:56-68 (enum
    AccumulatorEncodingKind). Variant order is the source order (rule R1). -/
inductive AccumulatorEncodingKind where
  /-- rust: api.rs:59-61 (PointAndScalar): lhs point, lhs scalar, rhs point,
      rhs scalar, then an optional fixed-base scalar tail. -/
  | pointAndScalar
  /-- rust: api.rs:62-67 (PointPair): already-collapsed lhs point, rhs point,
      both carried scalars implicitly one, no tail accepted. -/
  | pointPair
  deriving BEq

/-- rust: proofs/solidity-verifier/src/api.rs:44-54 (struct AccumulatorEncoding).
    Field order is the Rust order (rule R1). `kind` is Rust `pub(crate)`. -/
structure AccumulatorEncoding where
  /-- rust: offset - public-input index the accumulator tail starts at. -/
  offset : Nat
  /-- rust: num_limbs -/
  numLimbs : Nat
  /-- rust: num_limb_bits -/
  numLimbBits : Nat
  /-- rust: kind -/
  kind : AccumulatorEncodingKind

namespace AccumulatorEncoding

/-- rust: api.rs:93-101 (AccumulatorEncoding::new). -/
def new (offset numLimbs numLimbBits : Nat) : AccumulatorEncoding :=
  { offset, numLimbs, numLimbBits, kind := .pointAndScalar }

/-- rust: api.rs:103-112 (AccumulatorEncoding::point_pair). -/
def pointPair (offset numLimbs numLimbBits : Nat) : AccumulatorEncoding :=
  { offset, numLimbs, numLimbBits, kind := .pointPair }

/-- rust: api.rs:116 (`limbs_per_instance`, computed inside `coordinate_words`),
    and layout/mod.rs:139 (`LIMBS_PER_WORD`, the value the Yul renders). Two
    sources of one number: the Rust derives it from `Fr::CAPACITY = 254`, the
    layout states it. `max 1` keeps a zero limb width from being a division by
    zero in Lean where Rust would panic; `limbShapeOk` rejects any limb width
    other than 56 anyway. -/
def limbsPerInstance (enc : AccumulatorEncoding) : Nat :=
  max 1 (254 / enc.numLimbBits)

/-- rust: api.rs:114-118 (coordinate_words, private, hence ported per R1):
    `num_limbs.div_ceil(limbs_per_instance)`. -/
def coordinateWords (enc : AccumulatorEncoding) : Nat :=
  divCeil enc.numLimbs enc.limbsPerInstance

/-- The limb-shape half of `validate_for_num_instances` (api.rs:166-180), factored
    out because `fully_collapsed_public_input_words` (api.rs:159-162) reaches it through the
    `usize::MAX` stand-in for "no length bound" - which in Lean, where `Nat` is
    unbounded, is simply "do not check the length". -/
def limbShapeOk (enc : AccumulatorEncoding) : Bool :=
  enc.numLimbs == accLimbs && enc.numLimbBits == accLimbBits

end AccumulatorEncoding


/-! ## 3. The foreign-field limb codec

`AssignedField::as_public_input` (circuits/src/field/foreign/field_chip.rs:130-139)
is the encoder and `load_acc_coord` (AccumulatorHelpers.yul:98-127) is the
decoder. The exact layout, read off both sides:

* one coordinate `c` is represented by `v = (c - 1) mod p` - the subtraction is
  in the *foreign* field, so `c = 0` becomes `v = p - 1`, which is the sentinel
  the decoder maps back to zero (field_chip.rs:131 "We shift the value of x by 1
  for the unique-zero representation"; AccumulatorHelpers.yul:66-70, :109-121);
* `v` is split into `num_limbs` little-endian limbs of `num_limb_bits` bits
  (`bi_to_limbs`, util.rs:81-100);
* consecutive limbs are packed little-endian into groups of `limbs_per_word`
  and each group becomes one native field element (`bi_from_limbs`,
  util.rs:104-106, applied per `chunks` slice, field_chip.rs:134-138);
* so one BLS12-381 coordinate is two words: word 0 holds limbs 0..3 (224 bits
  used, 32 bits must be zero) and word 1 holds limbs 4..6 (168 bits used, 88
  bits must be zero). The decoder enforces exactly that
  (`check_acc_coord_packing`, yul:72-96), which is what makes the encoding
  canonical - without it the same coordinate has many calldata encodings.

The contract reconstructs the 384-bit value by splitting it into the EIP-2537
`(hi, lo)` pair as it goes, including the straddle case where limb 4 spans the
256-bit boundary (yul:49-62). Summing the limbs and splitting once at the end is
the same integer; the port sums and splits, and says so at each site. -/

/-- rust: circuits/src/field/foreign/util.rs:81-100 (bi_to_limbs).

    The Rust loop is `div_rem` repeated, i.e. limb `i` is `v / base^i % base`,
    which is what the port computes directly; `List.range` preserves the
    ascending order the Rust pushes in.

    Rule R4 panic site: util.rs:93-98 panics when the leftover quotient is nonzero,
    i.e. when `v >= base^nb_limbs`. The port drops the overflow instead of
    panicking. Unreachable for its only caller: a coordinate is below `p < 2^381`
    and the layout is `7 * 56 = 392` bits. -/
def biToLimbs (numLimbs numLimbBits : Nat) (v : Nat) : Array Nat :=
  (List.range numLimbs).map (fun i => v / 2 ^ (numLimbBits * i) % 2 ^ numLimbBits) |>.toArray

/-- rust: circuits/src/field/foreign/util.rs:102-106 (bi_from_limbs):
    `limbs.iter().rev().fold(0, |acc, limb| acc * base + limb)`, i.e. the limbs
    are little-endian. The reverse is kept explicitly rather than folded away,
    because the limb order is exactly what a port can silently get backwards. -/
def biFromLimbs (numLimbBits : Nat) (limbs : Array Nat) : Nat :=
  (limbs.toList.reverse).foldl (fun acc l => acc * 2 ^ numLimbBits + l) 0

/-- rust: circuits/src/field/foreign/field_chip.rs:126-139
    (Instantiable::as_public_input for AssignedField), one coordinate. -/
def encodeAccCoordWords (enc : AccumulatorEncoding) (c : Nat) : Array Word256 :=
  let v := (c + accFpModulus - 1) % accFpModulus
  let limbs := biToLimbs enc.numLimbs enc.numLimbBits v
  let lpw := enc.limbsPerInstance
  (List.range enc.coordinateWords).map (fun j =>
    -- Rust `chunks(nb_limbs_per_batch)`: the last chunk is short, and
    -- `Array.extract` clamps the same way.
    BitVec.ofNat 256 (biFromLimbs enc.numLimbBits (limbs.extract (j * lpw) ((j + 1) * lpw)))) |>.toArray

/-- rust: AccumulatorHelpers.yul:72-96 (check_acc_coord_packing). Rejects any
    unused high bit in a packed word, so each coordinate has exactly one
    encoding. `src` is a *word* index into the instance array, not a byte
    pointer: the Yul's `add(src, mul(word_idx, 0x20))` is `src + word_idx`
    here. -/
def checkAccCoordPacking (enc : AccumulatorEncoding) (inst : Array Word256) (src : Nat) : Bool :=
  (List.range enc.coordinateWords).all fun wordIdx =>
    let remaining := enc.numLimbs - wordIdx * enc.limbsPerInstance
    let limbsInWord := min enc.limbsPerInstance remaining
    let usedBits := limbsInWord * enc.numLimbBits
    -- yul:90-94 only constrains a word when its used bits do not fill the word.
    if usedBits < 256 then (inst.getD (src + wordIdx) 0).toNat < 2 ^ usedBits else true

/-- rust: AccumulatorHelpers.yul:35-64 (load_acc_coord_shifted): the value the
    limbs represent, before the sentinel handling. The Yul accumulates into a
    `(hi, lo)` pair with an explicit straddle case at :53-57; the sum of
    `limb_i * 2^(bits*i)` is the same integer, and `decodeAccCoord` splits it. -/
def loadAccCoordShifted (enc : AccumulatorEncoding) (inst : Array Word256) (src : Nat) : Nat :=
  (List.range enc.numLimbs).foldl (fun acc i =>
    let packed := (inst.getD (src + i / enc.limbsPerInstance) 0).toNat
    let limb := packed / 2 ^ (enc.numLimbBits * (i % enc.limbsPerInstance)) % 2 ^ enc.numLimbBits
    acc + limb * 2 ^ (enc.numLimbBits * i)) 0

/-- rust: AccumulatorHelpers.yul:68-70 (is_bls_p_minus_one). -/
def isBlsPMinusOne (hi lo : Nat) : Bool := hi == accFpHi && lo == accFpMinusOneLo

/-- rust: AccumulatorHelpers.yul:98-127 (load_acc_coord). Returns the decoded
    coordinate as the EIP-2537 `(hi, lo)` pair the precompiles want.

    The three rejections (the Yul conjoins them into one `ok` flag):
    * unused high bits in a packed word (yul:100 via :72-96);
    * the reconstructed value above `p - 1` (yul:102-107), written exactly as the
      contract writes it, i.e. as a `(hi, lo)` comparison against
      `BLS_P_HI`/`BLS_P_MINUS_ONE_LO` rather than as `v < p`;
    * a high word that does not fit the EIP-2537 48-byte coordinate (yul:126).
      The Yul tests the high word after the `+1` below, the port before it; given
      the range check both hold, since `p < 2^381`. It is kept because the
      contract has it and a wrong limb count would trip it first.

    Then the sentinel: `v = p - 1` decodes to 0, everything else decodes to
    `v + 1` with the carry into `hi` (yul:109-121, where
    `hi := add(hi, lt(next_lo, lo))` is the carry). -/
def decodeAccCoord (enc : AccumulatorEncoding) (inst : Array Word256) (src : Nat) :
    Option (Nat × Nat) := do
  let v := loadAccCoordShifted enc inst src
  let hi := v / 2^256
  let lo := v % 2^256
  -- yul:106 `or(lt(hi, BLS_P_HI), and(eq(hi, BLS_P_HI), iszero(gt(lo, ...))))`
  let inField := hi < accFpHi || (hi == accFpHi && ! (lo > accFpMinusOneLo))
  if ! (checkAccCoordPacking enc inst src) then none
  else if ! (inField && hi < 2^128) then none
  else if isBlsPMinusOne hi lo then some (0, 0)
  else some ((v + 1) / 2^256, (v + 1) % 2^256)

/-- The i-th coordinate of a 128-byte EIP-2537 padded point, as a natural.
    `Midfall.G1Codec.toEip` is `16 zero bytes || x_BE(48) || 16 zero bytes ||
    y_BE(48)` (Common/Codec.lean, rust:
    proofs/src/transcript/implementors.rs:283-299), so coordinate `i` starts at
    byte `16 + 64*i`. A short buffer reads as 0, which is what the all-zero
    identity encoding gives anyway. -/
def coordOfEip (b : Bytes) (i : Nat) : Nat :=
  match bytesTake b (16 + 64 * i) 48 with
  | some s => bytesToNatBE s
  | none => 0

/-- The canonical 256-bit word carrying a scalar. The contract reads raw calldata
    words and rejects any public-input word at or above `r`
    (TranscriptProofParser.yul:63), and `Fr p = ZMod p` cannot represent such a
    word. Encoding a decoded scalar therefore goes through this cast, and the
    rejection is only visible where words, not field elements, are read. -/
def frWord (x : Fr p) : Word256 := BitVec.ofNat 256 x.val

/-- The scalar word reads back. `frWord` truncates mod `2^256`, and `x.val` is already
    below `p`, so under `hp : p < 2^256` the truncation is a no-op and the word's `toNat`
    is the field element's canonical representative. Used by the accumulator round trips
    of AccumulatorVerdict.lean, which read words as numbers and cast them back. -/
theorem frWord_toNat (hp : p < 2 ^ 256) (x : Fr p) : (frWord x).toNat = x.val := by
  unfold frWord
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt x) hp)

/-- The word of a scalar is below `p`, when `p < 2^256`. A reader that rejects words at or
    above `p` and casts the rest therefore accepts every encoded scalar. -/
theorem frWord_toNat_lt (hp : p < 2 ^ 256) (x : Fr p) : (frWord x).toNat < p := by
  rw [frWord_toNat hp x]
  exact ZMod.val_lt x

/-- The word of a scalar, read as a number and cast back to the field, is the scalar,
    when `p < 2^256`. -/
theorem natCast_frWord_toNat (hp : p < 2 ^ 256) (x : Fr p) :
    ((frWord x).toNat : Fr p) = x := by
  rw [frWord_toNat hp x]
  simp


/-! ## 4. `AccMsm`: the accumulator's MSM shape

`circuits/src/verifier/msm.rs:40-182` is a *different* Rust type from
`proofs/src/poly/kzg/msm.rs`'s `MSMKZG`, so it gets its own Lean type rather
than being folded into the one in Exec/Kzg/Msm.lean. The name is prefixed
because `Msm` alone would collide with the module's subject; the Rust name is
recorded at every def. -/

/-- rust: circuits/src/verifier/msm.rs:40-54 (struct Msm):
    `<scalars, bases> + <fixed_bases, fixed_base_scalars>`, where the fixed
    bases themselves are not carried - they are globally known and supplied at
    evaluation time.

    Rule R6: `BTreeMap<String, F>` becomes an `Array (String × F)` kept in
    ascending name order, which is the BTreeMap's iteration order. Lean's
    `String` order compares codepoints and Rust's compares UTF-8 bytes; the two
    agree because UTF-8 byte order is codepoint order. That matters here: the
    order of `fixed_base_scalars` is the order of the public-input words
    (msm.rs:215), so a disagreement would be a different encoding. -/
structure AccMsm (F G₁ : Type) where
  /-- rust: bases -/
  bases : Array G₁
  /-- rust: scalars -/
  scalars : Array F
  /-- rust: fixed_base_scalars, ascending by name -/
  fixedBaseScalars : Array (String × F)

/-- Insert `(k, v)` into a name-ascending array, replacing an existing key.
    rust: the three `fixed_base_scalars.insert(name, *scalar)` calls at
    accumulator.rs:106, :111, :115 (BTreeMap::insert overwrites). -/
def accMapInsert {F : Type} (m : Array (String × F)) (k : String) (v : F) : Array (String × F) :=
  (go k v m.toList).toArray
where
  go : String → F → List (String × F) → List (String × F)
    | k, v, [] => [(k, v)]
    | k, v, (k', v') :: rest =>
        if k == k' then (k, v) :: rest
        else if k < k' then (k, v) :: (k', v') :: rest
        else (k', v') :: go k v rest

/-- Add `v` to the entry `k`, inserting it when absent.
    rust: circuits/src/verifier/msm.rs:172-178, the
    `entry(key).and_modify(|e| *e += r_times_value).or_insert(r_times_value)`
    merge of two fixed-base scalar maps. -/
def accMapInsertAdd {F : Type} [Add F] (m : Array (String × F)) (k : String) (v : F) :
    Array (String × F) :=
  match m.findIdx? (fun e => e.1 == k) with
  | some i =>
      let cur := m.getD i (k, v)
      arraySetD m i (k, cur.2 + v)
  | none => accMapInsert m k v

/-- rust: circuits/src/verifier/mod.rs:89-92 (fixed_commitment_name). -/
def fixedCommitmentName (namePrefix : String) (i : Nat) : String :=
  namePrefix ++ "_fixed_com_" ++ toString i

/-- rust: circuits/src/verifier/mod.rs:94-97 (perm_commitment_name). -/
def permCommitmentName (namePrefix : String) (i : Nat) : String :=
  namePrefix ++ "_perm_com_" ++ toString i

/-- rust: circuits/src/verifier/mod.rs:135-160 (fixed_base_names). Insertion
    order, not sorted order: "-G" first, then the fixed commitments, then the
    permutation commitments. `AssignedMsm::assign` sorts it later
    (msm.rs:331-333), which is why the Rust needs both functions. The port's
    sorted map is `Reference.selfVkFixedBases`. -/
def fixedBaseNames (vkName : String) (nbFixed nbPerm : Nat) : Array String :=
  let a := (List.range nbFixed).map (fixedCommitmentName vkName)
  let b := (List.range nbPerm).map (permCommitmentName vkName)
  (["-G"] ++ a ++ b).toArray

namespace AccMsm

/-- rust: msm.rs:77-95 (Msm::new). The `assert_eq!(bases.len(),
    scalars.len())` at msm.rs:88 is a real panic site (rule R4) and it is kept
    as one: an MSM whose two vectors disagree would silently truncate under the
    zip in `msmSpecific`, which is a *different value* rather than an error. -/
def new {F G₁ : Type} (bases : Array G₁) (scalars : Array F)
    (fixedBaseScalars : Array (String × F)) : Except Fault (AccMsm F G₁) :=
  if bases.size == scalars.size then .ok { bases, scalars, fixedBaseScalars }
  else .error (Fault.panic "circuits/src/verifier/msm.rs:88")

/-- rust: msm.rs:111-124 (Msm::from_terms): the same assertion, at :118, with
    an empty fixed-base map. -/
def fromTerms {F G₁ : Type} (bases : Array G₁) (scalars : Array F) :
    Except Fault (AccMsm F G₁) :=
  if bases.size == scalars.size then .ok { bases, scalars, fixedBaseScalars := #[] }
  else .error (Fault.panic "circuits/src/verifier/msm.rs:118")

/-- Look up a fixed base by name: the base stored under `name` in `fixedBases`.
    rust: msm.rs:153, where a miss is `panic!("Base not provided: {key}")`.

    This is the value of a lookup that succeeds. It returns the identity on a miss only
    so that `eval` below stays a total function the proofs can compute with; no Rust-facing
    function of the port reaches that value, because `evalChecked` raises the panic first
    (audit F11, item 1). -/
def lookupFixedBase {G₁ : Type} [Group G₁] (fixedBases : Array (String × G₁))
    (name : String) : G₁ :=
  match fixedBases.findIdx? (fun e => e.1 == name) with
  | some i => (fixedBases.getD i (name, (1 : G₁))).2
  | none => 1

/-- rust: msm.rs:139-161 (Msm::eval): `<scalars, bases> + <fixed_bases,
    fixed_base_scalars>`, one MSM over the concatenation. The Rust uses
    `msm_best`; semantically that is the sum of scalar multiples the port already
    has as `msmSpecific` (Exec/Kzg/Msm.lean). The Rust appends the fixed part in BTreeMap order
    (:153-157); the order is invisible here because the group is abelian, and it
    is kept anyway so a future gas or trace comparison has it.

    This is the value, without Rust's panics; `evalChecked` is the Rust function with
    them (audit F11). -/
def eval {G₁ : Type}
    [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (m : AccMsm (Fr p) G₁) (fixedBases : Array (String × G₁)) : G₁ :=
  let fixed := m.fixedBaseScalars.map (fun (name, s) => (s, lookupFixedBase fixedBases name))
  msmSpecific (m.scalars ++ fixed.map Prod.fst) (m.bases ++ fixed.map Prod.snd)

/-- rust: msm.rs:149-161 (Msm::eval), with its two panics (audit F11, items 1 and 4):

    * a fixed-base name of `m` that `fixedBases` does not have panics at msm.rs:153
      (`panic!("Base not provided: {key}")`); the loop at :152-157 runs in BTreeMap order,
      which is the order of `fixedBaseScalars`;
    * otherwise, bases and scalars of different lengths panic in `msm_best`
      (`assert_eq!(coeffs.len(), bases.len())`, `curves/src/msm.rs:461`). Rust's `Msm::new`
      and `from_terms` assert the same at construction (msm.rs:88, :118), but a Lean structure
      literal skips those, so the port checks at evaluation, where Rust's `msm_best` would.

    Otherwise the result is `eval`, the value. -/
def evalChecked {G₁ : Type}
    [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (m : AccMsm (Fr p) G₁) (fixedBases : Array (String × G₁)) : Except Fault G₁ :=
  if m.fixedBaseScalars.toList.all
      (fun e => (fixedBases.findIdx? (fun b => b.1 == e.1)).isSome) then
    if m.bases.size = m.scalars.size then .ok (m.eval fixedBases)
    else .error (Fault.panic "curves/src/msm.rs:461")
  else .error (Fault.panic "circuits/src/verifier/msm.rs:153")

/-- What `evalChecked` returns when it does not panic is the value `eval`. -/
theorem evalChecked_eq_ok {G₁ : Type}
    [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    {m : AccMsm (Fr p) G₁} {fixedBases : Array (String × G₁)} {Q : G₁}
    (h : m.evalChecked fixedBases = .ok Q) : Q = m.eval fixedBases := by
  unfold evalChecked at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-- `evalChecked` does not panic when every fixed-base name of `m` is in `fixedBases` and
    `m` has as many bases as scalars. -/
theorem evalChecked_of {G₁ : Type}
    [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    {m : AccMsm (Fr p) G₁} {fixedBases : Array (String × G₁)}
    (hnames : ∀ e ∈ m.fixedBaseScalars.toList,
      (fixedBases.findIdx? (fun b => b.1 == e.1)).isSome = true)
    (hsize : m.bases.size = m.scalars.size) :
    m.evalChecked fixedBases = .ok (m.eval fixedBases) := by
  unfold evalChecked
  simp only [List.all_eq_true.mpr hnames, hsize, ↓reduceIte]

/-- rust: msm.rs:163-181 (Msm::accumulate_with_r): `self + r * other`, keeping
    both parts as separate MSM terms rather than evaluating - that is the whole
    point of the type, and it is what lets the contract fold the tail into one
    G1MSM call. Note the Rust scales by `*s * r` for the variable scalars
    (:170) and by `r * value` for the fixed ones (:173); commutativity makes
    that identical, and the port writes `* r` in both. -/
def accumulateWithR {G₁ : Type}
    (m other : AccMsm (Fr p) G₁) (r : Fr p) : AccMsm (Fr p) G₁ :=
  { bases := m.bases ++ other.bases
    scalars := m.scalars ++ other.scalars.map (fun s => s * r)
    fixedBaseScalars :=
      other.fixedBaseScalars.foldl
        (fun acc (name, v) => accMapInsertAdd acc name (r * v)) m.fixedBaseScalars }

/-- rust: msm.rs:126-137 (Msm::collapse): evaluate the variable part to a single
    base with scalar 1, leaving the fixed-base part intact. -/
def collapse {G₁ : Type}
    [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (m : AccMsm (Fr p) G₁) : AccMsm (Fr p) G₁ :=
  { m with bases := #[msmSpecific m.scalars m.bases], scalars := #[1] }

/-- rust: circuits/src/ecc/foreign/ecc_chip.rs:226-239
    (Instantiable::as_public_input for AssignedForeignPoint) plus
    circuits/src/field/foreign/field_chip.rs:126-139 for each coordinate:
    x words, y words, then the identity flag as its own word.

    The coordinates come from `G1Codec.toEip`, i.e. through the EIP-2537 padded
    form, because the port has no base-field type to project onto: the codec is
    the only curve-dependent handle it has, and `G1Codec.eipRoundtrip`
    (Common/Codec.lean) is the hypothesis that says using it loses nothing. The
    identity test is `P.decEqG₁ Q 1`, the same witness `DualMSM.check` uses.

    For the identity, `toEip` is 128 zero bytes, so both coordinates read as 0
    and the shifted encoding is `p - 1` in each - which is exactly Rust's
    `coordinates().unwrap_or((ZERO, ZERO))` at ecc_chip.rs:227 followed by the
    minus-one shift. -/
def asPublicInputPoint {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
    (enc : AccumulatorEncoding) (codec : G1Codec G₁) (Q : G₁) : Array Word256 :=
  let eip := codec.toEip Q
  let x := coordOfEip eip 0
  let y := coordOfEip eip 1
  let isId := decideBool (P.decEqG₁ Q 1)
  encodeAccCoordWords enc x ++ encodeAccCoordWords enc y ++
    #[BitVec.ofNat 256 (if isId then 1 else 0)]

/-- rust: circuits/src/verifier/msm.rs:210-221
    (Instantiable::as_public_input for AssignedMsm): every base expanded as a
    foreign point, then the variable scalars, then the fixed-base scalars in
    BTreeMap order. The three blocks are concatenated in that order and nothing
    else; a point/slot swap here is invisible to a length check and fatal to the
    encoding, which is why the Rust test `accumulator_word_counts_match_circuit_encoding`
    (lowering/tests.rs:1497-1548) uses distinct scalars.

    Note the grouping: all bases first, then all scalars, then the fixed scalars.
    The contract's decoder instead reads point, scalar, point, scalar, tail
    (AccumulatorHelpers.yul:227-427). The two layouts agree only when each side
    carries exactly one base with one scalar, i.e. for a collapsed accumulator,
    which is what the IVC instance publishes and what that Rust test builds.
    A non-collapsed `Accumulator` exported through this function would be read
    against the wrong slots by the contract, silently. -/
def asPublicInput {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
    (enc : AccumulatorEncoding) (codec : G1Codec G₁) (m : AccMsm (Fr p) G₁) :
    Array Word256 :=
  let pts := m.bases.foldl
    (fun acc Q => acc ++ asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec Q)
    (#[] : Array Word256)
  pts ++ m.scalars.map frWord ++ m.fixedBaseScalars.map (fun (_, s) => frWord s)

end AccMsm


/-! ## 5. `KzgAcc`: the accumulator -/

/-- rust: circuits/src/verifier/accumulator.rs:64-73 (struct Accumulator). The Lean
    name is `KzgAcc`; the Rust name is `Accumulator<S>`.

    G₂ and Gₜ are phantom parameters, for the same reason as for `DualMSM`:
    `check` needs the pairing, the pairing target appears in no
    data-carrying field of this structure, and without a phantom nothing at the
    call site can pin it.

    The contract sees this type only in its *fully collapsed* form - one base
    with one carried scalar per side, plus the RHS fixed-base tail - because
    that is the only shape `validate_public_accumulator` can read. The Rust type
    is more general, and a decode-of-encode round trip is only statable for the
    collapsed shapes. The verdict reads the tail with `Reference.readAccA` /
    `readAccB` (Reference/AccumulatorVerdict.lean). -/
structure KzgAcc (F G₁ G₂ Gₜ : Type) where
  /-- rust: lhs -/
  lhs : AccMsm F G₁
  /-- rust: rhs -/
  rhs : AccMsm F G₁

namespace KzgAcc

/-- rust: circuits/src/verifier/accumulator.rs:190-193 (Accumulator::new). -/
def new {F G₁ G₂ Gₜ : Type} (lhs rhs : AccMsm F G₁) : KzgAcc F G₁ G₂ Gₜ :=
  { lhs, rhs }

/-- rust: accumulator.rs:82-133 (Accumulator::from_dual_msm).

    The whole job is to move the terms whose commitment is a *verifying-key*
    commitment (fixed, permutation, or the custom `-G`) out of the variable-base
    part and into the name-indexed fixed map, checking each base against the map
    the caller supplied. Those three `assert_eq!(fixed_bases.get(&name),
    Some(base))` calls - accumulator.rs:105, :110, :114 - are panic sites under
    rule R4 and are ported as `Fault.panic`, including the missing-key case,
    which the Rust reaches as `assert_eq!(None, Some(base))`.

    The Rust's match has a guard arm `Custom(s) if s == "-G"`; Lean has no string
    literal patterns, so the guard is an `if` on the same equality and any other
    `Custom` label falls through to the variable-base bucket exactly as the
    Rust's `_` arm does.

    The prefix is the VK name ("self_vk" at ivc/verifier.rs:87 and :143), and
    the fixed-base map is `Reference.selfVkFixedBases`. -/
def fromDualMsm {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
    (d : DualMSM (Fr p) G₁ G₂ Gₜ) (namePrefix : String)
    (fixedBases : Array (String × G₁)) : Except Fault (KzgAcc (Fr p) G₁ G₂ Gₜ) := do
  let (lhs, rhs) := DualMSM.split d
  let l ← processMsm lhs.toList namePrefix fixedBases #[] #[] #[]
  let r ← processMsm rhs.toList namePrefix fixedBases #[] #[] #[]
  return { lhs := l, rhs := r }
where
  processMsm : List (CommitmentLabel × Fr p × G₁) → String → Array (String × G₁) →
      Array G₁ → Array (Fr p) → Array (String × Fr p) →
      Except Fault (AccMsm (Fr p) G₁)
    | [], _, _, bases, scalars, fixed => .ok { bases, scalars, fixedBaseScalars := fixed }
    | (label, scalar, base) :: rest, namePrefix, fixedBases, bases, scalars, fixed =>
        match label with
        | .fixed i =>
            let name := fixedCommitmentName namePrefix i
            if sameFixedBase fixedBases name base
            then processMsm rest namePrefix fixedBases bases scalars (accMapInsert fixed name scalar)
            else .error (Fault.panic "circuits/src/verifier/accumulator.rs:105")
        | .permutation i =>
            let name := permCommitmentName namePrefix i
            if sameFixedBase fixedBases name base
            then processMsm rest namePrefix fixedBases bases scalars (accMapInsert fixed name scalar)
            else .error (Fault.panic "circuits/src/verifier/accumulator.rs:110")
        | .custom s =>
            if s == "-G" then
              if sameFixedBase fixedBases "-G" base
              then processMsm rest namePrefix fixedBases bases scalars (accMapInsert fixed "-G" scalar)
              else .error (Fault.panic "circuits/src/verifier/accumulator.rs:114")
            else
              processMsm rest namePrefix fixedBases (bases.push base) (scalars.push scalar) fixed
        | _ => processMsm rest namePrefix fixedBases (bases.push base) (scalars.push scalar) fixed

  sameFixedBase (fixedBases : Array (String × G₁)) (name : String) (base : G₁) : Bool :=
    match fixedBases.findIdx? (fun e => e.1 == name) with
    | some i => decideBool (P.decEqG₁ (fixedBases.getD i (name, (1 : G₁))).2 base)
    | none => false

/-- rust: accumulator.rs:135-149 (Accumulator::check): evaluate both sides and
    hand them to `DualMSM::check` as a one-term-per-side dual MSM, i.e. test the
    accumulator invariant `e(lhs, [tau]_2) = e(rhs, [1]_2)` stated in the module
    header at accumulator.rs:16-25.

    The `#[cfg(feature = "solidity-verifier-trace")]` twin at
    accumulator.rs:152-173 is not ported: it differs only by two
    `record_hashable` calls (ids 29 and 30, "acc_lhs"/"acc_rhs"), and the trace
    build is not modelled (Exec/Verifier makes the same cut).

    The two evaluations are `AccMsm.evalChecked`, so a missing fixed base or a side with
    more bases than scalars is the panic Rust has (msm.rs:153; curves/src/msm.rs:461), not a
    value (audit F11). The result is therefore `Except Fault Bool`. -/
def check {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
    (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (fixedBases : Array (String × G₁)) : Except Fault Bool := do
  let lhs ← a.lhs.evalChecked fixedBases
  let rhs ← a.rhs.evalChecked fixedBases
  pure (DualMSM.check (DualMSM.new (MSMKZG.fromBase lhs) (MSMKZG.fromBase rhs)) params)

/-- rust: accumulator.rs:175-188 (Accumulator::trivial). Both sides are the
    identity base with scalar one, and the RHS carries a zero scalar for every
    fixed-base name, so both evaluate to the identity and the invariant holds
    unconditionally. The Rust builds the zero map from an *unsorted* slice and
    lets the BTreeMap sort it; the port folds through `accMapInsert` for the
    same reason. -/
def trivial {G₁ G₂ Gₜ : Type} [Group G₁]
    (fixedBaseNames : Array String) : KzgAcc (Fr p) G₁ G₂ Gₜ :=
  let zeroFixed := fixedBaseNames.foldl (fun acc n => accMapInsert acc n 0) #[]
  { lhs := { bases := #[1], scalars := #[1], fixedBaseScalars := #[] }
    rhs := { bases := #[1], scalars := #[1], fixedBaseScalars := zeroFixed } }

/-- rust: accumulator.rs:205-213 (Accumulator::collapse): both sides, in place
    in the Rust; the port returns the value. -/
def collapse {G₁ G₂ Gₜ : Type}
    [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (a : KzgAcc (Fr p) G₁ G₂ Gₜ) : KzgAcc (Fr p) G₁ G₂ Gₜ :=
  { lhs := a.lhs.collapse, rhs := a.rhs.collapse }

/-- rust: accumulator.rs:215-219 (Accumulator::fully_collapse): evaluate both
    sides to a pair of points, leaving the accumulator itself alone. This is the
    point-pair the contract's `ACC_LHS_MPTR` / `ACC_RHS_MPTR` hold after
    `validate_public_accumulator`. -/
def fullyCollapse {G₁ G₂ Gₜ : Type}
    [Group G₁] [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (fixedBases : Array (String × G₁)) : G₁ × G₁ :=
  (a.lhs.eval fixedBases, a.rhs.eval fixedBases)

/-- rust: accumulator.rs:221-239 (Accumulator::accumulate), off-circuit form.

    The batching scalar is an argument here. The Rust derives it:
    `r = SpongeChip::hash(as_public_input acc0 ++ as_public_input acc1)` then
    `rs = (0..n).map(|i| r.pow(i))`, truncated under `truncated-challenges`
    (accumulator.rs:224-230). The contract derives a different scalar from a
    different preimage (`batchAlpha`, Spec/Exclusions.lean), and does not truncate
    it. The sponge is not ported: it is a Poseidon hash over the native field, and
    it is not the contract's scalar. Callers that mean the contract pass
    `batchAlpha`; callers replaying `verify_final` must supply the sponge value
    themselves, and must not expect agreement with the contract.

    The shape that *is* shared: the first accumulator is left un-scaled and each
    later one is scaled by its power and merged with `accumulateWithR` on both
    channels (accumulator.rs:232-236), which is `rs = [r^0, r^1]` skipping the
    first; the same order the contract uses (kzg un-scaled, acc by alpha).

    `accs[0]` at accumulator.rs:232 is a slice index that panics on an empty
    slice; rule R4 keeps it as a panic. -/
def accumulate {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    (F : Features) (numBits : Nat) (r : Fr p)
    (accs : Array (KzgAcc (Fr p) G₁ G₂ Gₜ)) : Except Fault (KzgAcc (Fr p) G₁ G₂ Gₜ) := do
  let n := accs.size
  if n == 0 then throw (Fault.panic "circuits/src/verifier/accumulator.rs:232")
  -- rule R8: both branches of `#[cfg(feature = "truncated-challenges")]`.
  let rs := if F.truncatedChallenges
            then truncatedPowers numBits r n
            else powers r n
  let empty : AccMsm (Fr p) G₁ :=
    { bases := #[], scalars := #[], fixedBaseScalars := #[] }
  let first := accs.getD 0 { lhs := empty, rhs := empty }
  return (List.zip accs.toList rs).drop 1 |>.foldl
    (fun acc (other, ri) =>
      { lhs := acc.lhs.accumulateWithR other.lhs ri
        rhs := acc.rhs.accumulateWithR other.rhs ri }) first

/-- rust: accumulator.rs:252-261 (Instantiable::as_public_input for
    AssignedAccumulator): the lhs MSM's public input followed by the rhs MSM's,
    each of them bases-then-scalars-then-fixed-scalars (msm.rs:211-220). This is
    the encoding `encodeAccInstances` names, and the layout api.rs:21-34 documents
    in prose. -/
def asPublicInput {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
    (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (a : KzgAcc (Fr p) G₁ G₂ Gₜ) : Array Word256 :=
  AccMsm.asPublicInput (G₂ := G₂) (Gₜ := Gₜ) enc codec a.lhs ++
    AccMsm.asPublicInput (G₂ := G₂) (Gₜ := Gₜ) enc codec a.rhs

end KzgAcc

/-- Another name for `KzgAcc.asPublicInput`, the one the round-trip theorems use
    (`encodeAccInstances_collapsed` below and AccumulatorVerdict.lean); the definition
    is the Rust's `as_public_input`, not a second encoding.

    It emits the accumulator *tail* only. The full instance array is
    `prefix ++ encodeAccInstances enc a` for any `prefix` of `enc.offset` words: the
    encoder cannot know the circuit's other public inputs, and the reader
    (`Reference.readAccA`) reads at `enc.offset`. -/
def encodeAccInstances {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)]
    [P : AdmissiblePairing G₁ G₂ Gₜ]
    (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (a : KzgAcc (Fr p) G₁ G₂ Gₜ) : Array Word256 :=
  KzgAcc.asPublicInput enc codec a


/-! ## 6. Rust items in the cited sources that are not ported, and why

`circuits/src/verifier/accumulator.rs:75-80`: `AssignedAccumulator`, the in-circuit
twin. Every method of it is recursive-circuit machinery: `assign` (:291), `new` (:323),
`scale_by_bit` (:330), `collapse` (:357), `fully_collapse` (:371) and the in-circuit
`accumulate` (:384). The port covers the verifier only, and none of them is reached from
`verify_final`; `Accumulator`'s off-circuit impl block (:82-240) calls none of them.

`circuits/src/verifier/accumulator.rs:242-250`: `InnerValue for AssignedAccumulator`. A
trait impl over in-circuit `Value<_>`; nothing here is verifier-reachable.

`circuits/src/verifier/accumulator.rs:264-282`: `as_public_input_with_committed_scalars`.
Splits the RHS scalars into a normal instance and a committed instance; its `AssignedMsm`
twin is msm.rs:223-241. The Solidity path takes the committed-instance commitment to be the
G1 identity (api.rs:70-80, `CommittedInstanceCommitmentKind::Identity`), so the committed
half of that split never reaches the contract.

`circuits/src/verifier/accumulator.rs:227`: `SpongeChip::hash`, the Poseidon sponge over
the native field. Not ported; the note at `KzgAcc.accumulate` says what a caller must do
instead.

`circuits/src/verifier/msm.rs:56-74` and `:184-208`: `AssignedMsm`, its `PartialEq`, and
`InnerValue`. In-circuit again.

`circuits/src/verifier/msm.rs:244-305` and `:307-500`: `in_circuit_as_public_input`,
`constrain_as_public_input*`, `assign`, `empty`, `from_term`, `from_fixed_term`, `add_term`,
`add_msm`, and the in-circuit `collapse` / `eval` / `scale` / `accumulate_with_r`. Circuit
side.

`circuits/src/verifier/msm.rs:96-109`: the `bases`, `scalars` and `fixed_base_scalars`
accessors, which are Lean projections.

`circuits/src/verifier/mod.rs:83-87`: `Instantiable for AssignedVk`:
`as_public_input vk = as_public_input vk.transcript_repr()`. Native-field, not
foreign-point, and it belongs to the key's `transcript_repr` (Exec/VerifyingKey.lean).

`aggregation/src/ivc/verifier.rs:55-97` (`verify`) and `:111-151` (`verify_final`): the
outer IVC driver. Their verifier-reachable content is `prepare` (Exec/Verifier),
`assert_empty` (Exec/Transcript), `from_dual_msm`, `accumulate` and `check`, all ported
above. Not ported: `Ivc`, `IvcInstance`, `IvcCircuit::format_instance` and `T::decider`
(:62-73, :119-130), the `vk_repr` comparison (:62, :119, an equality over the IVC instance,
not a verifier primitive), `IvcError`, and the `fixed_bases::<S>("self_vk", ...)` call
(:70, :127), which is `Reference.selfVkFixedBases` (Reference/AccumulatorVerdict.lean).

`proofs/solidity-verifier/src/api.rs:408-432`: `GeneratorConfig` and `with_accumulator`,
the generator configuration (`Spec/Input.lean` carries the accumulator encoding).

`proofs/solidity-verifier/src/lowering/artifacts.rs:143-196`: the computation of
`acc_fixed_bases`, `expected_acc_offset`, `expected_num_acc_limbs`,
`expected_num_acc_limb_bits` and `expected_acc_has_carried_scalars` from the encoding and
the key. Generator side; this file takes their outputs as parameters (the fixed-base list,
and the `AccumulatorEncoding` fields for the rest).

`proofs/solidity-verifier/src/lowering/plan.rs:391-401` (`acc_msm_terms`) and the
accumulator buffers of `lowering/layout/memory.rs`: memory planning, generator side.

`templates/partials/verifier/VkLoading.yul:84-87`: the key-header cross-checks that pin
`HAS_ACCUMULATOR_MPTR`, `ACC_OFFSET_MPTR`, `NUM_ACC_LIMBS_MPTR` and
`NUM_ACC_LIMB_BITS_MPTR` against the compiled constants. That is the contract's defence
against a stale key, not part of the accumulator codec.

`templates/partials/verifier/AccumulatorHelpers.yul:295-301` and `:407-423`: the precompile
calls and their `returndatasize` checks. A failed call and a rejection are both a rejection
of the verdict, so the distinction is not modelled. -/

/-! ## 7. Known-answer checks

Hand-computed, and checked against constants this file did not produce: the two
`Constants.sol` words, the EIP-2537 G1 generator, and the layout numbers the Rust
test suite asserts (`proofs/solidity-verifier/src/lowering/tests.rs:1497-1548`). A
round trip against one's own definition proves nothing about orientation, so each
check below pins at least one value from the outside. -/

section Kats

/-- The EIP-2537 G1 generator's affine coordinates ("Generators: H1: X = ...,
    Y = ...", https://eips.ethereum.org/EIPS/eip-2537). Independently checked
    against `accFpModulus` by `accGeneratorKats_ok`: the point is on the curve
    `y^2 = x^3 + 4`. Membership in the r-torsion was checked offline by
    double-and-add; in this port the subgroup question is left to the codec
    (`G1Codec.ofEip?` and its laws in Spec/Assumptions/Codec.lean), so it is not
    re-derived here. -/
def accGenX : Nat :=
  0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb

def accGenY : Nat :=
  0x08b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1

/-- The modulus split the contract hard-codes. Constants.sol:176-177 as
    rendered, i.e. what `BLS_P_HI` and `BLS_P_MINUS_ONE_LO` are in the deployed
    verifier, against `accFpModulus` / `accFpHi` / `accFpMinusOneLo` here. If
    `pBase` (Spec/Assumptions/Pairing.lean) were another curve's modulus, this
    would fail. -/
def accHiLoKats_ok : Bool :=
  accFpHi == 0x000000000000000000000000000000001a0111ea397fe69a4b1ba7b6434bacd7 &&
  accFpMinusOneLo == 0x64774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa &&
  -- p is 381 bits and 3 mod 4 (two facts that distinguish BLS12-381 from
  -- the BLS12-377 modulus).
  accFpModulus < 2^381 && accFpModulus ≥ 2^380 && accFpModulus % 4 == 3

/-- The generator really is on the curve over `accFpModulus`. -/
def accGeneratorKats_ok : Bool :=
  (accGenY * accGenY) % accFpModulus == (accGenX * accGenX * accGenX + 4) % accFpModulus

/-- The limb arithmetic of the supported shape: four 56-bit limbs per word
    (`layout/mod.rs:139`, `LIMBS_PER_WORD = 4`) and so two words per coordinate
    (`api.rs:115-118`, `coordinate_words`). -/
def accLayoutKats_ok : Bool :=
  let e := AccumulatorEncoding.new 0 7 56
  e.limbsPerInstance == 4 &&
  e.coordinateWords == 2

/-- The shifted-limb encoding of one coordinate, against the words computed
    independently from the EIP-2537 generator: `v = x - 1`, limbs little-endian
    radix 2^56, four per word. Note word 0 is 224 bits and word 1 is 157 bits -
    the unused high bits the decoder insists are zero. -/
def accCoordEncodeKats_ok : Bool :=
  let e := AccumulatorEncoding.new 0 7 56
  let wx := encodeAccCoordWords e accGenX
  let wy := encodeAccCoordWords e accGenY
  wx.size == 2 && wy.size == 2 &&
  wx.getD 0 0 == BitVec.ofNat 256
    0x9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6ba &&
  wx.getD 1 0 == BitVec.ofNat 256 0x17f1d3a73197d7942695638c4fa9ac0fc3688c4f &&
  wy.getD 0 0 == BitVec.ofNat 256
    0xd5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e0 &&
  wy.getD 1 0 == BitVec.ofNat 256 0x8b3f481e3aaa0f1a09e30ed741d8ae4fcf5e095

/-- The coordinate-minus-one offset, which is the whole sentinel design:
    coordinate 1 encodes as all-zero limbs, coordinate 0 encodes as `p - 1`, and
    the decoder maps `p - 1` back to 0 and adds one to everything else. -/
def accCoordOffsetKats_ok : Bool :=
  let e := AccumulatorEncoding.new 0 7 56
  -- encoding of 1 is zero
  encodeAccCoordWords e 1 == #[0, 0] &&
  -- decoding zero words gives 1, not 0: the +1 is applied
  decodeAccCoord e ((#[0, 0] ++ #[0, 0] : Array Word256)) 0 == some (0, 1) &&
  -- encoding of 0 is p - 1, split as the contract splits it
  encodeAccCoordWords e 0 ==
    #[BitVec.ofNat 256 0xf38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa,
      BitVec.ofNat 256 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84] &&
  -- and it decodes back to 0 through the sentinel arm
  decodeAccCoord e (encodeAccCoordWords e 0) 0 == some (0, 0) &&
  -- the straddle case: limb 4 spans bit 256, so hi is nonzero
  (match decodeAccCoord e (encodeAccCoordWords e accGenX) 0 with
   | some (hi, lo) => hi == accGenX / 2^256 && lo == accGenX % 2^256
   | none => false)

/-- The packing-canonicity check (yul:72-96). Without it the same coordinate has
    several encodings: a bit set above the used limb bits reconstructs to the
    same value, so the contract rejects it before the precompile ever sees it. -/
def accPackingKats_ok : Bool :=
  let e := AccumulatorEncoding.new 0 7 56
  -- word 0 holds 4*56 = 224 bits; bit 224 must be zero. Setting it does not
  -- change any extracted limb, so only this check catches it.
  decodeAccCoord e (#[BitVec.ofNat 256 (2^224), 0] : Array Word256) 0 == none &&
  -- word 1 holds 3*56 = 168 bits; bit 168 must be zero.
  decodeAccCoord e (#[0, BitVec.ofNat 256 (2^168)] : Array Word256) 0 == none &&
  -- and the same words with the bit clear decode fine
  decodeAccCoord e (#[0, 0] : Array Word256) 0 == some (0, 1) &&
  -- a reconstructed coordinate of exactly p is out of the field: 7 limbs of 56
  -- bits reach 2^392, so this arm is reachable even though the limbs look sane.
  decodeAccCoord e (#[BitVec.ofNat 256 (2^224 - 1), BitVec.ofNat 256 (2^168 - 1)] : Array Word256) 0 == none

/-- The limb codec against the two definitions the Rust states: `bi_to_limbs`
    little-endian, `bi_from_limbs` folding the reverse. -/
def accLimbKats_ok : Bool :=
  let ls := biToLimbs 7 56 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa
  ls.size == 7 &&
  ls.getD 0 0 == 0xfeffffffffaaaa &&
  ls.getD 6 0 == 0x1a0111ea397f &&
  biFromLimbs 56 ls == 0x1a0111ea397fe69a4b1ba7b6434bacd764774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa &&
  -- a value that does not fit is truncated rather than panicking, unlike
  -- util.rs:93-98; recorded because the encoder relies on it never happening.
  (biToLimbs 2 8 0x1234).toList == [0x34, 0x12]

/-- The name ordering the fixed-base tail depends on: Rust `String` Ord is
    UTF-8 bytes, Lean's is codepoints, and both put `-G` first and `..._10`
    before `..._2`. -/
def accNameOrderKats_ok : Bool :=
  ("-G" : String) < fixedCommitmentName "self_vk" 0 &&
  fixedCommitmentName "self_vk" 10 < fixedCommitmentName "self_vk" 2 &&
  permCommitmentName "self_vk" 0 == "self_vk_perm_com_0" &&
  -- fixed_base_names is insertion-ordered (mod.rs:143-159) and the tail the
  -- contract reads is name-ordered (artifacts.rs:187); for this VK shape the
  -- two coincide, and accMapInsert is what makes the second one true.
  (fixedBaseNames "self_vk" 2 1).toList ==
    ["-G", "self_vk_fixed_com_0", "self_vk_fixed_com_1", "self_vk_perm_com_0"] &&
  (["self_vk_perm_com_0", "self_vk_fixed_com_1", "-G", "self_vk_fixed_com_0"].foldl
      (fun acc n => accMapInsert acc n 0) (#[] : Array (String × Nat))).toList.map Prod.fst ==
    ["-G", "self_vk_fixed_com_0", "self_vk_fixed_com_1", "self_vk_perm_com_0"]

end Kats

#guard accHiLoKats_ok
#guard accGeneratorKats_ok
#guard accLayoutKats_ok
#guard accCoordEncodeKats_ok
#guard accCoordOffsetKats_ok
#guard accPackingKats_ok
#guard accLimbKats_ok
#guard accNameOrderKats_ok
/-- `List.range (k + 1)` is 0 followed by the successors of `List.range k`. -/
private theorem range_succ_map (k : Nat) :
    List.range (k + 1) = 0 :: (List.range k).map Nat.succ := by
  -- Induction on `k`. In the successor case peel the last element off with `List.range_succ`
  -- (`h1`), rewrite the prefix with the induction hypothesis, and fold the mapped prefix and the
  -- new last element back into one map over `List.range (k + 1)` (`h2`, `h3`).
  induction k with
  | zero => rfl
  | succ k ih =>
      have h1 : List.range (k + 1 + 1) = List.range (k + 1) ++ [k + 1] := List.range_succ
      have h2 : List.map Nat.succ (List.range k) ++ [k + 1] =
          List.map Nat.succ (List.range k ++ [k]) := by
        rw [List.map_append, List.map_singleton]
      have h3 : List.range k ++ [k] = List.range (k + 1) := (List.range_succ :
          List.range (k + 1) = List.range k ++ [k]).symm
      rw [h1]
      nth_rw 1 [ih]
      rw [List.cons_append, h2, h3]

/-- Positional notation splits at a take/drop boundary. -/
private theorem ofLowDigits_take_drop (B : Nat) : ∀ (l : List Nat) (i : Nat), i ≤ l.length →
    ofLowDigits B l = ofLowDigits B (l.take i) + B ^ i * ofLowDigits B (l.drop i) := by
  -- Induction on the digit list, for every split point `i`. Splitting at 0 is trivial. Splitting `d
  -- :: t` at `j + 1` takes `d` into the low part; the induction hypothesis splits `t` at `j`, and
  -- `B ^ (j + 1) = B * B ^ j` with distributivity closes the arithmetic.
  intro l
  induction l with
  | nil => intro i hi; simp
  | cons d t ih =>
      intro i hi
      cases i with
      | zero => simp [ofLowDigits_nil]
      | succ j =>
          have hti : List.take (j + 1) (d :: t) = d :: List.take j t := rfl
          have hdi : List.drop (j + 1) (d :: t) = List.drop j t := rfl
          have h1 : ofLowDigits B (d :: t) = d + B * ofLowDigits B t := rfl
          have h2 : ofLowDigits B (d :: List.take j t) =
              d + B * ofLowDigits B (List.take j t) := rfl
          rw [hti, hdi, h1, ih j (by simpa using hi), h2, Nat.pow_succ']
          simp [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

/-- A digit list with every digit below the base has value below base^length. -/
private theorem ofLowDigits_lt_pow {B : ℕ} (_hb : 0 < B) : ∀ (l : List ℕ),
    (∀ d ∈ l, d < B) → ofLowDigits B l < B ^ l.length := by
  -- Induction on the digit list. For `d :: t` the value is `d + B * rest` with `d ≤ B - 1` and
  -- `rest ≤ B ^ t.length - 1` (induction hypothesis), so it is at most `B - 1 + B * (B ^ t.length -
  -- 1) < B * B ^ t.length`; the `calc` spells this out.
  intro l
  induction l with
  | nil => intro _; simp
  | cons d t ih =>
      intro h
      have hd : d < B := h d List.mem_cons_self
      have ht : ∀ x ∈ t, x < B := fun x hx => h x (List.mem_cons_of_mem d hx)
      have hV := ih ht
      have h1 : d + 1 ≤ B := Nat.succ_le_of_lt hd
      have h2 : ofLowDigits B t + 1 ≤ B ^ t.length := Nat.succ_le_of_lt hV
      have h3 : B * (ofLowDigits B t + 1) ≤ B * B ^ t.length := Nat.mul_le_mul_left B h2
      have h4 : B * (ofLowDigits B t + 1) = B * ofLowDigits B t + B := by
        rw [Nat.mul_add, Nat.mul_one]
      rw [ofLowDigits_cons]
      have h5 : d + B * ofLowDigits B t + 1 ≤ B * B ^ t.length := by
        calc d + B * ofLowDigits B t + 1 = (d + 1) + B * ofLowDigits B t := by omega
          _ ≤ B + B * ofLowDigits B t := Nat.add_le_add_right h1 _
          _ = B * (ofLowDigits B t + 1) := by rw [h4]; omega
          _ ≤ B * B ^ t.length := h3
      rw [List.length_cons, Nat.pow_succ']
      omega

/-- **The digit at position i of a positional value.** -/
theorem ofLowDigits_digit (B : Nat) (hB : 0 < B) : ∀ (l : List Nat),
    (∀ x ∈ l, x < B) → ∀ i a rest, l.drop i = a :: rest →
      ofLowDigits B l / B ^ i % B = a := by
  -- Split the value at `i` (`ofLowDigits_take_drop`): the low part is below `B ^ i`
  -- (`ofLowDigits_lt_pow`), so dividing by `B ^ i` leaves the value of `l.drop i = a :: rest`,
  -- which is `a + B * …`; reducing mod `B` leaves `a` because `a < B`.
  intro l hd i a rest hdrop
  have hlen : i < l.length := by
    have h1 : (List.drop i l).length = l.length - i := List.length_drop
    rw [hdrop] at h1
    have h2 : (a :: rest).length > 0 := by simp
    omega
  have hsplit : ofLowDigits B l =
      ofLowDigits B (l.take i) + B ^ i * ofLowDigits B (l.drop i) :=
    ofLowDigits_take_drop B l i (Nat.le_of_lt hlen)
  have hlt : ofLowDigits B (l.take i) < B ^ i := by
    have hl2 : (l.take i).length = i := List.length_take_of_le (Nat.le_of_lt hlen)
    have := ofLowDigits_lt_pow hB (l.take i) (fun x hx => hd x (List.mem_of_mem_take hx))
    rwa [hl2] at this
  have hmem : a ∈ List.drop i l := by rw [hdrop]; exact List.mem_cons_self
  have ha : a < B := hd a (List.mem_of_mem_drop hmem)
  have hdiv : ofLowDigits B l / B ^ i = ofLowDigits B (l.drop i) := by
    rw [hsplit, Nat.add_mul_div_left _ _ (Nat.pow_pos hB), Nat.div_eq_of_lt hlt,
        Nat.zero_add]
  rw [hdiv, hdrop, ofLowDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]

/-- biFromLimbs is positional notation in base 2^bits over the list order. -/
theorem biFromLimbs_eq_ofLowDigits (bits : Nat) (l : List Nat) :
    biFromLimbs bits l.toArray = ofLowDigits (2 ^ bits) l := by
  show (l.reverse).foldl (fun (acc : Nat) (x : Nat) => acc * 2 ^ bits + x) 0 = _
  rw [foldl_eq_ofLowDigits_reverse (b := 2 ^ bits) (f := fun x => x) (init := 0)]
  simp [List.reverse_reverse]

/-- **The limb round trip**: packing the little-endian limbs of v back together
    recovers v whenever v fits the declared number of limbs. This is the fact the
    encoder relies on and the contract's range check enforces. -/
theorem biFromLimbs_biToLimbs (numLimbs numLimbBits : Nat) (v : Nat)
    (hv : v < 2 ^ (numLimbBits * numLimbs)) :
    biFromLimbs numLimbBits (biToLimbs numLimbs numLimbBits v) = v := by
  -- Turn `biFromLimbs` into positional notation (`biFromLimbs_eq_ofLowDigits`), then prove the
  -- general `key`: the first `n` limbs of any `v` have value `v mod 2^(bits * n)`. That is
  -- induction on `n`: peel limb 0 (`range_succ_map`), see the remaining limbs as the limbs of `v /
  -- 2^bits` (`hshift`), and recombine with `mod_low_digit`. The bound `hv` removes the final `mod`.
  have hB : 0 < 2 ^ numLimbBits := Nat.pow_pos (by decide)
  show biFromLimbs numLimbBits ((List.range numLimbs).map
      (fun i => v / 2 ^ (numLimbBits * i) % 2 ^ numLimbBits) |>.toArray) = _
  rw [biFromLimbs_eq_ofLowDigits]
  have key : ∀ (n : Nat) (v : Nat),
      ofLowDigits (2 ^ numLimbBits)
          ((List.range n).map (fun i => v / 2 ^ (numLimbBits * i) % 2 ^ numLimbBits))
        = v % 2 ^ (numLimbBits * n) := by
    intro n
    induction n with
    | zero => intro v; simp [Nat.mod_one]
    | succ k ih =>
        intro v
        rw [range_succ_map, List.map_cons, ofLowDigits_cons, Nat.mul_zero,
            Nat.pow_zero, Nat.div_one, List.map_map]
        have hshift : ∀ i, v / 2 ^ (numLimbBits * (i + 1)) % 2 ^ numLimbBits
            = (v / 2 ^ numLimbBits) / 2 ^ (numLimbBits * i) % 2 ^ numLimbBits := by
          intro i
          have hp : 2 ^ (numLimbBits * (i + 1)) =
              2 ^ numLimbBits * 2 ^ (numLimbBits * i) := by
            rw [Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm]
          rw [hp, ← Nat.div_div_eq_div_mul]
        have hp1 : (2 ^ numLimbBits) ^ k = 2 ^ (numLimbBits * k) :=
          (Nat.pow_mul 2 numLimbBits k).symm
        have hp2 : (2 ^ numLimbBits) ^ (k + 1) = 2 ^ (numLimbBits * (k + 1)) :=
          (Nat.pow_mul 2 numLimbBits (k + 1)).symm
        have h1 : v % 2 ^ numLimbBits + 2 ^ numLimbBits *
              ((v / 2 ^ numLimbBits) % 2 ^ (numLimbBits * k))
            = v % 2 ^ (numLimbBits * (k + 1)) := by
          rw [← hp1, ← hp2]
          exact mod_low_digit v (2 ^ numLimbBits) k hB
        have hmap : ((fun i => v / 2 ^ (numLimbBits * i) % 2 ^ numLimbBits) ∘ Nat.succ) =
            (fun i => (v / 2 ^ numLimbBits) / 2 ^ (numLimbBits * i) % 2 ^ numLimbBits) :=
          funext (fun i => hshift i)
        rw [hmap, ih, h1]
  rw [key, Nat.mod_eq_of_lt hv]
/-- ByteArray append associates. Not rfl: append does not reduce through the core
    implementation, only its underlying array's toList does. -/
private theorem bytes_append_assoc (a b c : Bytes) : (a ++ b) ++ c = a ++ (b ++ c) := by
  apply ByteArray.ext
  rw [← Array.toList_inj]
  show (((a ++ b) ++ c).data.toList) = (a ++ (b ++ c)).data.toList
  have h (x y : Bytes) : (x ++ y).data.toList = x.data.toList ++ y.data.toList := rfl
  rw [h, h, h, h, List.append_assoc]

set_option exponentiation.threshold 512 in
/-- The base-field modulus fits the 48-byte EIP-2537 field. Stated in the emitter's
    own base and with the exponentiation threshold raised: the kernel refuses to
    evaluate 2^384 at the default threshold of 256, and every spelling that forces it
    is a warning or a heartbeat timeout. -/
theorem accFpModulus_lt_256_48 : accFpModulus < 256 ^ 48 := by decide

set_option exponentiation.threshold 512 in
/-- A base-field coordinate's high word fits the EIP-2537 128-bit slot the contract
    checks (AccumulatorHelpers.yul:126). -/
theorem eipCoord_hi_lt_128 (x : Nat) (hx : x < accFpModulus) : x / 2 ^ 256 < 2 ^ 128 := by
  have key : (2 : Nat) ^ 256 * 2 ^ 128 = 256 ^ 48 := by
    rw [← Nat.pow_add, show (256 : Nat) + 128 = 384 from rfl, pow_256_48]
  have hlt : x < 2 ^ 256 * 2 ^ 128 := by
    rw [key]
    exact Nat.lt_of_lt_of_le hx (Nat.le_of_lt accFpModulus_lt_256_48)
  exact Nat.div_lt_of_lt_mul hlt

set_option exponentiation.threshold 512 in
/-- A 256-bit word's big-endian bytes are the 32 bytes the emitter writes for its
    value. -/
theorem wordToBytesBE_natToBytesBE (n : Nat) (hn : n < 2 ^ 256) :
    wordToBytesBE (BitVec.ofNat 256 n) = natToBytesBE n 32 := by
  show natToBytesBE (BitVec.ofNat 256 n).toNat 32 = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

/-- **Zero-prefix case of the split**: the n zero bytes followed by lo's m bytes are
    lo's m + n bytes. Spelled separately because applying natToBytesBE_split with a
    zero high part asks the elaborator to reduce 0 * 256^m inside a unification
    problem, which times out at the default heartbeat budget (measured: 200k
    heartbeats, no progress). -/
theorem natToBytesBE_zero_prefix (lo m n : Nat) (hlo : lo < 256 ^ m) :
    natToBytesBE lo (m + n) = natToBytesBE 0 n ++ natToBytesBE lo m := by
  have h : (0 : Nat) * 256 ^ m + lo = lo := by rw [Nat.zero_mul, Nat.zero_add]
  nth_rw 1 [← h]
  exact natToBytesBE_split 0 lo m hlo n

/-- **The 16-48 frame lemma for one coordinate**: the two 32-byte words the decoder
    rebuilds from a (hi, lo) pair are the 16 zero pad followed by the 48 big-endian
    bytes of the coordinate. The codec's law speaks of one 48-byte field, the decoder
    emits two 256-bit words, and this lemma says they are the same bytes. -/
theorem eipCoordFrame (x : Nat) (hx : x / 2 ^ 256 < 2 ^ 128) :
    wordToBytesBE (BitVec.ofNat 256 (x / 2 ^ 256)) ++
        wordToBytesBE (BitVec.ofNat 256 (x % 2 ^ 256)) =
      natToBytesBE 0 16 ++ natToBytesBE x 48 := by
  -- Write `x = hi * 2^256 + lo`. Its 48-byte encoding is `hi` on 16 bytes then `lo` on 32
  -- (`natToBytesBE_split`, `h1`), and the 32-byte encoding of `hi < 2^128` is 16 zero bytes then
  -- `hi` on 16 (`natToBytesBE_zero_prefix`, `h2`). Both words are below 2^256, so `wordToBytesBE`
  -- is their 32-byte encoding; reassociate and fold `h1` back.
  have hB : 0 < (2 : Nat) ^ 256 := Nat.pow_pos (by decide : 0 < (2 : Nat))
  have hsum : (x / 2 ^ 256) * 2 ^ 256 + x % 2 ^ 256 = x := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hlo : x % 2 ^ 256 < 256 ^ 32 := by
    rw [pow_256_32]; exact Nat.mod_lt x hB
  have hhi : x / 2 ^ 256 < 256 ^ 16 := by
    rw [pow_256_16]; exact hx
  have h1 : natToBytesBE x 48 =
      natToBytesBE (x / 2 ^ 256) 16 ++ natToBytesBE (x % 2 ^ 256) 32 := by
    have h2' : x = (x / 2 ^ 256) * 256 ^ 32 + x % 2 ^ 256 := by
      rw [pow_256_32]
      exact hsum.symm
    nth_rw 1 [h2']
    exact natToBytesBE_split (x / 2 ^ 256) (x % 2 ^ 256) 32 hlo 16
  have h2 : natToBytesBE (x / 2 ^ 256) 32 =
      natToBytesBE 0 16 ++ natToBytesBE (x / 2 ^ 256) 16 :=
    natToBytesBE_zero_prefix (x / 2 ^ 256) 16 16 hhi
  have h128 : x / 2 ^ 256 < 2 ^ 256 := Nat.lt_of_lt_of_le hx (by
    have : (2 : Nat) ^ 128 ≤ 2 ^ 256 := by
      rw [show (256 : Nat) = 128 + 128 from rfl, Nat.pow_add]
      exact Nat.le_mul_self (2 ^ 128)
    exact this)
  rw [wordToBytesBE_natToBytesBE _ h128,
      wordToBytesBE_natToBytesBE _ (Nat.mod_lt x hB), h2, bytes_append_assoc, ← h1]

set_option exponentiation.threshold 512 in
/-- The full 16-48-16-48 EIP-2537 G1 frame: two coordinates, each written as a high and a
    low 256-bit word, are the padded 128-byte encoding (the four words the contract's
    `load_acc_point` stores, AccumulatorHelpers.yul:204-209). -/
theorem eipFrame (x y : Nat) (hx : x / 2 ^ 256 < 2 ^ 128) (hy : y / 2 ^ 256 < 2 ^ 128) :
    (wordToBytesBE (BitVec.ofNat 256 (x / 2 ^ 256)) ++
        wordToBytesBE (BitVec.ofNat 256 (x % 2 ^ 256))) ++
      (wordToBytesBE (BitVec.ofNat 256 (y / 2 ^ 256)) ++
        wordToBytesBE (BitVec.ofNat 256 (y % 2 ^ 256))) =
      natToBytesBE 0 16 ++ natToBytesBE x 48 ++ natToBytesBE 0 16 ++ natToBytesBE y 48 := by
  rw [eipCoordFrame x hx, eipCoordFrame y hy, ← bytes_append_assoc]

/-! ### The limb ↔ word bridge: what the encoder packs, the loader reads back

  `encodeAccCoordWords` packs the `numLimbs` radix-`2^numLimbBits` limbs of a
  coordinate into `limbsPerInstance` limbs per emitted native word; `loadAccCoordShifted`
  reads limb `i` back out of word `i / limbsPerInstance` at bit offset
  `numLimbBits * (i % limbsPerInstance)`. For the deployed 7x56 shape the two words hold
  4 and 3 limbs, so the last chunk is short: that is the `min 4 (7 - 4*j)` split the
  packing check performs, and the reason the two chunk bounds below are 2^224 and 2^168
  rather than two copies of 2^224.

  The ingredients are `ofLowDigits_digit` (above), a `foldl` → `ofLowDigits` bridge for
  the loader's outer sum, and the short-chunk case split.
  -/

/-- `a.toList.toArray = a`, the direction core does not state under a usable name (core
    has `List.toList_toArray`, the other way round). `Array.toList_inj` turns one into
    the other, which is why this is one line and not a new idea. -/
private theorem array_toList_toArray {α : Type} (a : Array α) : a.toList.toArray = a :=
  by cases a with | mk l => simp

/-- **The `foldl` → `ofLowDigits` bridge for the outer limb sum.** `loadAccCoordShifted`
    accumulates `acc + g i * B ^ i` over `List.range n`, which is positional notation in
    base `B` over the digit list `map g (range n)`. `foldl_horner_eq_ofLowDigits`
    (Common/Bytes.lean:192) is the Horner form `acc * b + f x`, which does not apply:
    the loader never multiplies the accumulator by the base, it multiplies each digit by
    a power of the base and adds. -/
private theorem foldl_range_add_pow_eq_ofLowDigits (B : Nat) (g : Nat → Nat) (n : Nat) :
    (List.range n).foldl (fun acc i => acc + g i * B ^ i) 0
      = ofLowDigits B ((List.range n).map g) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.map_append, List.map_singleton,
          ofLowDigits_append, ih, List.length_map, List.length_range, ofLowDigits_singleton]
      simp only [List.foldl_cons, List.foldl_nil, Nat.mul_comm]

/-- **The short-chunk case split.** For the
    7x56 shape the packing check (yul:72-96) looks at `min 4 (7 - 4*j)` limbs in word
    `j`: 4 in word 0 (224 bits used) and 3 in word 1 (168 bits used). Two words, two
    bounds, and the second is the short chunk - which is why the hypothesis list is
    asymmetric. Stated for the concrete shape rather than in general because the `min`
    only splits two ways here. -/
private theorem checkAccCoordPacking_two_words (W0 W1 : Nat) (h0 : W0 < 2 ^ 224) (h1 : W1 < 2 ^ 168) :
    checkAccCoordPacking (AccumulatorEncoding.new 0 7 56)
      #[BitVec.ofNat 256 W0, BitVec.ofNat 256 W1] 0 = true := by
  -- Unfold the check for the concrete 7x56 shape and evaluate the loop over the two word indices.
  -- Word 0 must be below `2 ^ (4 * 56) = 2^224` and word 1 below `2 ^ (3 * 56) = 2^168`; both words
  -- are below 2^256, so `BitVec.ofNat` does not truncate them, and `h0`, `h1` close the two cases.
  unfold checkAccCoordPacking
  dsimp only [AccumulatorEncoding.new]
  show ((List.range 2).all fun wordIdx =>
      if min 4 (7 - wordIdx * 4) * 56 < 256 then
        decide ((#[BitVec.ofNat 256 W0, BitVec.ofNat 256 W1].getD (0 + wordIdx) 0).toNat
          < 2 ^ (min 4 (7 - wordIdx * 4) * 56))
      else true) = true
  rw [show (List.range 2 : List Nat) = [0, 1] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true]
  rw [Bool.and_eq_true]
  refine ⟨?_, ?_⟩
  · have hc : min 4 (7 - 0 * 4) * 56 < 256 := by decide
    rw [ite_eq_left hc, decide_eq_true_eq]
    show W0 % 2 ^ 256 < 2 ^ 224
    rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h0
      (Nat.pow_le_pow_right (by decide) (by omega)))]
  · have hc : min 4 (7 - 1 * 4) * 56 < 256 := by decide
    rw [ite_eq_left hc, decide_eq_true_eq]
    show W1 % 2 ^ 256 < 2 ^ 168
    rwa [Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le h1
      (Nat.pow_le_pow_right (by decide) (by omega)))]

/-- The shared computation behind `loadAccCoordShifted_encode` and
    `encodeAccCoordWords_packingOk`: both conclusions are read off the single fact that
    the two emitted words are the two limb chunks of `v = (c + p - 1) % p`. Proved once
    because both need the same setup. -/
theorem encodeAccCoordWords_core (enc : AccumulatorEncoding)
    (hshape : enc.limbShapeOk = true) (c : Nat) :
    loadAccCoordShifted enc (encodeAccCoordWords enc c) 0
        = (c + accFpModulus - 1) % accFpModulus
      ∧ checkAccCoordPacking enc (encodeAccCoordWords enc c) 0 = true := by
  -- Fix the shape to 7 limbs of 56 bits, 4 limbs per word, 2 words. With `v` the shifted value and
  -- `f i` its limbs, the two emitted words are `W0`, the value of limbs 0–3, and `W1`, that of
  -- limbs 4–6 (`henc`). The loader reads limb `i` back from word `i / 4` (`ofLowDigits_digit`,
  -- `hg0`–`hg6`) and sums them to `v` (`foldl_range_add_pow_eq_ofLowDigits`,
  -- `biFromLimbs_biToLimbs`); the packing check passes because `W0 < 2^224` and `W1 < 2^168`.
  simp [AccumulatorEncoding.limbShapeOk, accLimbs, accLimbBits, Bool.and_eq_true] at hshape
  -- (1) the shape: 7 limbs of 56 bits, 4 limbs per word, 2 words
  have hnl : enc.numLimbs = 7 := hshape.1
  have hbits : enc.numLimbBits = 56 := hshape.2
  have hlpw : enc.limbsPerInstance = 4 := by
    show max 1 (254 / enc.numLimbBits) = 4
    rw [hbits]; rfl
  have hcw : enc.coordinateWords = 2 := by
    show divCeil enc.numLimbs enc.limbsPerInstance = 2
    rw [hnl, hlpw]; rfl
  have hpos : 0 < accFpModulus := by decide
  have hB : 0 < (2 : Nat) ^ 56 := Nat.pow_pos (by decide)
  have h2pos : (2 : Nat) > 0 := by decide
  -- (2) the shifted value `v` fits in 7 limbs, and its limbs `f i` recombine to `v`
  set v := (c + accFpModulus - 1) % accFpModulus with hvdef
  have hv : v < accFpModulus := Nat.mod_lt _ hpos
  have hfit : v < 2 ^ (56 * 7) := by
    have h384 : accFpModulus < 2 ^ 384 := by rw [← pow_256_48]; exact accFpModulus_lt_256_48
    have hle : (2 : Nat) ^ 384 ≤ 2 ^ (56 * 7) := Nat.pow_le_pow_right h2pos (by omega)
    exact Nat.lt_trans hv (Nat.lt_of_lt_of_le h384 hle)
  set f := fun (i : Nat) => v / 2 ^ (56 * i) % 2 ^ 56 with hfdef
  have hlimbs : (biToLimbs 7 56 v).toList = (List.range 7).map f := rfl
  have hfdig : ∀ i, f i < 2 ^ 56 := fun i => Nat.mod_lt _ hB
  have hof : ofLowDigits (2 ^ 56) ((List.range 7).map f) = v := by
    have h1 : ofLowDigits (2 ^ 56) ((biToLimbs 7 56 v).toList) = v := by
      rw [← biFromLimbs_eq_ofLowDigits, array_toList_toArray, biFromLimbs_biToLimbs 7 56 v hfit]
    rwa [hlimbs] at h1
  -- (3) the two word values `W0` and `W1` and their bounds
  set W0 := ofLowDigits (2 ^ 56) [f 0, f 1, f 2, f 3] with hW0def
  set W1 := ofLowDigits (2 ^ 56) [f 4, f 5, f 6] with hW1def
  have hmap4 : [f 0, f 1, f 2, f 3] = List.map f [0, 1, 2, 3] := rfl
  have hmap3 : [f 4, f 5, f 6] = List.map f [4, 5, 6] := rfl
  have hd0 : ∀ x ∈ [f 0, f 1, f 2, f 3], x < 2 ^ 56 := by
    rw [hmap4]
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hfdig i
  have hd1 : ∀ x ∈ [f 4, f 5, f 6], x < 2 ^ 56 := by
    rw [hmap3]
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hfdig i
  have hW0b : W0 < 2 ^ 224 := by
    have h := ofLowDigits_lt_pow hB [f 0, f 1, f 2, f 3] hd0
    refine Nat.lt_of_lt_of_le h ?_
    show (2 ^ 56) ^ 4 ≤ 2 ^ 224
    rw [← Nat.pow_mul]
  have hW1b : W1 < 2 ^ 168 := by
    have h := ofLowDigits_lt_pow hB [f 4, f 5, f 6] hd1
    refine Nat.lt_of_lt_of_le h ?_
    show (2 ^ 56) ^ 3 ≤ 2 ^ 168
    rw [← Nat.pow_mul]
  have hW0lt : W0 < 2 ^ 256 := Nat.lt_of_lt_of_le hW0b (Nat.pow_le_pow_right h2pos (by omega))
  have hW1lt : W1 < 2 ^ 256 := Nat.lt_of_lt_of_le hW1b (Nat.pow_le_pow_right h2pos (by omega))
  -- (4) the encoder emits exactly `W0` and `W1`
  have hex0 : biFromLimbs 56 ((biToLimbs 7 56 v).extract 0 4) = W0 := by
    rw [biFromLimbs_eq_ofLowDigits, Array.toList_extract, hlimbs]
    show ofLowDigits (2 ^ 56) [f 0, f 1, f 2, f 3] = W0
    exact hW0def.symm
  have hex1 : biFromLimbs 56 ((biToLimbs 7 56 v).extract 4 8) = W1 := by
    rw [biFromLimbs_eq_ofLowDigits, Array.toList_extract, hlimbs]
    show ofLowDigits (2 ^ 56) [f 4, f 5, f 6] = W1
    exact hW1def.symm
  have henc : encodeAccCoordWords enc c = #[BitVec.ofNat 256 W0, BitVec.ofNat 256 W1] := by
    unfold encodeAccCoordWords
    dsimp only
    rw [← hvdef, hnl, hbits, hlpw, hcw]
    show (List.map (fun j =>
          BitVec.ofNat 256 (biFromLimbs 56
            ((biToLimbs 7 56 v).extract (j * 4) ((j + 1) * 4)))) [0, 1]).toArray = _
    simp only [List.map_cons, List.map_nil, Nat.one_mul]
    rw [hex0, hex1]
  have hW0to : (BitVec.ofNat 256 W0).toNat = W0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW0lt]
  have hW1to : (BitVec.ofNat 256 W1).toNat = W1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW1lt]
  -- (5) the loader's limb `i` is `f i`, read from word `i / 4`
  let inst : Array Word256 := #[BitVec.ofNat 256 W0, BitVec.ofNat 256 W1]
  let g := fun (i : Nat) => (inst.getD (0 + i / 4) 0).toNat / 2 ^ (56 * (i % 4)) % 2 ^ 56
  have hg0 : g 0 = f 0 := by
    show (BitVec.ofNat 256 W0).toNat / 2 ^ 0 % 2 ^ 56 = f 0
    rw [hW0to, hW0def]
    exact ofLowDigits_digit (2 ^ 56) hB [f 0, f 1, f 2, f 3] hd0 0 (f 0) [f 1, f 2, f 3] rfl
  have hg1 : g 1 = f 1 := by
    show (BitVec.ofNat 256 W0).toNat / 2 ^ 56 % 2 ^ 56 = f 1
    rw [hW0to, hW0def]
    exact ofLowDigits_digit (2 ^ 56) hB [f 0, f 1, f 2, f 3] hd0 1 (f 1) [f 2, f 3] rfl
  have hg2 : g 2 = f 2 := by
    show (BitVec.ofNat 256 W0).toNat / 2 ^ 112 % 2 ^ 56 = f 2
    rw [hW0to, hW0def]
    exact ofLowDigits_digit (2 ^ 56) hB [f 0, f 1, f 2, f 3] hd0 2 (f 2) [f 3] rfl
  have hg3 : g 3 = f 3 := by
    show (BitVec.ofNat 256 W0).toNat / 2 ^ 168 % 2 ^ 56 = f 3
    rw [hW0to, hW0def]
    exact ofLowDigits_digit (2 ^ 56) hB [f 0, f 1, f 2, f 3] hd0 3 (f 3) [] rfl
  have hg4 : g 4 = f 4 := by
    show (BitVec.ofNat 256 W1).toNat / 2 ^ 0 % 2 ^ 56 = f 4
    rw [hW1to, hW1def]
    exact ofLowDigits_digit (2 ^ 56) hB [f 4, f 5, f 6] hd1 0 (f 4) [f 5, f 6] rfl
  have hg5 : g 5 = f 5 := by
    show (BitVec.ofNat 256 W1).toNat / 2 ^ 56 % 2 ^ 56 = f 5
    rw [hW1to, hW1def]
    exact ofLowDigits_digit (2 ^ 56) hB [f 4, f 5, f 6] hd1 1 (f 5) [f 6] rfl
  have hg6 : g 6 = f 6 := by
    show (BitVec.ofNat 256 W1).toNat / 2 ^ 112 % 2 ^ 56 = f 6
    rw [hW1to, hW1def]
    exact ofLowDigits_digit (2 ^ 56) hB [f 4, f 5, f 6] hd1 2 (f 6) [] rfl
  have hmap : (List.range 7).map g = (List.range 7).map f := by
    show [g 0, g 1, g 2, g 3, g 4, g 5, g 6] = [f 0, f 1, f 2, f 3, f 4, f 5, f 6]
    rw [hg0, hg1, hg2, hg3, hg4, hg5, hg6]
  -- (6) the loader's sum is positional notation over the limbs, and the packing check passes
  have hfold : loadAccCoordShifted enc inst 0
      = ofLowDigits (2 ^ 56) ((List.range 7).map g) := by
    unfold loadAccCoordShifted
    rw [hnl, hbits, hlpw]
    show (List.range 7).foldl (fun acc i => acc + g i * 2 ^ (56 * i)) 0 = _
    have key : (fun acc i => acc + g i * 2 ^ (56 * i))
        = (fun acc i => acc + g i * (2 ^ 56) ^ i) := by
      funext acc i
      show acc + g i * 2 ^ (56 * i) = acc + g i * (2 ^ 56) ^ i
      rw [Nat.pow_mul]
    rw [key, foldl_range_add_pow_eq_ofLowDigits]
  have hpack : checkAccCoordPacking enc inst 0 = true := by
    unfold checkAccCoordPacking
    rw [hcw, hnl, hlpw, hbits]
    exact checkAccCoordPacking_two_words W0 W1 hW0b hW1b
  -- (7) assemble both conclusions
  have hleft : loadAccCoordShifted enc (encodeAccCoordWords enc c) 0 = v := by
    rw [henc, hfold, hmap, hof]
  have hright : checkAccCoordPacking enc (encodeAccCoordWords enc c) 0 = true := by
    rw [henc]
    exact hpack
  exact ⟨hleft, hright⟩

/-- **The loader inverts the encoder.** The shifted-limb loader reads back exactly the
    shifted value the encoder packed: for the deployed 7x56 shape, `loadAccCoordShifted`
    of `encodeAccCoordWords enc c` is `(c + p - 1) mod p`. The `- 1` shift belongs to the
    encoder, so the conclusion is not `c`; `decodeAccCoord_encode` is where the shift is
    undone and the coordinate comes back whole.

    The hypothesis `_hc : c < accFpModulus` is not used: the encoder's own reduction
    `v = (c + p - 1) % p` already bounds `v` below `p < 2^384 ≤ 2^(7*56)`, which is all
    the limb round trip consumes, so the identity holds for every `c`. It is kept because
    the contract's domain states it. -/
theorem loadAccCoordShifted_encode (enc : AccumulatorEncoding)
    (hshape : enc.limbShapeOk = true) (c : Nat) (_hc : c < accFpModulus) :
    loadAccCoordShifted enc (encodeAccCoordWords enc c) 0
      = (c + accFpModulus - 1) % accFpModulus :=
  (encodeAccCoordWords_core enc hshape c).1

/-- **What the canonical-packing check accepts.** The words the encoder emits never trip
    `checkAccCoordPacking` (yul:72-96), because each chunk is below its own bit width:
    4 limbs (224 bits) in word 0 and 3 limbs (168 bits) in word 1. Without this the
    decoder's first rejection arm could fire on an honestly generated coordinate, and
    `decodeAccCoord_encode` would not hold. As above, `_hc` is not used, and is kept for
    the same reason. -/
theorem encodeAccCoordWords_packingOk (enc : AccumulatorEncoding)
    (hshape : enc.limbShapeOk = true) (c : Nat) (_hc : c < accFpModulus) :
    checkAccCoordPacking enc (encodeAccCoordWords enc c) 0 = true :=
  (encodeAccCoordWords_core enc hshape c).2

/-
### Witnesses and falsifications for the byte lemmas

    Each lemma above gets two companion theorems: a witness that it holds on a concrete
    input, and a falsification showing that the hypothesis it consumes is needed. All of
    it is at concrete bytes, so none of it needs a VerifierEnv. Nothing checks that these
    companions stay in the tree: deleting one leaves the build green. -/
section Dp23Bytes

/-- **natToBytesBE_split, witness**: a concrete split at a 3-byte low field. -/
theorem natToBytesBE_split_witness :
    natToBytesBE (7 * 256 ^ 3 + 255) 5 = natToBytesBE 7 2 ++ natToBytesBE 255 3 :=
  natToBytesBE_split 7 255 3 (by decide) 2

/-- **natToBytesBE_split, falsification**: the hypothesis lo < 256^m is load-bearing.
    At lo = 256^1 the emitter truncates the low field, so the split equation is false
    and the two sides are different byte strings. -/
theorem natToBytesBE_split_needs_bound :
    natToBytesBE (0 * 256 ^ 1 + 256) 2 ≠ natToBytesBE 0 1 ++ natToBytesBE 256 1 := by decide

/-- **biFromLimbs_biToLimbs, witness**: a value that fits the declared limbs round
    trips exactly. -/
theorem biFromLimbs_biToLimbs_witness :
    biFromLimbs 8 (biToLimbs 3 8 1234) = 1234 :=
  biFromLimbs_biToLimbs 3 8 1234 (by decide)

/-- **biFromLimbs_biToLimbs, falsification**: without the fit hypothesis the limb list
    silently drops the overflow - util.rs:93-98 panics where the port truncates - so
    2^16 does not fit two 8-bit limbs and the round trip does not return it. -/
theorem biFromLimbs_biToLimbs_needs_fit :
    biFromLimbs 8 (biToLimbs 2 8 65536) ≠ 65536 := by decide

/-- **eipCoordFrame, witness at the real curve constant**: the EIP-2537 generator's x
    coordinate satisfies the frame identity, so the lemma is not vacuous on the only
    coordinate the contract actually carries. -/
theorem eipCoordFrame_witness :
    wordToBytesBE (BitVec.ofNat 256 (accGenX / 2 ^ 256)) ++
        wordToBytesBE (BitVec.ofNat 256 (accGenX % 2 ^ 256)) =
      natToBytesBE 0 16 ++ natToBytesBE accGenX 48 :=
  eipCoordFrame accGenX (eipCoord_hi_lt_128 accGenX (by decide))

set_option exponentiation.threshold 512 in
/-- **eipCoordFrame, falsification**: the 128-bit bound on the high word is the
    contract's own check (AccumulatorHelpers.yul:113) and it is load-bearing. At
    x = 2^384 the high word is 2^128, which does not fit the 16-byte pad, and the
    48-byte emitter truncates the whole value to zero bytes. -/
theorem eipCoordFrame_needs_hi_bound :
    wordToBytesBE (BitVec.ofNat 256 ((2 ^ 384) / 2 ^ 256)) ++
        wordToBytesBE (BitVec.ofNat 256 ((2 ^ 384) % 2 ^ 256)) ≠
      natToBytesBE 0 16 ++ natToBytesBE (2 ^ 384) 48 := by decide

/-- The frame identity computed, at the widths the EIP-2537 encoding actually uses. -/
def eipFrameKats_ok : Bool :=
  (natToBytesBE (accGenX / 2 ^ 256) 16 ++ natToBytesBE (accGenX % 2 ^ 256) 32 ==
      natToBytesBE accGenX 48) &&
  (wordToBytesBE (BitVec.ofNat 256 (accGenX / 2 ^ 256)) ++
      wordToBytesBE (BitVec.ofNat 256 (accGenX % 2 ^ 256)) ==
      natToBytesBE 0 16 ++ natToBytesBE accGenX 48) &&
  (natToBytesBE 0 16 ++ natToBytesBE accGenX 48 ++ natToBytesBE 0 16 ++
      natToBytesBE accGenY 48).size == 128

#guard eipFrameKats_ok
set_option exponentiation.threshold 512 in
/-- **`loadAccCoordShifted_encode`, witness**: at the real generator coordinate the
    loader returns the shifted value `x - 1`, which is what the sentinel design says
    it must. Computed, not cited: `decide` runs the encoder and the loader on the
    actual BLS12-381 generator. -/
theorem loadAccCoordShifted_encode_witness :
    loadAccCoordShifted (AccumulatorEncoding.new 0 7 56)
        (encodeAccCoordWords (AccumulatorEncoding.new 0 7 56) accGenX) 0 = accGenX - 1 := by decide

set_option exponentiation.threshold 512 in
/-- **`loadAccCoordShifted_encode`, falsification**: the 7x56 shape hypothesis is
    load-bearing. At 3 limbs the encoder truncates `v` to the low 168 bits and the
    loader faithfully reads back the truncation, so the identity fails, which is
    why the theorem requires `limbShapeOk`. -/
theorem loadAccCoordShifted_encode_needs_shape :
    loadAccCoordShifted (AccumulatorEncoding.new 0 3 56)
        (encodeAccCoordWords (AccumulatorEncoding.new 0 3 56) accGenX) 0
      ≠ (accGenX + accFpModulus - 1) % accFpModulus := by decide

set_option exponentiation.threshold 512 in
/-- **`encodeAccCoordWords_packingOk`, witness**: the honest words pass the contract's
    canonical-packing check at the generator coordinate. -/
theorem encodeAccCoordWords_packingOk_witness :
    checkAccCoordPacking (AccumulatorEncoding.new 0 7 56)
      (encodeAccCoordWords (AccumulatorEncoding.new 0 7 56) accGenX) 0 = true := by decide

set_option exponentiation.threshold 512 in
/-- **`checkAccCoordPacking`, falsification**: the check is not vacuous and it is not
    implied by the limb sum. A word with bit 224 set and nothing else reconstructs to
    the same limb sum (0: no limb reaches bit 224), yet the packing check rejects it.
    That is the canonicity the check exists for, and it is why the round trip needs
    `encodeAccCoordWords_packingOk` as a separate fact rather than reading it off the
    value identity. -/
theorem encodeAccCoordWords_packingOk_needs_check :
    checkAccCoordPacking (AccumulatorEncoding.new 0 7 56)
        (#[BitVec.ofNat 256 (2 ^ 224), 0] : Array Word256) 0 = false ∧
    loadAccCoordShifted (AccumulatorEncoding.new 0 7 56)
        (#[BitVec.ofNat 256 (2 ^ 224), 0] : Array Word256) 0 = 0 := by decide

end Dp23Bytes

/-! ## 8. The encoder direction of the coordinate reader

  `decodeAccCoord` (yul:98-127) is the contract's reader of one coordinate.
  `loadAccCoordShifted_encode` says the limb sum the loader computes is the shifted
  value the encoder packed. This section closes the round trip: feed the encoder's
  own words back through the reader and get the coordinate out
  (`decodeAccCoord_encode`).

  The range check, and the way round it. The `decodeAccCoord` range check is written the
  way the contract writes it, as a `(hi, lo)` comparison against `BLS_P_HI` /
  `BLS_P_MINUS_ONE_LO` (yul:102-107), so proving it accepts every `v < p` means
  moving between `v < p` and `v / 2^256 < p / 2^256`. Routing that through the
  generic division lemmas (`Nat.div_le_div_right` and friends) blows the kernel
  recursion limit in this elaboration context: their implicit divisor is the 2^256-scale
  numeral. The way round it is to keep the divisor concrete and derive the comparison from
  the split of `p` itself. `plimb_split` and its siblings are closed equations between
  numerals, so each is a `decide` and no division lemma is ever asked to instantiate a
  2^256-scale implicit; the only symbolic division facts left are `Nat.div_add_mod` and
  `Nat.div_lt_of_lt_mul`, both applied at the literal `2 ^ 256`.

  A second difficulty: `simp` evaluates the literal
  `2 ^ 256` while normalising a `decide` goal, so a hypothesis stated with the
  unevaluated power no longer matches and `simp [h]` silently fails. Every Bool readback
  below therefore goes through `simp only [decide_eq_true_eq]` (or `not_decide`), which
  converts the goal to a Prop without touching the numerals. -/
set_option exponentiation.threshold 512 in
/-- The base-field modulus split at the 256-bit boundary the contract range check uses:
    p = pHi * 2^256 + pLo + 1. Closed numerals, so this is a decide. -/
theorem plimb_split : accFpModulus = accFpHi * 2 ^ 256 + accFpMinusOneLo + 1 := by decide

set_option exponentiation.threshold 512 in
/-- The high limb fits the EIP-2537 128-bit slot the contract checks (yul:126). -/
theorem plimb_hi_eq : accFpHi < 2 ^ 128 := by decide

/-- The low limb is a proper residue, which is what makes the split above a
    division-with-remainder and not just an equation. -/
theorem plimb_lo_lt : accFpMinusOneLo < 2 ^ 256 :=
  Nat.mod_lt _ (Nat.pow_pos (by decide : 0 < (2 : Nat)))

/-- p - 1 in the contract own (hi, lo) pieces. -/
theorem plimb_pred : accFpModulus - 1 = accFpHi * 2 ^ 256 + accFpMinusOneLo := by
  rw [plimb_split]
  omega

set_option exponentiation.threshold 512 in
/-- The sentinel value p - 1 splits into exactly (accFpHi, accFpMinusOneLo), which is
    what isBlsPMinusOne tests - so the sentinel arm fires on p - 1 and nothing else.
    Closed numerals: both halves are a decide, not a division argument. -/
theorem plimb_pred_hi : (accFpModulus - 1) / 2 ^ 256 = accFpHi := by decide

set_option exponentiation.threshold 512 in
/-- The low word of `p - 1` is `accFpMinusOneLo`. -/
theorem plimb_pred_lo : (accFpModulus - 1) % 2 ^ 256 = accFpMinusOneLo := by decide

/-- The shifted encoder maps coordinate 0 to the sentinel p - 1, and every other
    in-field coordinate c to c - 1. This is the minus-one shift of field_chip.rs:131
    stated as an equation about the value the loader computes. -/
theorem encodeAccCoord_shift_value (c : Nat) (hc : c < accFpModulus) :
    (c + accFpModulus - 1) % accFpModulus = if c = 0 then accFpModulus - 1 else c - 1 := by
  -- Case on `c`. For 0 the value `p - 1` is below `p`, so the `mod` does nothing. For `k + 1` the
  -- sum is `k + p`, whose remainder mod `p` is `k` because `k < p`.
  have hpos : 0 < accFpModulus := by decide
  cases c with
  | zero =>
      have h1 : (0 + accFpModulus - 1) % accFpModulus = accFpModulus - 1 :=
        Nat.mod_eq_of_lt (Nat.sub_lt hpos (by decide : (0 : Nat) < 1))
      rw [h1]
      simp
  | succ k =>
      have hlt : k < accFpModulus := by omega
      rw [ite_eq_right (Nat.succ_ne_zero k), Nat.add_sub_cancel,
          show k + 1 + accFpModulus - 1 = k + accFpModulus from by omega,
          Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hlt]

/-- **The range check accepts every value below p**: the contract's (hi, lo) comparison
    (yul:102-107) plus the 128-bit high-word check (yul:126), as a concrete Bool equation
    a caller can rewrite with. -/
theorem decodeAccCoord_accepts_of_lt (v : Nat) (hv : v < accFpModulus) :
    ((v / 2 ^ 256 < accFpHi ||
          ((v / 2 ^ 256 == accFpHi) && ! (v % 2 ^ 256 > accFpMinusOneLo))) &&
      v / 2 ^ 256 < 2 ^ 128) = true := by
  -- Write `v = hi * 2^256 + lo`. From `v < p = pHi * 2^256 + pLo + 1` get `hi ≤ pHi` (`hhi_le`).
  -- The 128-bit check is `eipCoord_hi_lt_128`. For the comparison, split on `hi < pHi`: if so the
  -- first disjunct holds; otherwise `hi = pHi`, and `v < p` forces `lo ≤ pLo` (`hle2`), so the
  -- second disjunct holds.
  -- (1) the bound `hi ≤ pHi` from `v < p`
  have hB : 0 < (2 : Nat) ^ 256 := Nat.pow_pos (by decide)
  have hlo : v % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt v hB
  have hsum : (v / 2 ^ 256) * 2 ^ 256 + v % 2 ^ 256 = v := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hstep : accFpHi * 2 ^ 256 + accFpMinusOneLo + 1 ≤ accFpHi * 2 ^ 256 + 2 ^ 256 := by
    rw [Nat.add_assoc, Nat.add_le_add_iff_left]
    exact Nat.succ_le_of_lt plimb_lo_lt
  have h3 : accFpHi * 2 ^ 256 + 2 ^ 256 = 2 ^ 256 * (accFpHi + 1) :=
    calc accFpHi * 2 ^ 256 + 2 ^ 256 = 2 ^ 256 * accFpHi + 2 ^ 256 := by rw [Nat.mul_comm]
      _ = 2 ^ 256 * (accFpHi + 1) := by rw [Nat.mul_add, Nat.mul_one]
  have hmul : v < 2 ^ 256 * (accFpHi + 1) :=
    Nat.lt_of_lt_of_le
      (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hv (Nat.le_of_eq plimb_split)) hstep)
      (Nat.le_of_eq h3)
  have hhi_le : v / 2 ^ 256 ≤ accFpHi :=
    Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hmul)
  -- (2) the 128-bit check, then the comparison by cases on `hi < pHi`
  rw [Bool.and_eq_true]
  refine ⟨?_, by simp only [decide_eq_true_eq]; exact eipCoord_hi_lt_128 v hv⟩
  rw [Bool.or_eq_true]
  by_cases hlt : v / 2 ^ 256 < accFpHi
  · exact Or.inl (by simp only [decide_eq_true_eq]; exact hlt)
  · have heq : v / 2 ^ 256 = accFpHi :=
      Nat.le_antisymm hhi_le (Nat.le_of_not_lt hlt)
    have hle2 : v % 2 ^ 256 ≤ accFpMinusOneLo := by
      rw [heq] at hsum
      have hv' : v < accFpHi * 2 ^ 256 + accFpMinusOneLo + 1 :=
        Nat.lt_of_lt_of_le hv (Nat.le_of_eq plimb_split)
      rw [← hsum] at hv'
      rw [Nat.add_assoc] at hv'
      exact Nat.le_of_lt_succ (Nat.add_lt_add_iff_left.mp hv')
    refine Or.inr ?_
    rw [Bool.and_eq_true, heq]
    refine ⟨by decide, ?_⟩
    have hne : ¬ (accFpMinusOneLo < v % 2 ^ 256) := Nat.not_lt.mpr hle2
    cases hd : decide (v % 2 ^ 256 > accFpMinusOneLo) with
    | true => exact absurd (of_decide_eq_true hd) hne
    | false => rfl

/-- The sentinel test fires at p - 1, and nowhere below it. -/
theorem isBlsPMinusOne_at_pred :
    isBlsPMinusOne ((accFpModulus - 1) / 2 ^ 256) ((accFpModulus - 1) % 2 ^ 256) = true := by
  rw [plimb_pred_hi, plimb_pred_lo]
  rfl

/-- The sentinel test does not fire on any value below `p - 1`. -/
theorem isBlsPMinusOne_ne_of_lt_pred (v : Nat) (hv : v < accFpModulus - 1) :
    ¬ (isBlsPMinusOne (v / 2 ^ 256) (v % 2 ^ 256) = true) := by
  -- If the test fired, the high and low words of `v` would be those of `p - 1` (`h1`, `h2`), so `v
  -- = p - 1` by `plimb_pred` and `Nat.div_add_mod`, contradicting `hv`; `omega` closes it.
  intro h
  unfold isBlsPMinusOne at h
  rw [Bool.and_eq_true] at h
  have h1 : v / 2 ^ 256 = accFpHi := Nat.eq_of_beq_eq_true h.1
  have h2 : v % 2 ^ 256 = accFpMinusOneLo := Nat.eq_of_beq_eq_true h.2
  have hsum : (v / 2 ^ 256) * 2 ^ 256 + v % 2 ^ 256 = v := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [h1, h2, ← plimb_pred] at hsum
  omega

/-- **The encoder direction of the coordinate reader.** Feeding the words
    `encodeAccCoordWords` emits for a coordinate below the modulus back through
    `decodeAccCoord`, for the 7x56 shape, returns the coordinate whole, in the EIP-2537
    `(hi, lo)` split the contract's callers want: the minus-one shift is undone by the
    `+1` at yul:109-121, the packing check accepts the honest words, and coordinate 0
    comes back as `(0, 0)` through the sentinel arm. Used by the round trips of
    AccumulatorVerdict.lean. -/
theorem decodeAccCoord_encode (enc : AccumulatorEncoding)
    (hshape : enc.limbShapeOk = true) (c : Nat) (hc : c < accFpModulus) :
    decodeAccCoord enc (encodeAccCoordWords enc c) 0 = some (c / 2 ^ 256, c % 2 ^ 256) := by
  -- Unfold `decodeAccCoord` and rewrite with the two encoder facts, the loaded shifted value
  -- (`loadAccCoordShifted_encode`) and the packing check (`encodeAccCoordWords_packingOk`); the
  -- range check passes by `decodeAccCoord_accepts_of_lt`. Then case on `c`: 0 loads `p - 1`, where
  -- the sentinel test fires and returns `(0, 0)`; `k + 1` loads `k`, below `p - 1`, where it does
  -- not, and the `+1` gives back `k + 1`.
  have hpos : 0 < accFpModulus := by decide
  have hv : (c + accFpModulus - 1) % accFpModulus < accFpModulus := Nat.mod_lt _ hpos
  have hpack : checkAccCoordPacking enc (encodeAccCoordWords enc c) 0 = true :=
    encodeAccCoordWords_packingOk enc hshape c hc
  have hload : loadAccCoordShifted enc (encodeAccCoordWords enc c) 0 =
      (c + accFpModulus - 1) % accFpModulus :=
    loadAccCoordShifted_encode enc hshape c hc
  unfold decodeAccCoord
  dsimp only
  rw [hload, hpack]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  rw [decodeAccCoord_accepts_of_lt ((c + accFpModulus - 1) % accFpModulus) hv]
  simp only [Bool.not_true, Bool.false_eq_true, ite_false]
  cases c with
  | zero =>
      rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt hpos (by decide : (0 : Nat) < 1)),
          isBlsPMinusOne_at_pred]
      simp
  | succ k =>
      have hlt : k < accFpModulus := by omega
      have h1 : (k + 1 + accFpModulus - 1) % accFpModulus = k := by
        rw [show k + 1 + accFpModulus - 1 = k + accFpModulus from by omega,
            Nat.add_mod, Nat.mod_self, Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hlt]
      rw [h1]
      exact ite_eq_right (isBlsPMinusOne_ne_of_lt_pred k (by omega))


/-! ### Index transfers

    The readers only ever look at the first `2 * coordinateWords` words of a point block
    (plus the flag word at `2 * coordinateWords`), so unrelated words before or after cannot
    change what they compute. The transfer lemmas below let the round trips be stated about
    a whole instance array while being proved one block at a time.

    `Array.getD_append` does not exist. `List.getD_append` and `List.getD_append_right`
    exist in `Mathlib.Data.List.GetD`, which is not in this file's import closure, so the
    two list transfers below are proved by hand rather than by adding an import to this
    widely imported file. Note also that `0 + j` is not definitionally `j` (`Nat.add`
    recurses on its second argument), so a `show` that drops a leading `0 +` fails and
    needs `simp only [Nat.zero_add]` instead. -/

/-- `getD` on an array is `getD` on its list. -/
private theorem getD_toList {α : Type} (a : Array α) (i : Nat) (d : α) :
    a.getD i d = a.toList.getD i d := by
  cases a
  simp

/-- For an index inside the left operand, `getD` of a list concatenation reads the left operand. -/
private theorem getD_append_left_list {α : Type} (l l' : List α) (d : α) :
    ∀ n, n < l.length → (l ++ l').getD n d = l.getD n d := by
  -- Induction on the left list, for every index. The empty list has no valid index. For `a :: t`,
  -- index 0 reads `a` on both sides and index `m + 1` steps into `t`, where the induction
  -- hypothesis applies.
  induction l with
  | nil => intro n h; rw [List.length_nil] at h; omega
  | cons a t ih =>
      intro n h
      cases n with
      | zero => rw [List.cons_append, List.getD_cons_zero, List.getD_cons_zero]
      | succ m =>
          have h2 : m < t.length := by simpa using h
          rw [List.cons_append, List.getD_cons_succ, ih m h2, List.getD_cons_succ]

/-- For an index past the left operand, `getD` of a list concatenation reads the right operand at
    the index minus the left operand's length. -/
private theorem getD_append_right_list {α : Type} (l l' : List α) (d : α) :
    ∀ n, l.length ≤ n → (l ++ l').getD n d = l'.getD (n - l.length) d := by
  -- Induction on the left list, for every index. The empty list leaves the index unchanged. For `a
  -- :: t`, index 0 cannot be past `a :: t`; index `m + 1` steps into `t`, the induction hypothesis
  -- applies, and `m + 1 - (t.length + 1) = m - t.length` (`hsub`).
  induction l with
  | nil => intro n _; rfl
  | cons a t ih =>
      intro n h
      cases n with
      | zero => rw [List.length_cons] at h; omega
      | succ m =>
          have h2 : t.length ≤ m := by simpa using h
          have hsub : m + 1 - (a :: t).length = m - t.length := by
            rw [List.length_cons]
            omega
          rw [List.cons_append, List.getD_cons_succ, ih m h2, hsub]

/-- For an index inside the left operand, `getD` of an array concatenation reads the left
    operand. -/
theorem getD_append_left {α : Type} (a b : Array α) (i : Nat) (d : α)
    (hi : i < a.size) : (a ++ b).getD i d = a.getD i d := by
  have h : i < a.toList.length := by
    rw [← Array.size_eq_length_toList]
    exact hi
  rw [getD_toList, Array.toList_append, getD_append_left_list a.toList b.toList d i h]
  exact (getD_toList a i d).symm

/-- `getD` of an array concatenation at `a.size + i` reads the right operand at `i`. -/
theorem getD_append_right {α : Type} (a b : Array α) (i : Nat) (d : α)
    (hi : i < b.size) : (a ++ b).getD (a.size + i) d = b.getD i d := by
  -- Move to lists (`getD_toList`, `Array.toList_append`) and use `getD_append_right_list` at index
  -- `a.size + i`, which is past the left list (`hle`); the index minus the left list's length is
  -- `i` (`hsub`), and `getD_toList` moves back to the array.
  have hlt : i < b.toList.length := by
    rw [← Array.size_eq_length_toList]
    exact hi
  have hle : a.toList.length ≤ a.size + i := by
    rw [← Array.size_eq_length_toList]
    omega
  rw [getD_toList, Array.toList_append,
      getD_append_right_list a.toList b.toList d (a.size + i) hle]
  have hsub : a.size + i - a.toList.length = i := by
    rw [← Array.size_eq_length_toList]
    omega
  rw [hsub, getD_toList]

/-- `getD` of `a ++ #[v]` at `a.size` is `v`. -/
theorem getD_snoc {α : Type} (a : Array α) (v : α) (d : α) :
    (a ++ #[v]).getD a.size d = v := by
  rw [← Nat.add_zero a.size, getD_append_right a (#[v]) 0 d (by simp)]
  simp

/-- **Reading past a prefix.** A reader at `offset` of `pre ++ inst`, with
    `pre.size = offset`, reads `inst`: the word at `offset + j` is `inst.getD j`. The
    accumulator reader reads at `enc.offset` and the encoder emits a tail with no prefix,
    so the round trips of AccumulatorVerdict.lean transfer every read with this lemma.
    It is `getD_append_right` with the length rewritten. -/
theorem getD_append_offset {α : Type} (pre inst : Array α) (offset : Nat)
    (hpre : pre.size = offset) (j : Nat) (d : α) (hj : j < inst.size) :
    (pre ++ inst).getD (offset + j) d = inst.getD j d := by
  rw [← hpre]
  exact getD_append_right pre inst j d hj

/-- One limb chunk per declared coordinate word: the encoder emits exactly
    `coordinateWords` words for a coordinate, which is what makes the block boundaries in
    an instance array line up with what the decoder expects. -/
theorem encodeAccCoordWords_size (enc : AccumulatorEncoding) (c : Nat) :
    (encodeAccCoordWords enc c).size = enc.coordinateWords := by
  unfold encodeAccCoordWords
  dsimp only
  rw [Array.size_eq_length_toList, List.toList_toArray, List.length_map, List.length_range]

/-- **The point block is exactly `2 * coordinateWords + 1` words wide.** Two
    coordinate blocks of `coordinateWords` words each plus the identity-flag word
    (circuits/src/ecc/foreign/ecc_chip.rs:226-239, the point-and-scalar layout). -/
theorem AccMsm.asPublicInputPoint_size {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (enc : AccumulatorEncoding) (codec : G1Codec G₁) (Q : G₁) :
    (AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec Q).size =
      2 * enc.coordinateWords + 1 := by
  unfold AccMsm.asPublicInputPoint
  dsimp only
  rw [Array.size_append, Array.size_append, encodeAccCoordWords_size, encodeAccCoordWords_size,
    Array.size_singleton]
  omega

/-- **The emitted tail, block by block.** For the collapsed point-and-scalar shape
    the round trip is about - one base with one carried scalar per side plus the RHS fixed-base
    tail - the encoder output is exactly point block, scalar, point block, scalar, tail words.
    Stated as one equation rather than as a pile of index arithmetic because every `getD`
    transfer the round trip needs is then a rewrite away. The one-element `Array.foldl` is the
    only awkward part: `Array.foldl` is a bounded loop over indices, so it does not reduce by
    `rfl` and needs `unfold Array.foldl Array.foldlM Array.foldlM.loop` twice. -/
theorem encodeAccInstances_collapsed {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (L R : G₁) (sL sR : Fr p) (tail : Array (String × Fr p)) :
    encodeAccInstances enc codec
        ({ lhs := { bases := #[L], scalars := #[sL], fixedBaseScalars := #[] },
           rhs := { bases := #[R], scalars := #[sR], fixedBaseScalars := tail } }
          : KzgAcc (Fr p) G₁ G₂ Gₜ)
      = AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec L ++ #[frWord sL]
        ++ (AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec R ++ #[frWord sR]
            ++ tail.map (fun x => frWord x.2)) := by
  -- Unfold the encoder down to the per-side `Array.foldl` over the bases. Each side has one base,
  -- and the one-step fold is computed by unfolding `Array.foldl` to its loop (`hfoldL`, `hfoldR`);
  -- mapping the singleton scalar arrays and the empty fixed-base array finishes it.
  unfold encodeAccInstances KzgAcc.asPublicInput AccMsm.asPublicInput
  dsimp only
  have hfoldL : Array.foldl (fun acc Q =>
      acc ++ AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec Q) #[] #[L]
      = AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec L := by
    unfold Array.foldl Array.foldlM Array.foldlM.loop
    simp
    unfold Array.foldlM.loop
    dsimp only
    rfl
  have hfoldR : Array.foldl (fun acc Q =>
      acc ++ AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec Q) #[] #[R]
      = AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec R := by
    unfold Array.foldl Array.foldlM Array.foldlM.loop
    simp
    unfold Array.foldlM.loop
    dsimp only
    rfl
  rw [hfoldL, hfoldR]
  simp only [Array.map_singleton, Array.map_empty, Array.append_empty]

/-- **An array is the `getD` of its own indices.** A reader that reads its tail as
    `(List.range tail).map (fun j => inst.getD (tailIdx + j) 0)` produces a list, so any
    statement about the words it read has to be turned back into a statement about an
    `Array` (used by AccumulatorVerdict.lean). `Array.toList_eq_map_get` and
    `Array.ext_getD` are not available here, so this is proved at the list level with
    `range_succ_map` and lifted by cases. -/
theorem toList_eq_range_getD {α : Type} (a : Array α) (d : α) :
    (List.range a.size).map (fun i => a.getD i d) = a.toList := by
  -- Prove the list version `hlist` by induction on the list: `range_succ_map` splits off index 0,
  -- which reads the head, and the shifted indices read the tail (induction hypothesis). The array
  -- version follows by cases on the array.
  have hlist : ∀ (l : List α), (List.range l.length).map (fun i => l.getD i d) = l := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        rw [List.length_cons, range_succ_map, List.map_cons, List.map_map, Function.comp_def]
        simp only [Nat.succ_eq_add_one, List.getD_cons_zero, List.getD_cons_succ]
        rw [ih]
  cases a with
  | mk l => simpa using hlist l
/-- At least one limb goes in each instance word (the `max 1` in `limbsPerInstance`). -/
private theorem limbsPerInstance_pos (enc : AccumulatorEncoding) : 0 < enc.limbsPerInstance := by
  show 0 < max 1 (254 / enc.numLimbBits)
  omega

/-- Limb `i` of a coordinate lives in word `i / limbsPerInstance`, and that word index
    is always below `coordinateWords` - the short last chunk is exactly what `divCeil` pays
    for. Note `divCeil` is the project's own definition (Exec/Arith.lean:53), not Mathlib
    `Nat.divCeil`, so the bound comes from `Nat.le_div_iff_mul_le`. -/
private theorem lt_coordinateWords (enc : AccumulatorEncoding) (i : Nat)
    (hi : i < enc.numLimbs) : i / enc.limbsPerInstance < enc.coordinateWords := by
  -- Unfold `divCeil`: the claim `i / L < (n + L - 1) / L` becomes `(i / L + 1) * L ≤ n + L - 1`
  -- (`Nat.le_div_iff_mul_le`). It follows from `(i / L) * L ≤ i` and `i + 1 ≤ n` by `omega`.
  have hpos : 0 < enc.limbsPerInstance := limbsPerInstance_pos enc
  show i / enc.limbsPerInstance < divCeil enc.numLimbs enc.limbsPerInstance
  unfold divCeil
  rw [Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le hpos, Nat.add_mul, Nat.one_mul]
  have h1 : (i / enc.limbsPerInstance) * enc.limbsPerInstance ≤ i :=
    Nat.div_mul_le_self i enc.limbsPerInstance
  have h2 : i + 1 ≤ enc.numLimbs := Nat.succ_le_of_lt hi
  have h3 : enc.numLimbs ≤ enc.numLimbs + enc.limbsPerInstance - 1 := by
    have : 1 ≤ enc.limbsPerInstance := hpos
    omega
  omega

/-- Folds over `List.range n` with step functions that agree below `n` give the same result. -/
private theorem foldl_range_congr {α : Type} (n : Nat) (f g : α → ℕ → α) (init : α)
    (h : ∀ i < n, ∀ a, f a i = g a i) :
    (List.range n).foldl f init = (List.range n).foldl g init := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_append,
          ih (fun i hi a => h i (Nat.lt_of_lt_of_le hi (Nat.le_succ k)) a)]
      show f (List.foldl g init (List.range k)) k = g (List.foldl g init (List.range k)) k
      exact h k (Nat.lt_succ_self k) _

/-- `List.all` over `List.range n` with predicates that agree below `n` gives the same result. -/
private theorem all_range_congr (n : Nat) (f g : Nat → Bool)
    (h : ∀ i < n, f i = g i) : (List.range n).all f = (List.range n).all g := by
  induction n with
  | zero => rfl
  | succ k ih =>
      rw [List.range_succ, List.all_append, List.all_append,
          ih (fun i hi => h i (Nat.lt_of_lt_of_le hi (Nat.le_succ k)))]
      rw [show ([k].all f) = f k from by rw [List.all_cons, List.all_nil, Bool.and_true],
          show ([k].all g) = g k from by rw [List.all_cons, List.all_nil, Bool.and_true],
          h k (Nat.lt_succ_self k)]

/-- **The readers are local.** Two arrays that agree on the `coordinateWords` words of a
    block decode the same coordinate, wherever in either array the block starts. -/
theorem decodeAccCoord_congr (enc : AccumulatorEncoding) (inst inst' : Array Word256)
    (src src' : Nat)
    (h : ∀ j < enc.coordinateWords, inst.getD (src + j) 0 = inst'.getD (src' + j) 0) :
    decodeAccCoord enc inst src = decodeAccCoord enc inst' src' := by
  -- The decoder reads the block only through the loader and the packing check. The loader reads
  -- limb `i` from word `i / limbsPerInstance`, which is below `coordinateWords`
  -- (`lt_coordinateWords`), so `foldl_range_congr` with `h` makes the two loads equal; the packing
  -- check reads words `j < coordinateWords`, so `all_range_congr` with `h` does the same.
  have hshift : loadAccCoordShifted enc inst src = loadAccCoordShifted enc inst' src' := by
    unfold loadAccCoordShifted
    dsimp only
    refine foldl_range_congr enc.numLimbs _ _ 0 (fun i hi acc => ?_)
    rw [h (i / enc.limbsPerInstance) (lt_coordinateWords enc i hi)]
  have hpack : checkAccCoordPacking enc inst src = checkAccCoordPacking enc inst' src' := by
    unfold checkAccCoordPacking
    dsimp only
    refine all_range_congr enc.coordinateWords _ _ (fun j hj => ?_)
    rw [h j hj]
  unfold decodeAccCoord
  dsimp only
  rw [hshift, hpack]

set_option maxRecDepth 100000 in
/-- The emitter always produces exactly `len` bytes, big-endian too. Same shape as the
    little-endian `Midfall.Assumptions.natToBytesLowFirst_size`
    (Spec/Assumptions/Codec.lean) it is derived from. -/
private theorem natToBytesBE_size (n len : Nat) : (natToBytesBE n len).size = len := by
  show ((natToBytesLowFirst n len).data.toList.reverse.toArray).size = len
  simp [List.length_reverse, Midfall.Assumptions.natToBytesLowFirst_size]

/-- Reading the whole buffer is the identity. -/
private theorem bytesTake_whole (b : Bytes) : bytesTake b 0 b.size = some b := by
  unfold bytesTake
  rw [ite_eq_left (by rw [Nat.zero_add])]
  rw [Nat.zero_add]
  have key : b.data.extract 0 (ByteArray.size b) = b.data :=
    @Array.extract_eq_self_of_le UInt8 (ByteArray.size b) b.data (Nat.le_refl _)
  rw [key]

/-- The two coordinates of the 16-48-16-48 frame read back through `coordOfEip`: emitter
    and reader agree byte for byte. This is what lets the codec law `eipShape` be fed to
    the loader. -/
theorem coordOfEip_frame (x y : Nat) (hx : x < 256 ^ 48) (hy : y < 256 ^ 48) :
    coordOfEip (natToBytesBE 0 16 ++ natToBytesBE x 48 ++ natToBytesBE 0 16 ++
        natToBytesBE y 48) 0 = x ∧
      coordOfEip (natToBytesBE 0 16 ++ natToBytesBE x 48 ++ natToBytesBE 0 16 ++
        natToBytesBE y 48) 1 = y := by
  -- Name the pieces `P` (16 zero bytes), `Q` (x on 48 bytes) and `S` (y on 48 bytes) and compute
  -- their sizes. The 48 bytes at 16 are `Q` (step left past `S` and the second `P`, then right past
  -- the first `P`) and the 48 bytes at 80 are `S` (step right past `P ++ Q ++ P`). `coordOfEip`
  -- reads each slice back by `bytesToNatBE_natToBytesBE`, and `hx`, `hy` remove the `mod`.
  set P := natToBytesBE 0 16 with hPdef
  set Q := natToBytesBE x 48 with hQdef
  set S := natToBytesBE y 48 with hSdef
  have hP : P.size = 16 := natToBytesBE_size 0 16
  have hQ : Q.size = 48 := natToBytesBE_size x 48
  have hS : S.size = 48 := natToBytesBE_size y 48
  have hPQ : (P ++ Q).size = 64 := by rw [ByteArray.size_append, hP, hQ]
  have hPQP : ((P ++ Q) ++ P).size = 80 := by rw [ByteArray.size_append, hPQ, hP]
  have ht0 : bytesTake (((P ++ Q) ++ P) ++ S) 16 48 = some Q := by
    rw [bytesTake_append_left ((P ++ Q) ++ P) S 16 48 (by rw [hPQP]; omega),
        bytesTake_append_left (P ++ Q) P 16 48 (by rw [hPQ]),
        ← hP]
    refine (bytesTake_append_right P Q 0 48 (by rw [hQ])).trans ?_
    rw [← hQ]
    exact bytesTake_whole Q
  have ht1 : bytesTake (((P ++ Q) ++ P) ++ S) 80 48 = some S := by
    rw [← hPQP]
    refine (bytesTake_append_right ((P ++ Q) ++ P) S 0 48 (by rw [hS])).trans ?_
    rw [← hS]
    exact bytesTake_whole S
  refine ⟨?_, ?_⟩
  · unfold coordOfEip
    rw [ht0]
    exact (bytesToNatBE_natToBytesBE x 48).trans (Nat.mod_eq_of_lt hx)
  · unfold coordOfEip
    rw [ht1]
    exact (bytesToNatBE_natToBytesBE y 48).trans (Nat.mod_eq_of_lt hy)

section Dp23Point

set_option exponentiation.threshold 512 in
/-- `decodeAccCoord_encode`, witness at the real generator coordinate: the reader inverts
    the writer on the only coordinate the contract actually carries. -/
theorem decodeAccCoord_encode_witness :
    decodeAccCoord (AccumulatorEncoding.new 0 7 56)
        (encodeAccCoordWords (AccumulatorEncoding.new 0 7 56) accGenX) 0
      = some (accGenX / 2 ^ 256, accGenX % 2 ^ 256) := by decide

set_option exponentiation.threshold 512 in
/-- `decodeAccCoord_encode`, witness at the sentinel: coordinate 0 comes back as (0, 0),
    which is the whole point of the minus-one shift and the arm a naive statement misses. -/
theorem decodeAccCoord_encode_sentinel_witness :
    decodeAccCoord (AccumulatorEncoding.new 0 7 56)
        (encodeAccCoordWords (AccumulatorEncoding.new 0 7 56) 0) 0 = some (0, 0) := by decide

set_option exponentiation.threshold 512 in
/-- `decodeAccCoord_encode`, falsification (shape): at 3 limbs the encoder truncates and
    the reader faithfully returns the truncation, so the round trip fails, which is why
    the theorem requires `limbShapeOk`. -/
theorem decodeAccCoord_encode_needs_shape :
    decodeAccCoord (AccumulatorEncoding.new 0 3 56)
        (encodeAccCoordWords (AccumulatorEncoding.new 0 3 56) accGenX) 0
      ≠ some (accGenX / 2 ^ 256, accGenX % 2 ^ 256) := by decide

set_option exponentiation.threshold 512 in
/-- `decodeAccCoord_encode`, falsification (in-field): at c = p the encoder wraps to the
    sentinel and the reader returns (0, 0), not the out-of-field coordinate, so the
    `c < accFpModulus` hypothesis is load-bearing. -/
theorem decodeAccCoord_encode_needs_infield :
    decodeAccCoord (AccumulatorEncoding.new 0 7 56)
        (encodeAccCoordWords (AccumulatorEncoding.new 0 7 56) accFpModulus) 0
      ≠ some (accFpModulus / 2 ^ 256, accFpModulus % 2 ^ 256) := by decide

end Dp23Point


end Midfall.Halo2
