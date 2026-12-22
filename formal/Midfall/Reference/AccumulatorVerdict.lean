import Midfall.Reference.Exec.Native
import Midfall.Reference.Exec.Accumulator
import Midfall.Reference.Exec.Kzg.GSMul

/-!
# Midfall.Reference.AccumulatorVerdict: the public inputs' accumulator passes Rust's check

## Purpose
The accumulator conjunct of the full verdict (docs/SPEC.md §2.3, `accumulatorOk`). A circuit
that carries a KZG accumulator writes it into its public inputs; the generated contract reads
it back and folds it into its final pairing. The Rust side never reads an accumulator out of
public inputs: it holds a structured accumulator, encodes it, and compares. So the verdict is
defined here by *reading* the public inputs the way the Rust encoder writes them, and then
applying Rust's `Accumulator::check`. The round-trip theorems tie the reading to the encoder.
Layer: Reference. Nothing here mentions Yul, memory or the contract's decoder. Imported by
`Midfall/Reference/Accepts.lean`, whose `Accepts` has `accumulatorOk` as its last conjunct.

## Main definitions
* `accCoord`: two words as one base-field coordinate, `(a + 2^224·b + 1) mod p`.
* `accPoint`: four words as a point of the abstract group G1, through the EIP-2537 codec.
* `accSideA`, `readAccA`: encoding A (point and scalar), with the optional fixed-base tail.
* `readAccB`: encoding B (point pair), no flag, no scalar, no tail.
* `selfVkFixedBases`: Rust's `fixed_bases("self_vk", vk)`, with `-G` the negated generator.
* `rustPairingCheck`: Rust's pairing equation on two evaluated points.
* `accumulatorOk`: `True` without an accumulator; otherwise the reading is defined and
  `KzgAcc.check` (the port of `accumulator.rs:139-149`) accepts it.
* `CollapsedShape`, `pointPairPublicInput`: the shape the A round trip needs, and the
  encoder of B (the Lean form of Moonlight's `wrap_acc_public_input`, which is not in this
  repository).

## Main statements
* `decodeAccCoord_eq_accCoord`: the port's contract-side coordinate reader is `accCoord`
  (this is the check of the port's `decodeAccCoord` against SPEC §2.3).
* `kzgAcc_check_iff`, `rustPairingCheck_iff_spec`: `KzgAcc.check` is `rustPairingCheck` of
  the evaluated sides, which is `e(L, [τ]₂) = e(R, [1]₂)` when `n_g2 = -[1]₂`.
* `readAccA_asPublicInput`: reading A inverts the Rust encoder on collapsed accumulators.
* `readAccB_pointPairPublicInput`, `pointPairPublicInput_isSome_iff`: the same for B.
* `readAccA_flag_one_congr`: under A, flag 1 makes the coordinate words irrelevant.
* `readAccB_ne_one`: under B, a defined reading has no identity side.
* `accumulatorOk_pointAndScalar_iff`, `accumulatorOk_pointPair_iff`: `accumulatorOk` as the
  explicit statement of the table in SPEC §2.3.
* `accumulatorOk_asPublicInput_iff`, `accumulatorOk_pointPairPublicInput_iff`: on the
  encoders' output, `accumulatorOk` is Rust's check of the accumulator that was encoded.
* `selfVkFixedBases_minusG`: the `-G` base is the negated generator.

## Proof strategy
The coordinate lemmas unfold the port's limb loader for the 7×56 shape into the two-word sum
`a + 2^224·b` (`loadAccCoordShifted_eq`) and reuse the port's facts on its range test; the
encoder direction is `accCoord_encode`. The round trips write the encoder's output as literal
blocks of six (A) or four (B) field elements after the prefix, so that every read is an
`Array.getD` at a literal index past the prefix. The unfolding theorems rewrite
`KzgAcc.check` into the pairing equation and `AccMsm.eval` into an ordered product of scalar
multiples (`msmSpecific_eq_prod`).

## Assumptions
None in the definitions; `accumulatorOk` is a definition, not a port, since Rust never decodes an
accumulator (docs/port-audit.md, review table "AccumulatorVerdict.lean"). The theorems that speak of
the point codec take `Midfall.Assumptions.G1CodecLaws` (decoding re-encodes to the same bytes,
encoding then decoding gives the point back, a non-identity point has the 16-48-16-48 frame with
in-field coordinates not both zero, the identity is 128 zero bytes). The round trips also take
`2^224 ≤ p < 2^256` for the scalar modulus `p`, which holds for BLS12-381: a coordinate word is
below `2^224` and survives the cast into `Fr p`, and a scalar survives the port's 256-bit word.

## References
docs/SPEC.md §2.3; docs/PLAN.md §3, decision 14; docs/accumulator-study.md §2-§4, §7 and
"Proposed statement" (which also records the Moonlight sources of encoding B, a separate
repository); docs/port-audit.md, review table "AccumulatorVerdict.lean" and "Known items" (the
`-G` base). Rust: `circuits/src/verifier/accumulator.rs:139-149, 253-261`,
`msm.rs:149-161, 211-220`, `mod.rs:113-133`, `circuits/src/field/foreign/field_chip.rs:130-139`,
`circuits/src/ecc/foreign/ecc_chip.rs:226-239`, `proofs/src/poly/kzg/msm.rs:284-308`,
`proofs/solidity-verifier/src/api.rs:82-239`.
-/

set_option autoImplicit false

namespace Midfall.Reference

open Midfall Midfall.Halo2

/-! ## 1. Coordinates -/

/-- **A base-field coordinate from two public-input words** (SPEC §2.3, "Coordinate").

    The words `a`, `b` denote `(a + 2^224·b + 1) mod p` (`p` the BLS12-381 base modulus) when
    `a < 2^224`, `b < 2^168` and `a + 2^224·b ≤ p - 1`; they denote nothing otherwise.

    This inverts the Rust encoder `AssignedField::as_public_input`
    (`circuits/src/field/foreign/field_chip.rs:130-139`): it writes `v = (c - 1) mod p` as
    seven radix-`2^56` limbs (`NB_LIMBS = 7`, `LOG2_BASE = 56`,
    `circuits/src/field/foreign/params.rs:233-236`), packed four per word
    (`F::CAPACITY / 56 = 4`), so word 0 holds limbs 0-3 (below `2^224`) and word 1 limbs 4-6
    (below `2^168`), and `v = a + 2^224·b`. The `+ 1` undoes the shift, and `v = p - 1` gives the
    coordinate 0. The bounds make the reading exactly the encoder's image: each `c < p` has one
    pair of words (`accCoord_encode`). The limb parameters are fixed here, not read from the
    configuration, because they are the circuit's and the generator rejects any other
    (`api.rs:166-176`). -/
def accCoord (a b : ℕ) : Option ℕ :=
  if a < 2 ^ 224 ∧ b < 2 ^ 168 ∧ a + 2 ^ 224 * b ≤ accFpModulus - 1 then
    some ((a + 2 ^ 224 * b + 1) % accFpModulus)
  else none

/-- The 128-byte EIP-2537 form of the affine pair `(x, y)`: 16 zero bytes, `x` in 48 bytes
    big-endian, 16 zero bytes, `y` in 48 bytes. The form `G1Codec.toEip` writes and
    `G1Codec.ofEip?` reads (`Common/Codec.lean`; rust
    `proofs/src/transcript/implementors.rs:284-299`). -/
def eipBytes (x y : ℕ) : Bytes :=
  natToBytesBE 0 16 ++ natToBytesBE x 48 ++ natToBytesBE 0 16 ++ natToBytesBE y 48

/-- **A G1 point from four public-input words** (SPEC §2.3, "Point").

    Defined when both coordinates are defined (`accCoord`), the pair is not `(0, 0)`, and the
    EIP-2537 bytes of the pair decode through the codec to an element of the abstract group,
    which is how "it is a point of G1" is said without a concrete curve (`G1Codec.ofEip?`).

    `(0, 0)` is excluded because it is EIP-2537's encoding of the identity, and the Rust
    encoder never writes it for a non-identity point (the identity is flagged under A and
    absent under B). -/
def accPoint {G₁ : Type} (codec : G1Codec G₁) (a0 a1 a2 a3 : ℕ) : Option G₁ :=
  match accCoord a0 a1, accCoord a2 a3 with
  | some x, some y => if x = 0 ∧ y = 0 then none else codec.ofEip? (eipBytes x y)
  | _, _ => none

/-! ## 2. Reading the public inputs

The public inputs are field elements, as on the Rust side (`Reference.verify` takes
`inst : Array (Fr p)`), and the reading takes them as such: a word is the canonical
representative `x.val` of a field element. So the condition "every word is below `r`" that
the contract checks (`TranscriptProofParser.yul:56-68`) is carried by the type and never
stated; a carried scalar is the field element itself. -/

section Reading

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- The word at index `i`: the canonical representative of the `i`-th public input, `0` past
    the end. -/
def accWord (inst : Array (Fr p)) (i : ℕ) : ℕ := (inst.getD i 0).val

/-- **One side of encoding A** at word index `q` (study §2.2, §2.4): four coordinate words, a
    flag, a scalar. The result is the side's point and its carried scalar.

    * flag 1: the identity, whatever the four coordinate words hold (SPEC §2.3, first choice:
      the circuit leaves them unconstrained, `circuits/src/ecc/foreign/ecc_chip.rs:167-169`);
    * flag 0: the point `accPoint` of the four words, when it is defined;
    * any other flag: undefined.

    The scalar is the word at `q + 5`, as a field element. -/
def accSideA {G₁ : Type} [Group G₁] (codec : G1Codec G₁) (inst : Array (Fr p)) (q : ℕ) :
    Option (G₁ × Fr p) :=
  let flag := inst.getD (q + 4) 0
  let s := inst.getD (q + 5) 0
  if flag = 1 then some (1, s)
  else if flag = 0 then
    (accPoint codec (accWord inst q) (accWord inst (q + 1)) (accWord inst (q + 2))
      (accWord inst (q + 3))).map fun P => (P, s)
  else none

/-- **The whole accumulator under encoding A** (`AccumulatorEncoding::new`), at offset `o`.

    Twelve words from `o`: the left side (`accSideA` at `o`), the right side (at `o + 6`). Then
    the tail: `T = inst.size - (o + 12)` scalars, and `T` must be 0 or the number of fixed-base
    names (`api.rs:198-239`: `T = num_instances - (o + 12)`, and `T = 0` or
    `1 + #fixed + #perm`). The `j`-th tail scalar belongs to the `j`-th name of `names`, which
    for the verdict is `selfVkFixedBaseNames vk`, in the order `fixed_base_scalars.values()`
    emits them (`msm.rs:211-220`).

    The result has the collapsed shape: one base and one scalar per side, no fixed-base
    scalars on the left, the tail on the right. Undefined when `o + 12` words do not fit, when
    `T` is another number, or when a side is undefined. -/
def readAccA {G₁ G₂ Gₜ : Type} [Group G₁] (codec : G1Codec G₁) (names : Array String) (o : ℕ)
    (inst : Array (Fr p)) : Option (KzgAcc (Fr p) G₁ G₂ Gₜ) :=
  if o + 12 ≤ inst.size ∧
      (inst.size - (o + 12) = 0 ∨ inst.size - (o + 12) = names.size) then
    match accSideA codec inst o, accSideA codec inst (o + 6) with
    | some (PL, sL), some (PR, sR) =>
        let tail := (List.range (inst.size - (o + 12))).map fun j => inst.getD (o + 12 + j) 0
        some { lhs := { bases := #[PL], scalars := #[sL], fixedBaseScalars := #[] }
               rhs := { bases := #[PR], scalars := #[sR],
                        fixedBaseScalars := (names.toList.zip tail).toArray } }
    | _, _ => none
  else none

/-- The accumulator with left point `L`, right point `R` and both carried scalars 1: what a
    point pair denotes (study §3.3). -/
def pointPairAcc {G₁ G₂ Gₜ : Type} (L R : G₁) : KzgAcc (Fr p) G₁ G₂ Gₜ :=
  { lhs := { bases := #[L], scalars := #[1], fixedBaseScalars := #[] }
    rhs := { bases := #[R], scalars := #[1], fixedBaseScalars := #[] } }

/-- **The whole accumulator under encoding B** (`AccumulatorEncoding::point_pair`), at
    offset `o`: exactly eight words, the left point at `o`, the right point at `o + 4`, both by
    `accPoint`; no flag, no scalar, no tail (`api.rs:137-145`, `:201-211`).

    Undefined unless `inst.size = o + 8` and both points are defined. Neither point can then be
    the identity (`readAccB_ne_one`): `accPoint` rejects `(0, 0)`, the only EIP-2537 name of the
    identity (SPEC §2.3, second choice). -/
def readAccB {G₁ G₂ Gₜ : Type} (codec : G1Codec G₁) (o : ℕ) (inst : Array (Fr p)) :
    Option (KzgAcc (Fr p) G₁ G₂ Gₜ) :=
  if o + 8 = inst.size then
    match accPoint codec (accWord inst o) (accWord inst (o + 1)) (accWord inst (o + 2))
        (accWord inst (o + 3)),
      accPoint codec (accWord inst (o + 4)) (accWord inst (o + 5)) (accWord inst (o + 6))
        (accWord inst (o + 7)) with
    | some L, some R => some (pointPairAcc L R)
    | _, _ => none
  else none

end Reading

/-! ## 3. The fixed bases and the check -/

section Check

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **Rust's `fixed_bases("self_vk", vk)`** (`circuits/src/verifier/mod.rs:113-133`): `-G`
    under the name `"-G"`, the key's `i`-th fixed commitment under `"self_vk_fixed_com_i"`,
    its `i`-th permutation commitment under `"self_vk_perm_com_i"`.

    The `BTreeMap` is the name-ascending array built by the port's `accMapInsert`. `-G` is
    `P.g₁⁻¹`, the inverse of the distinguished generator (Rust: `-S::C::generator()`,
    `mod.rs:119`), which is also what the port's KZG verifier uses for the same name
    (`Exec/Kzg/MultiOpen.lean`, `phaseC`). Writing `(1 : G₁)⁻¹` here instead, the identity in
    multiplicative notation, would make a tail scalar on `-G` contribute nothing (audit,
    "Known items", the `-G` fixed base). The name
    `"self_vk"` is the one the IVC verifier and the generator use
    (`aggregation/src/ivc/verifier.rs:70,127`;
    `proofs/solidity-verifier/src/lowering/artifacts.rs:165,172`). -/
def selfVkFixedBases (vk : VerifyingKey (Fr p) G₁) : Array (String × G₁) :=
  let m0 : Array (String × G₁) := accMapInsert #[] "-G" P.g₁⁻¹
  let m1 := (List.range vk.fixedCommitments.size).foldl
    (fun m i => accMapInsert m (fixedCommitmentName "self_vk" i) (vk.fixedCommitments.getD i 1)) m0
  (List.range vk.permutation.commitments.size).foldl
    (fun m i => accMapInsert m (permCommitmentName "self_vk" i)
      (vk.permutation.commitments.getD i 1)) m1

/-- The names of `selfVkFixedBases vk`, in its (ascending) order: the order of the tail
    scalars under encoding A. -/
def selfVkFixedBaseNames (vk : VerifyingKey (Fr p) G₁) : Array String :=
  (selfVkFixedBases (P := P) vk).map Prod.fst

/-- **Rust's pairing equation** on two evaluated points `L`, `R`
    (`proofs/src/poly/kzg/msm.rs:284-300`, reached from `accumulator.rs:139-149`):
    `e(L, s_g2) · e(R, n_g2) = 1`, written in the additive form of `Gₜ` that the port's
    `AdmissiblePairing.e` uses. With `n_g2 = -[1]₂` (`params.rs:300,314`) this is
    `e(L, [τ]₂) = e(R, [1]₂)`, the form of SPEC §2.3 (`rustPairingCheck_iff_spec`). -/
def rustPairingCheck (params : ParamsVerifierKZG G₁ G₂) (L R : G₁) : Prop :=
  Additive.toMul (P.e (Additive.ofMul L) (Additive.ofMul params.sG2Prepared) +
    P.e (Additive.ofMul R) (Additive.ofMul params.nG2Prepared)) = (1 : Gₜ)

/-- **What the Rust encoder of encoding A writes faithfully** (study §2.3, conditions
    (i)-(iv)): one base and one scalar per side, no fixed-base scalars on the left, and on the
    right either no fixed-base scalar or one for each name of `names` in that order.

    `AssignedAccumulator::as_public_input` (`accumulator.rs:253-261`) writes all bases, then
    all scalars, then the fixed-base scalars (`msm.rs:211-220`); only under this shape is that
    the point, scalar, point, scalar, tail layout that `readAccA` reads. Nothing in the Rust
    checks the shape; the producers collapse first (`aggregation/src/ivc/prover.rs:112-113`). -/
structure CollapsedShape {F : Type} (names : Array String) (a : KzgAcc F G₁ G₂ Gₜ) : Prop where
  /-- (i) one left base -/
  lhsBases : a.lhs.bases.size = 1
  /-- (i) one left scalar -/
  lhsScalars : a.lhs.scalars.size = 1
  /-- (ii) no left fixed-base scalar -/
  lhsFixed : a.lhs.fixedBaseScalars = #[]
  /-- (iii) one right base -/
  rhsBases : a.rhs.bases.size = 1
  /-- (iii) one right scalar -/
  rhsScalars : a.rhs.scalars.size = 1
  /-- (iv) the right fixed-base keys are none, or exactly `names` in order -/
  rhsKeys : a.rhs.fixedBaseScalars.map Prod.fst = #[] ∨
    a.rhs.fixedBaseScalars.map Prod.fst = names

/-- The four coordinate words of a point as the Rust encoder writes them: `x` then `y`, each by
    `AssignedField::as_public_input` (`field_chip.rs:130-139`), the coordinates read from the
    codec's EIP-2537 form as in the port's `AccMsm.asPublicInputPoint`. The port's
    `asPublicInputPoint` is this followed by the identity-flag word (`accPointCoordWords_flag`). -/
def accPointCoordWords (enc : AccumulatorEncoding) (codec : G1Codec G₁) (Q : G₁) :
    Array Word256 :=
  encodeAccCoordWords enc (coordOfEip (codec.toEip Q) 0) ++
    encodeAccCoordWords enc (coordOfEip (codec.toEip Q) 1)

/-- **The Rust encoder of encoding B**: Moonlight's `wrap_acc_public_input` (Moonlight is a
    separate repository, not in this tree; docs/accumulator-study.md §3.2 gives its source).
    `None` if either point is the identity; otherwise the coordinate words of `L` then of `R`,
    with no flag and no scalar (Moonlight's `coordinates_public_input`). The port has no such
    encoder: its `asPublicInputPoint` always appends the flag word (study §7.2). The same
    layout is written in-circuit by Moonlight's `expose_wrap_state_and_next_acc`, which
    asserts both points are not the identity. -/
def pointPairPublicInput (enc : AccumulatorEncoding) (codec : G1Codec G₁) (L R : G₁) :
    Option (Array Word256) :=
  if decideBool (P.decEqG₁ L 1) || decideBool (P.decEqG₁ R 1) then none
  else some (accPointCoordWords enc codec L ++ accPointCoordWords enc codec R)

end Check

/-! ## 4. The verdict -/

section Verdict

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **Reading the accumulator** under the configured encoding: `readAccA` with the names of
    `fixed_bases("self_vk", vk)` for `AccumulatorEncoding::new`, `readAccB` for
    `AccumulatorEncoding::point_pair`. Only `offset` and `kind` of the configuration are
    read; the limb fields are fixed by the circuit (see `accCoord`). -/
def readAcc (codec : G1Codec G₁) (vk : VerifyingKey (Fr p) G₁) (enc : AccumulatorEncoding)
    (inst : Array (Fr p)) : Option (KzgAcc (Fr p) G₁ G₂ Gₜ) :=
  match enc.kind with
  | .pointAndScalar => readAccA codec (selfVkFixedBaseNames (P := P) vk) enc.offset inst
  | .pointPair => readAccB codec enc.offset inst

/-- **The accumulator carried in the public inputs passes the Rust check** (SPEC §2.3,
    `accumulatorOk`).

    `True` when no accumulator is configured. Otherwise the public inputs `inst`, read under
    the configured encoding (`readAcc`), denote an accumulator, and Rust's
    `Accumulator::check` accepts it with the fixed bases `fixed_bases("self_vk", vk)`:
    `KzgAcc.check` is the port of `accumulator.rs:139-149`, which evaluates both sides and
    checks `e(L, s_g2) · e(R, n_g2) = 1` (`kzgAcc_check_iff`). `KzgAcc.check` returns
    `Except Fault Bool` (it panics where Rust's `Msm::eval` does, audit F11), so the conjunct
    asks for `.ok true`; on an accumulator `readAcc` produced it never panics
    (`accumulatorOk_pointAndScalar_iff`, `accumulatorOk_pointPair_iff`).

    The check is separate from the check of the proof: SPEC §2.3, third choice ("two separate
    checks"), as in the midfall tests and Moonlight's `verify_wrap_proof` (study §5), and not
    `verify_final`'s single batched check.

    `accumulatorOk_pointAndScalar_iff` and `accumulatorOk_pointPair_iff` state it as the table
    of SPEC §2.3. -/
def accumulatorOk (E : VerifierEnv p G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (acc : Option AccumulatorEncoding) (inst : Array (Fr p)) :
    Prop :=
  match acc with
  | none => True
  | some enc => ∃ a : KzgAcc (Fr p) G₁ G₂ Gₜ,
      readAcc E.g1 vk enc inst = some a ∧
        KzgAcc.check a params (selfVkFixedBases (P := P) vk) = .ok true

end Verdict

/-! ## 4. The coordinate reader of the port, checked -/

section CoordLemmas

/-- **The limb shape the configuration check admits.** When `limbShapeOk` holds (7 limbs of
    56 bits, the only shape `api.rs:validate_for_num_instances` accepts for BLS12-381), four
    limbs go in a word and a coordinate takes two words. Used by every lemma below that unfolds
    a port function parameterised by the limb fields. -/
theorem limbShape_facts (enc : AccumulatorEncoding) (hshape : enc.limbShapeOk = true) :
    enc.numLimbs = 7 ∧ enc.numLimbBits = 56 ∧ enc.limbsPerInstance = 4 ∧
      enc.coordinateWords = 2 := by
  simp only [AccumulatorEncoding.limbShapeOk, accLimbs, accLimbBits, Bool.and_eq_true,
    beq_iff_eq] at hshape
  have hlpw : enc.limbsPerInstance = 4 := by
    show max 1 (254 / enc.numLimbBits) = 4
    rw [hshape.2]; rfl
  refine ⟨hshape.1, hshape.2, hlpw, ?_⟩
  show divCeil enc.numLimbs enc.limbsPerInstance = 2
  rw [hshape.1, hlpw]; rfl

/-- **The port's packing check, for 7×56: the two words of a coordinate are below
    `2^224` and `2^168`.** These are the widths of four and three 56-bit limbs. Used by
    `decodeAccCoord_eq_accCoord`. -/
theorem checkAccCoordPacking_eq (enc : AccumulatorEncoding) (hshape : enc.limbShapeOk = true)
    (inst : Array Word256) (src : ℕ) :
    checkAccCoordPacking enc inst src =
      decide ((inst.getD src 0).toNat < 2 ^ 224 ∧ (inst.getD (src + 1) 0).toNat < 2 ^ 168) := by
  obtain ⟨hnl, hbits, hlpw, hcw⟩ := limbShape_facts enc hshape
  unfold checkAccCoordPacking
  rw [hcw, hnl, hlpw, hbits, show List.range 2 = [0, 1] from rfl]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Nat.add_zero]
  rw [show min 4 (7 - 0 * 4) * 56 = 224 from rfl, show min 4 (7 - 1 * 4) * 56 = 168 from rfl,
    ite_eq_left (show (224 : ℕ) < 256 by decide), ite_eq_left (show (168 : ℕ) < 256 by decide),
    Bool.decide_and]

/-- The fold over `List.range 7` that the port's limb loader runs, written as a sum of
    seven terms. -/
private theorem foldl_range7 (f : ℕ → ℕ) :
    (List.range 7).foldl (fun acc i => acc + f i) 0 = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  simp [List.range_succ, Nat.add_assoc]

/-- **The port's limb loader, for 7×56, adds the two words as `a + 2^224·b`.**

    * Statement: when the words at `src` and `src + 1` are below `2^224` and `2^168`, the
      port's `loadAccCoordShifted` (which splits the words into seven 56-bit limbs and sums
      `limb_i·2^(56 i)`) returns `a + 2^224·b`.
    * Hypotheses `h0`, `h1`: the bounds the packing check enforces. Without them limbs would
      overflow their 56 bits and the sum would differ from `a + 2^224·b`.
    * Used by: `decodeAccCoord_eq_accCoord`. -/
theorem loadAccCoordShifted_eq (enc : AccumulatorEncoding) (hshape : enc.limbShapeOk = true)
    (inst : Array Word256) (src : ℕ)
    (h0 : (inst.getD src 0).toNat < 2 ^ 224) (h1 : (inst.getD (src + 1) 0).toNat < 2 ^ 168) :
    loadAccCoordShifted enc inst src =
      (inst.getD src 0).toNat + 2 ^ 224 * (inst.getD (src + 1) 0).toNat := by
  obtain ⟨hnl, hbits, hlpw, -⟩ := limbShape_facts enc hshape
  unfold loadAccCoordShifted
  rw [hnl, hbits, hlpw, foldl_range7]
  simp only [Nat.reduceDiv, Nat.reduceMod, Nat.add_zero, Nat.mul_zero, Nat.pow_zero,
    Nat.div_one, Nat.mul_one]
  generalize (inst.getD src 0).toNat = w0 at *
  generalize (inst.getD (src + 1) 0).toNat = w1 at *
  omega

/-- The port's range test of a shifted coordinate `v` (on its high and low 256-bit halves)
    fails when `v ≥ p`. Used by `decodeAccCoord_eq_accCoord` for the rejecting branch. -/
theorem decodeAccCoord_range_false_of_ge (v : ℕ) (hv : accFpModulus ≤ v) :
    ((v / 2 ^ 256 < accFpHi ||
          ((v / 2 ^ 256 == accFpHi) && ! (v % 2 ^ 256 > accFpMinusOneLo))) &&
      v / 2 ^ 256 < 2 ^ 128) = false := by
  -- Write `v = hi * 2^256 + lo` and `p = H * 2^256 + Lo + 1` (`plimb_split`) and generalise the
  -- numerals away so `omega` sees plain variables. `hi < H` would make `v < p`, so the first
  -- disjunct is false (`h1`); if `hi = H`, then `v ≥ p` forces `lo > Lo`, so the second is false
  -- too.
  have hsum : v / 2 ^ 256 * 2 ^ 256 + v % 2 ^ 256 = v := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have hlo : v % 2 ^ 256 < 2 ^ 256 := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hp := plimb_split
  generalize v / 2 ^ 256 = hi at *
  generalize v % 2 ^ 256 = lo at *
  generalize accFpHi = H at *
  generalize accFpMinusOneLo = Lo at *
  generalize accFpModulus = M at *
  have h1 : ¬ hi < H := by
    intro h
    have : hi * 2 ^ 256 + 2 ^ 256 ≤ H * 2 ^ 256 := by
      have := Nat.mul_le_mul_right (2 ^ 256) (Nat.succ_le_of_lt h)
      rw [Nat.succ_mul] at this; exact this
    omega
  have e1 : decide (hi < H) = false := decide_eq_false h1
  have e2 : ((hi == H) && !decide (lo > Lo)) = false := by
    by_cases h : hi = H
    · subst h
      have : lo > Lo := by omega
      simp [this]
    · simp [h]
  rw [e1, e2]; rfl

/-- **The port's contract-side coordinate reader is the SPEC's coordinate.**

    * Statement: for the 7×56 shape, the port's `decodeAccCoord` (a port of the contract's
      `load_acc_coord`) returns, on the two words at `src`, exactly `accCoord a b` split into
      its high and low 256-bit halves, and `none` exactly when `accCoord a b` is `none`.
    * Hypothesis `hshape`: the port is parameterised by the limb fields; the statement is for
      the only shape the generator accepts.
    * Does not say: anything about the Yul code itself; the port's `decodeAccCoord` is the
      object checked here, against SPEC §2.3 "Coordinate".
    * Used by: the report on the port. It is the check that `decodeAccCoord` (bounds, limb
      parameters 7 and 56, the `+1` shift and its wrap at `p - 1`) is the definition of
      SPEC §2.3. -/
theorem decodeAccCoord_eq_accCoord (enc : AccumulatorEncoding) (hshape : enc.limbShapeOk = true)
    (inst : Array Word256) (src : ℕ) :
    decodeAccCoord enc inst src =
      (accCoord (inst.getD src 0).toNat (inst.getD (src + 1) 0).toNat).map
        fun c => (c / 2 ^ 256, c % 2 ^ 256) := by
  -- Strategy: rewrite the packing check and the limb loader to the two-word form; on the
  -- accepting branch, the port's range test passes below `p` and its `p - 1` test fires exactly
  -- at `a + 2^224·b = p - 1`, where `(·+1) mod p` wraps to 0; on the rejecting branches both
  -- sides are `none`.
  unfold decodeAccCoord
  dsimp only
  rw [checkAccCoordPacking_eq enc hshape]
  unfold accCoord
  by_cases hb : (inst.getD src 0).toNat < 2 ^ 224 ∧ (inst.getD (src + 1) 0).toNat < 2 ^ 168
  · rw [decide_eq_true hb, loadAccCoordShifted_eq enc hshape inst src hb.1 hb.2]
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    generalize (inst.getD src 0).toNat = w0 at *
    generalize (inst.getD (src + 1) 0).toNat = w1 at *
    have hpos : 0 < accFpModulus := by decide
    by_cases hv : w0 + 2 ^ 224 * w1 ≤ accFpModulus - 1
    · rw [decodeAccCoord_accepts_of_lt _ (by omega)]
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      have hc : w0 < 2 ^ 224 ∧ w1 < 2 ^ 168 ∧ w0 + 2 ^ 224 * w1 ≤ accFpModulus - 1 :=
        ⟨hb.1, hb.2, hv⟩
      rw [ite_eq_left hc, Option.map_some]
      by_cases he : w0 + 2 ^ 224 * w1 = accFpModulus - 1
      · rw [he, isBlsPMinusOne_at_pred, ite_eq_left rfl, Nat.sub_add_cancel hpos, Nat.mod_self]
        rfl
      · have hlt : w0 + 2 ^ 224 * w1 < accFpModulus - 1 := by omega
        have hm : (w0 + 2 ^ 224 * w1 + 1) % accFpModulus = w0 + 2 ^ 224 * w1 + 1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [ite_eq_right (isBlsPMinusOne_ne_of_lt_pred _ hlt), hm]
    · rw [decodeAccCoord_range_false_of_ge _ (by omega)]
      simp only [Bool.not_false, ite_true]
      have hc : ¬ (w0 < 2 ^ 224 ∧ w1 < 2 ^ 168 ∧ w0 + 2 ^ 224 * w1 ≤ accFpModulus - 1) :=
        fun h => hv h.2.2
      rw [ite_eq_right hc, Option.map_none]
  · rw [decide_eq_false hb]
    simp only [Bool.not_false, ite_true]
    have hc : ¬ ((inst.getD src 0).toNat < 2 ^ 224 ∧ (inst.getD (src + 1) 0).toNat < 2 ^ 168 ∧
        (inst.getD src 0).toNat + 2 ^ 224 * (inst.getD (src + 1) 0).toNat ≤ accFpModulus - 1) :=
      fun h => hb ⟨h.1, h.2.1⟩
    rw [ite_eq_right hc, Option.map_none]

/-- A coordinate that `accCoord` reads is a base-field element: it is below `p`. -/
theorem accCoord_lt {a b c : ℕ} (h : accCoord a b = some c) : c < accFpModulus := by
  unfold accCoord at h
  split at h
  · cases h; exact Nat.mod_lt _ (by decide)
  · cases h

/-- **`accCoord` inverts the port's coordinate encoder.**

    * Statement: for `c < p` and the 7×56 shape, the two words `encodeAccCoordWords enc c`
      (the port of `AssignedField::as_public_input`, `field_chip.rs:130-139`) are below
      `2^224` and `2^168`, and `accCoord` reads them back as `c`.
    * Hypothesis `hc`: only a base-field element is encoded; `c ≥ p` is not a coordinate.
    * Used by: `accPoint_accPointCoordWords`. -/
theorem accCoord_encode (enc : AccumulatorEncoding) (hshape : enc.limbShapeOk = true)
    (c : ℕ) (hc : c < accFpModulus) :
    ((encodeAccCoordWords enc c).getD 0 0).toNat < 2 ^ 224 ∧
      ((encodeAccCoordWords enc c).getD 1 0).toNat < 2 ^ 168 ∧
      accCoord ((encodeAccCoordWords enc c).getD 0 0).toNat
        ((encodeAccCoordWords enc c).getD 1 0).toNat = some c := by
  -- The bounds come from the encoder's packing check (`encodeAccCoordWords_packingOk`, read through
  -- `checkAccCoordPacking_eq`). The value comes from `decodeAccCoord_encode`, rewritten into
  -- `accCoord` by `decodeAccCoord_eq_accCoord`: it gives the `(hi, lo)` split of what `accCoord`
  -- returns, and two equal splits give equal numbers (`Nat.div_add_mod`).
  have hpack := encodeAccCoordWords_packingOk enc hshape c hc
  rw [checkAccCoordPacking_eq enc hshape, decide_eq_true_eq, Nat.zero_add] at hpack
  refine ⟨hpack.1, hpack.2, ?_⟩
  have hdec := decodeAccCoord_encode enc hshape c hc
  rw [decodeAccCoord_eq_accCoord enc hshape, Nat.zero_add] at hdec
  cases hcd : accCoord ((encodeAccCoordWords enc c).getD 0 0).toNat
      ((encodeAccCoordWords enc c).getD 1 0).toNat with
  | none => rw [hcd] at hdec; cases hdec
  | some c' =>
      rw [hcd, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hdec
      have h1 := Nat.div_add_mod c' (2 ^ 256)
      have h2 := Nat.div_add_mod c (2 ^ 256)
      rw [hdec.1, hdec.2] at h1
      rw [← h1, h2]

end CoordLemmas

/-! ## 5. Words, sides and the round trip of A -/

section Words
variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **A 256-bit word as a scalar field element, by reduction modulo `p`.** This is how Rust
    turns the encoder's `BigUint` words into the field elements that make up the public
    inputs (`bigint_to_fe`, `circuits/src/utils/util.rs:91`). On the words the encoders write
    (coordinate words below `2^224`, flag words, canonical scalars) it loses nothing when
    `2^224 ≤ p < 2^256` (`wordFr_val`, `wordFr_frWord`). -/
def wordFr (w : Word256) : Fr p := (w.toNat : Fr p)

/-- A word below `p` keeps its value through `wordFr`. -/
theorem wordFr_val {w : Word256} (h : w.toNat < p) : (wordFr (p := p) w).val = w.toNat := by
  unfold wordFr; rw [ZMod.val_natCast, Nat.mod_eq_of_lt h]

/-- A scalar written as a word by the port's `frWord` and read back by `wordFr` is unchanged,
    when `p < 2^256` so that the word holds the scalar. -/
theorem wordFr_frWord (hp' : p < 2 ^ 256) (s : Fr p) : wordFr (frWord s) = s :=
  natCast_frWord_toNat hp' s

/-- The word 1 is the scalar 1. -/
theorem wordFr_one : wordFr (p := p) (BitVec.ofNat 256 1) = 1 := by
  simp [wordFr]

/-- The word 0 is the scalar 0. -/
theorem wordFr_zero : wordFr (p := p) (BitVec.ofNat 256 0) = 0 := by
  simp [wordFr]

/-- An array of size one is the singleton of its first element. -/
private theorem array_eq_one {α : Type} (a : Array α) (d : α) (h : a.size = 1) : a = #[a.getD 0 d] := by
  obtain ⟨l⟩ := a
  match l, h with
  | [x], _ => rfl

/-- An array of size two is the pair of its first two elements. -/
private theorem array_eq_two {α : Type} (a : Array α) (d : α) (h : a.size = 2) :
    a = #[a.getD 0 d, a.getD 1 d] := by
  obtain ⟨l⟩ := a
  match l, h with
  | [x, y], _ => rfl

/-- Four elements followed by two more, written as one literal array of six. -/
private theorem block_eq {α : Type} (X : Array α) (d : α) (hX : X.size = 4) (f s : α) :
    X ++ #[f] ++ #[s] = #[X.getD 0 d, X.getD 1 d, X.getD 2 d, X.getD 3 d, f, s] := by
  obtain ⟨l⟩ := X
  match l, hX with
  | [a, b, c, e], _ => rfl

/-- **A side of A depends only on its six words.** Two arrays that agree on the six words
    starting at `q` and `q'` give the same side. Used by the round trip (to drop the prefix and
    the following words) and by `readAccA_flag_one_congr`. -/
theorem accSideA_congr {G₁ : Type} [Group G₁] (codec : G1Codec G₁) (inst inst' : Array (Fr p))
    (q q' : ℕ) (h : ∀ i, i < 6 → inst.getD (q + i) 0 = inst'.getD (q' + i) 0) :
    accSideA codec inst q = accSideA codec inst' q' := by
  have h0 := h 0 (by decide)
  simp only [Nat.add_zero] at h0
  simp only [accSideA, accWord, h0, h 1 (by decide), h 2 (by decide), h 3 (by decide),
    h 4 (by decide), h 5 (by decide)]

/-- The side of A read from a literal block of six words, written out. -/
theorem accSideA_block {G₁ : Type} [Group G₁] (codec : G1Codec G₁) (b0 b1 b2 b3 f s : Fr p) :
    accSideA codec #[b0, b1, b2, b3, f, s] 0 =
      if f = 1 then some (1, s)
      else if f = 0 then (accPoint codec b0.val b1.val b2.val b3.val).map fun P => (P, s)
      else none := rfl

end Words

section PointWords
variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

omit [Group G₁] in
/-- The coordinate words of a point are four words for the 7×56 shape. -/
theorem accPointCoordWords_size (enc : AccumulatorEncoding) (hshape : enc.limbShapeOk = true)
    (codec : G1Codec G₁) (Q : G₁) : (accPointCoordWords enc codec Q).size = 4 := by
  obtain ⟨-, -, -, hcw⟩ := limbShape_facts enc hshape
  unfold accPointCoordWords
  rw [Array.size_append, encodeAccCoordWords_size, encodeAccCoordWords_size, hcw]

/-- The port's `AccMsm.asPublicInputPoint` is the four coordinate words followed by the
    identity flag word (`ecc_chip.rs:226-239`). -/
theorem asPublicInputPoint_eq (enc : AccumulatorEncoding) (codec : G1Codec G₁) (Q : G₁) :
    AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec Q =
      accPointCoordWords enc codec Q ++
        #[BitVec.ofNat 256 (if decideBool (P.decEqG₁ Q 1) then 1 else 0)] := rfl

omit [Module (ZMod p) (Additive G₁)] in
/-- **`accPoint` inverts the encoder on a non-identity point.**

    * Statement: the four coordinate words of `Q ≠ 1`, read as field elements, are four
      elements whose values `accPoint` reads back as `Q`.
    * Hypotheses: `hc` gives the EIP-2537 shape of `toEip Q` (in-field coordinates, not both
      zero) and decoding that re-encoding gives `Q`; `hp` makes every coordinate word (below
      `2^224`) survive the cast into `Fr p`; `hQ`: the identity has no coordinates.
    * Used by: `accSideA_asPublicInputPoint`, `readAccB_pointPairPublicInput`. -/
theorem accPoint_accPointCoordWords (enc : AccumulatorEncoding)
    (hshape : enc.limbShapeOk = true) (codec : G1Codec G₁)
    (hc : Midfall.Assumptions.G1CodecLaws codec) (hp : 2 ^ 224 ≤ p) (Q : G₁) (hQ : Q ≠ 1) :
    ∃ b0 b1 b2 b3 : Fr p, (accPointCoordWords enc codec Q).map wordFr = #[b0, b1, b2, b3] ∧
      accPoint codec b0.val b1.val b2.val b3.val = some Q := by
  -- `eipShape` gives the coordinates `x`, `y` of `Q`, and `coordOfEip_frame` reads them back from
  -- `toEip Q`. Each coordinate's two words come from `accCoord_encode` (with their bounds), so the
  -- four field elements are those words cast into `Fr p`; `hp` keeps the casts exact
  -- (`wordFr_val`), `accCoord` reads `x` and `y` back, `hne` skips the `(0, 0)` arm, and
  -- `ofEip_toEip` gives `Q`.
  obtain ⟨-, -, -, hcw⟩ := limbShape_facts enc hshape
  obtain ⟨x, y, hx, hy, hne, heip⟩ := hc.eipShape Q hQ
  have hframe := coordOfEip_frame x y (Nat.lt_trans hx accFpModulus_lt_256_48)
    (Nat.lt_trans hy accFpModulus_lt_256_48)
  have hdec : codec.ofEip? (eipBytes x y) = some Q := by
    rw [show eipBytes x y = codec.toEip Q from heip.symm]
    exact hc.ofEip_toEip Q
  unfold accPointCoordWords
  rw [heip, hframe.1, hframe.2]
  obtain ⟨hx0, hx1, hxc⟩ := accCoord_encode enc hshape x hx
  obtain ⟨hy0, hy1, hyc⟩ := accCoord_encode enc hshape y hy
  have hEx := array_eq_two (encodeAccCoordWords enc x) 0
    (by rw [encodeAccCoordWords_size, hcw])
  have hEy := array_eq_two (encodeAccCoordWords enc y) 0
    (by rw [encodeAccCoordWords_size, hcw])
  refine ⟨wordFr ((encodeAccCoordWords enc x).getD 0 0), wordFr ((encodeAccCoordWords enc x).getD 1 0),
    wordFr ((encodeAccCoordWords enc y).getD 0 0), wordFr ((encodeAccCoordWords enc y).getD 1 0),
    ?_, ?_⟩
  · rw [hEx, hEy]; simp
  · have h224 : (2 : ℕ) ^ 168 ≤ 2 ^ 224 := Nat.pow_le_pow_right (by decide) (by decide)
    rw [wordFr_val (by omega), wordFr_val (by omega), wordFr_val (by omega),
      wordFr_val (by omega)]
    unfold accPoint
    rw [hxc, hyc]
    dsimp only
    rw [ite_eq_right hne, hdec]

/-- **A side of A inverts the encoder of one point and one scalar.** The five words of
    `asPublicInputPoint Q` followed by `s` read back as `(Q, s)`, for the identity (flag 1) as
    well as for any other point (flag 0). Hypotheses as in `accPoint_accPointCoordWords`. -/
theorem accSideA_asPublicInputPoint (enc : AccumulatorEncoding)
    (hshape : enc.limbShapeOk = true) (codec : G1Codec G₁)
    (hc : Midfall.Assumptions.G1CodecLaws codec) (hp : 2 ^ 224 ≤ p) (Q : G₁) (s : Fr p) :
    accSideA codec ((AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec Q).map wordFr ++
      #[s]) 0 = some (Q, s) := by
  -- Split on `Q = 1`. The identity is encoded with flag 1, which `accSideA_block` maps to the
  -- identity whatever the coordinate words. Any other point is encoded with flag 0;
  -- `accPoint_accPointCoordWords` gives its four words and reads them back as `Q`, and the scalar
  -- word follows.
  rw [asPublicInputPoint_eq, Array.map_append, Array.map_singleton]
  have hsz : ((accPointCoordWords enc codec Q).map (wordFr (p := p))).size = 4 := by
    rw [Array.size_map, accPointCoordWords_size enc hshape]
  by_cases hQ : Q = 1
  · subst hQ
    have hdb : decideBool (P.decEqG₁ (1 : G₁) 1) = true := by
      cases hd : P.decEqG₁ (1 : G₁) 1 with
      | isTrue _ => rfl
      | isFalse hf => exact absurd rfl hf
    rw [hdb, ite_eq_left rfl, wordFr_one, block_eq _ 0 hsz, accSideA_block, ite_eq_left rfl]
  · have hdb : decideBool (P.decEqG₁ Q 1) = false := by
      cases hd : P.decEqG₁ Q 1 with
      | isTrue hq => exact absurd hq hQ
      | isFalse _ => rfl
    obtain ⟨b0, b1, b2, b3, hb, hpt⟩ := accPoint_accPointCoordWords enc hshape codec hc hp Q hQ
    rw [hdb, ite_eq_right Bool.false_ne_true, wordFr_zero, hb]
    rw [show (#[b0, b1, b2, b3] ++ #[(0 : Fr p)] ++ #[s] : Array (Fr p)) =
      #[b0, b1, b2, b3, 0, s] from rfl, accSideA_block, ite_eq_right zero_ne_one, ite_eq_left rfl, hpt,
      Option.map_some]

omit [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)] [Module (ZMod p) (Additive Gₜ)] P in
/-- A collapsed accumulator is a literal record: one base and one scalar a side, no
    fixed-base scalars on the left, and a fixed-base list on the right whose names are none
    or all. -/
theorem CollapsedShape.exists_eq {names : Array String} {a : KzgAcc (Fr p) G₁ G₂ Gₜ}
    (h : CollapsedShape names a) :
    ∃ (L R : G₁) (sL sR : Fr p) (fixed : Array (String × Fr p)),
      a = { lhs := { bases := #[L], scalars := #[sL], fixedBaseScalars := #[] }
            rhs := { bases := #[R], scalars := #[sR], fixedBaseScalars := fixed } } ∧
      (fixed.map Prod.fst = #[] ∨ fixed.map Prod.fst = names) := by
  obtain ⟨⟨lb, ls, lf⟩, ⟨rb, rs, rf⟩⟩ := a
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  dsimp only at h1 h2 h3 h4 h5 h6
  refine ⟨lb.getD 0 1, rb.getD 0 1, ls.getD 0 0, rs.getD 0 0, rf, ?_, h6⟩
  rw [← array_eq_one lb 1 h1, ← array_eq_one ls 0 h2, ← array_eq_one rb 1 h4,
    ← array_eq_one rs 0 h5, h3]

/-- **Round trip of A: reading the encoder's output gives back the accumulator.**

    * Statement: for an accumulator `a` of the collapsed shape (`CollapsedShape names a`),
      the public inputs `pre ++ asPublicInput a` (the port of
      `Accumulator::as_public_input`, `accumulator.rs:253-261`, `msm.rs:211-220`, as field
      elements through `wordFr`) are read by `readAccA` at offset `pre.size` as `a` itself,
      whatever the prefix `pre`.
    * Hypotheses: `hshape`, the 7×56 shape; `hc`, the codec laws (`accPoint_accPointCoordWords`);
      `hp`, `hp'`, `2^224 ≤ p < 2^256`, so that coordinate words and scalars survive as field
      elements; `ha`, the collapsed shape. Without `ha` the claim is false: the encoder writes
      all the bases, then all the scalars, so an accumulator with two bases on a side is not
      read back (and SPEC's reading has a single base per side). The fixed-base names are those
      of the encoder's map, which `ha` ties to `names` (all or none).
    * Does not say: that the names of the fixed-base map are `selfVkFixedBaseNames vk` (Rust's
      `collapse` and `accumulate` keep the map keyed by `fixed_bases("self_vk", vk)`; that is
      part of `ha`, not proved here); or that the tail is in `BTreeMap` order (the map is
      built by `accMapInsert`, which inserts in sorted position).
    * Used by: `accumulatorOk_asPublicInput_iff`. -/
theorem readAccA_asPublicInput (enc : AccumulatorEncoding) (hshape : enc.limbShapeOk = true)
    (codec : G1Codec G₁) (hc : Midfall.Assumptions.G1CodecLaws codec)
    (hp : 2 ^ 224 ≤ p) (hp' : p < 2 ^ 256)
    (names : Array String) (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (ha : CollapsedShape names a)
    (pre : Array (Fr p)) :
    readAccA codec names pre.size (pre ++ (KzgAcc.asPublicInput enc codec a).map wordFr) =
      some a := by
  -- Strategy: write `a` as a literal record and the encoder's output as two six-word
  -- blocks and the tail (`encodeAccInstances_collapsed`); each side reads back by
  -- `accSideA_asPublicInputPoint` after `accSideA_congr` drops the prefix, and the tail is the
  -- encoded fixed-base scalars, which `wordFr_frWord` returns unchanged.
  -- (1) `a` as a literal record, and the encoder's output as two blocks and the tail
  obtain ⟨L, R, sL, sR, fixed, rfl, hkeys⟩ := ha.exists_eq
  rw [show KzgAcc.asPublicInput enc codec _ = encodeAccInstances enc codec _ from rfl,
    encodeAccInstances_collapsed]
  -- (2) each point block is five words, and the words map back to field elements
  have hpw : ∀ Q : G₁, (AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec Q).size = 5 := by
    intro Q
    rw [asPublicInputPoint_eq, Array.size_append, accPointCoordWords_size enc hshape]; rfl
  have hM : (AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec L ++ #[frWord sL] ++
      (AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec R ++ #[frWord sR] ++
        fixed.map fun x => frWord x.2)).map (wordFr (p := p)) =
      ((AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec L).map wordFr ++ #[sL]) ++
        (((AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec R).map wordFr ++ #[sR]) ++
          fixed.map Prod.snd) := by
    simp only [Array.map_append, Array.map_map, Array.map_singleton, wordFr_frWord hp']
    congr 3
    funext x
    exact wordFr_frWord hp' x.2
  rw [hM]
  -- (3) each block reads back as its side (`accSideA_asPublicInputPoint`), and the block sizes
  have hLside := accSideA_asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc hshape codec hc hp L sL
  have hRside := accSideA_asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc hshape codec hc hp R sR
  have hBLs : ((AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec L).map
      (wordFr (p := p)) ++ #[sL]).size = 6 := by
    rw [Array.size_append, Array.size_map, hpw]; rfl
  have hBRs : ((AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec R).map
      (wordFr (p := p)) ++ #[sR]).size = 6 := by
    rw [Array.size_append, Array.size_map, hpw]; rfl
  -- (4) name the blocks, the tail and the whole instance, and compute the sizes
  generalize (AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec L).map
      (wordFr (p := p)) ++ #[sL] = BL at hLside hBLs ⊢
  generalize (AccMsm.asPublicInputPoint (G₂ := G₂) (Gₜ := Gₜ) enc codec R).map
      (wordFr (p := p)) ++ #[sR] = BR at hRside hBRs ⊢
  generalize hTL : fixed.map Prod.snd = TL
  have hTLs : TL.size = fixed.size := by rw [← hTL, Array.size_map]
  generalize hinst : pre ++ (BL ++ (BR ++ TL)) = inst
  have hsz : inst.size = pre.size + 12 + fixed.size := by
    rw [← hinst, Array.size_append, Array.size_append, Array.size_append, hBLs, hBRs, hTLs]; omega
  have hT : inst.size - (pre.size + 12) = fixed.size := by omega
  have hnames : fixed.size = 0 ∨ fixed.size = names.size := by
    rcases hkeys with h | h
    · left; have := congrArg Array.size h; simpa using this
    · right; have := congrArg Array.size h; simpa using this
  -- (5) the words of the instance, block by block, and the two sides and the tail read back
  have hget : ∀ i, i < 12 + fixed.size →
      inst.getD (pre.size + i) 0 = (BL ++ (BR ++ TL)).getD i 0 := by
    intro i hi
    rw [← hinst]
    exact getD_append_right pre _ i 0 (by
      rw [Array.size_append, Array.size_append, hBLs, hBRs, hTLs]; omega)
  have hL : accSideA codec inst pre.size = some (L, sL) := by
    rw [accSideA_congr codec inst BL pre.size 0 (fun i hi => by
      rw [hget i (by omega), Nat.zero_add]
      exact getD_append_left BL _ i 0 (by omega))]
    exact hLside
  have hR : accSideA codec inst (pre.size + 6) = some (R, sR) := by
    rw [accSideA_congr codec inst BR (pre.size + 6) 0 (fun i hi => by
      rw [Nat.add_assoc, hget (6 + i) (by omega), Nat.zero_add, ← hBLs,
        getD_append_right BL _ i 0 (by rw [Array.size_append]; omega)]
      exact getD_append_left BR _ i 0 (by omega))]
    exact hRside
  have htail : (List.range (inst.size - (pre.size + 12))).map
      (fun j => inst.getD (pre.size + 12 + j) 0) = TL.toList := by
    rw [hT, ← hTLs, ← toList_eq_range_getD TL 0]
    apply List.map_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [Nat.add_assoc, hget (12 + j) (by omega),
      show 12 + j = BL.size + (BR.size + j) by omega,
      getD_append_right BL _ _ 0 (by rw [Array.size_append]; omega),
      getD_append_right BR _ _ 0 (by omega)]
  -- (6) unfold `readAccA`: the size test passes, the sides and the tail are read, and the names zip
  unfold readAccA
  rw [ite_eq_left ⟨by omega, by rw [hT]; exact hnames⟩, hL, hR]
  dsimp only
  rw [htail]
  have hzip : (names.toList.zip TL.toList).toArray = fixed := by
    rcases hkeys with h | h
    · have h0 : fixed = #[] := by
        have := congrArg Array.size h; simp at this; exact this
      rw [← hTL, h0]; simp
    · rw [← h, ← hTL]
      simp [List.zip_map']
  rw [hzip]

/-- The port's `decideBool` of an equality is `true` exactly when the equality holds. -/
theorem decideBool_iff {α : Type} {a b : α} (d : Decidable (a = b)) :
    decideBool d = true ↔ a = b := by
  cases d <;> simp [decideBool, *]

/-- **The port's MSM is the ordered product of scalar multiples.** `msmSpecific` skips zero
    scalars; since `0·b = 1` this changes nothing. Used by `accMsm_eval_single`. -/
theorem msmSpecific_eq_prod (cs : Array (Fr p)) (bs : Array G₁) :
    msmSpecific cs bs = ((cs.toList.zip bs.toList).map fun sb => gsmul sb.1 sb.2).prod := by
  -- Generalise the zipped list and the accumulator (start from `1 * prod`), then induction on the
  -- list. A zero scalar is skipped by `msmSpecific` and contributes `0 • b = 1` to the product
  -- (`gsmul_zero`); a non-zero one is multiplied in; `simp` with the induction hypothesis and
  -- associativity closes both.
  unfold msmSpecific
  generalize cs.toList.zip bs.toList = l
  rw [← one_mul (List.prod _)]
  generalize (1 : G₁) = acc
  induction l generalizing acc with
  | nil => simp
  | cons hd tl ih =>
      obtain ⟨s, b⟩ := hd
      by_cases h0 : s = 0
      · simp [h0, gsmul_zero, ih]
      · simp [h0, ih, mul_assoc]

/-- **A side with one base, one scalar and a fixed-base list evaluates to `s·Q` times the
    product of the fixed-base terms**, each fixed base looked up by name as Rust's
    `Msm::eval` does (`msm.rs:149-161`). Used by the unfolding theorems. -/
theorem accMsm_eval_single (Q : G₁) (s : Fr p) (fixed : Array (String × Fr p))
    (fb : Array (String × G₁)) :
    AccMsm.eval { bases := #[Q], scalars := #[s], fixedBaseScalars := fixed } fb =
      gsmul s Q * (fixed.toList.map fun nt => gsmul nt.2 (AccMsm.lookupFixedBase fb nt.1)).prod := by
  unfold AccMsm.eval
  rw [msmSpecific_eq_prod]
  simp [List.zip_map', Function.comp_def]

/-- A KZG MSM built from one point evaluates to that point. -/
theorem msmkzg_eval_fromBase (Q : G₁) : MSMKZG.eval (MSMKZG.fromBase (p := p) Q) = Q := by
  unfold MSMKZG.eval MSMKZG.fromBase
  rw [ite_eq_left rfl]
  rfl

/-- The port's `DualMSM.check` of two one-point MSMs is the pairing equation on the two
    points. -/
private theorem dualMSM_fromBase_check_iff (params : ParamsVerifierKZG G₁ G₂) (L R : G₁) :
    DualMSM.check (DualMSM.new (Gₜ := Gₜ) (MSMKZG.fromBase L) (MSMKZG.fromBase R)) params = true
      ↔ rustPairingCheck params L R := by
  unfold DualMSM.check rustPairingCheck
  simp only [DualMSM.new]
  rw [msmkzg_eval_fromBase, msmkzg_eval_fromBase]
  exact decideBool_iff _

/-- **`KzgAcc.check` is the pairing equation on the evaluated sides.**

    * Statement: the port of `Accumulator::check` (`accumulator.rs:139-149`, which builds a
      `DualMSM` from the two evaluated sides and runs `DualMSM::check`, `kzg/msm.rs:284-300`)
      returns `.ok true` exactly when neither side's evaluation panics (`evalChecked` returns
      the value `eval`) and `rustPairingCheck params L R` holds, `L`, `R` the sides evaluated
      with the fixed bases `fb`.
    * Changed with audit F11: `KzgAcc.check` used to be a `Bool` that evaluated without the
      panics of `Msm::eval`; the statement was `= true ↔ rustPairingCheck …`.
    * Used by: the unfolding theorems and both encoder corollaries. -/
theorem kzgAcc_check_iff (a : KzgAcc (Fr p) G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (fb : Array (String × G₁)) :
    KzgAcc.check a params fb = .ok true ↔
      a.lhs.evalChecked fb = .ok (a.lhs.eval fb) ∧ a.rhs.evalChecked fb = .ok (a.rhs.eval fb) ∧
        rustPairingCheck params (a.lhs.eval fb) (a.rhs.eval fb) := by
  -- Strategy: case on the two evaluations; when both succeed they return `eval`
  -- (`evalChecked_eq_ok`), and the remaining `Bool` is `dualMSM_fromBase_check_iff`.
  unfold KzgAcc.check
  constructor
  · intro h
    cases hl : a.lhs.evalChecked fb with
    | error e => rw [hl] at h; cases h
    | ok L =>
        cases hr : a.rhs.evalChecked fb with
        | error e => rw [hl, hr] at h; cases h
        | ok R =>
            rw [hl, hr] at h
            have hL := AccMsm.evalChecked_eq_ok hl
            have hR := AccMsm.evalChecked_eq_ok hr
            subst hL hR
            refine ⟨rfl, rfl, (dualMSM_fromBase_check_iff params _ _).mp ?_⟩
            simpa [bind, Except.bind, pure, Except.pure] using h
  · rintro ⟨hl, hr, hc⟩
    rw [hl, hr]
    simpa [bind, Except.bind, pure, Except.pure] using (dualMSM_fromBase_check_iff params _ _).mpr hc

/-- A name of `fb`'s key list is found by the lookup `evalChecked` makes. -/
theorem findIdx_isSome_of_mem {G : Type} (fb : Array (String × G)) (n : String)
    (h : n ∈ (fb.map Prod.fst).toList) : (fb.findIdx? (fun b => b.1 == n)).isSome = true := by
  rw [Array.toList_map, List.mem_map] at h
  obtain ⟨b, hb, rfl⟩ := h
  rw [Array.findIdx?_isSome, Array.any_eq_true]
  rw [Array.mem_toList_iff, Array.mem_iff_getElem] at hb
  obtain ⟨i, hi, hbi⟩ := hb
  exact ⟨i, hi, by simp [hbi]⟩

/-- **Rust's pairing equation is SPEC's `e(L, [τ]₂) = e(R, [1]₂)`.**

    * Statement: when `n_g2` is the inverse of `g2`, `e(L, s_g2) · e(R, n_g2) = 1` holds exactly
      when `e(L, s_g2) = e(R, g2)`.
    * Hypothesis `hn`: Rust's verifier parameters store `-g2` as `n_g2`
      (`ParamsVerifierKZG.ofParams` and `read` set `nG2Prepared := g2⁻¹`). `g2` is the
      parameters' `[1]₂`; that it is the canonical generator is a property of the parameters
      file, not of this lemma.
    * Used by: the reading of the verdict in SPEC §2.3 ("`e(L, [τ]₂) = e(R, [1]₂)`"). -/
theorem rustPairingCheck_iff_spec (params : ParamsVerifierKZG G₁ G₂) (g2 : G₂)
    (hn : params.nG2Prepared = g2⁻¹) (L R : G₁) :
    rustPairingCheck params L R ↔
      P.e (Additive.ofMul L) (Additive.ofMul params.sG2Prepared) =
        P.e (Additive.ofMul R) (Additive.ofMul g2) := by
  -- Strategy: `e(R, -g2) + e(R, g2) = e(R, 0) = 0` by bilinearity, so `A + B = 0` and
  -- `A = C` are the same equation in the additive target.
  unfold rustPairingCheck
  rw [hn, toMul_eq_one]
  have hsum : P.e (Additive.ofMul R) (Additive.ofMul g2⁻¹) +
      P.e (Additive.ofMul R) (Additive.ofMul g2) = 0 := by
    rw [← map_add, ← ofMul_mul, inv_mul_cancel, ofMul_one, map_zero]
  generalize P.e (Additive.ofMul L) (Additive.ofMul params.sG2Prepared) = A at *
  generalize P.e (Additive.ofMul R) (Additive.ofMul g2⁻¹) = B at *
  generalize P.e (Additive.ofMul R) (Additive.ofMul g2) = C at *
  constructor
  · intro h
    calc A = A + (B + C) := by rw [hsum, add_zero]
      _ = (A + B) + C := (add_assoc _ _ _).symm
      _ = C := by rw [h, zero_add]
  · intro h
    rw [h, add_comm, hsum]

omit [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₂)] [Module (ZMod p) (Additive Gₜ)] P in
/-- A point-pair accumulator evaluates to its two points, whatever the fixed bases. -/
theorem pointPairAcc_eval (L R : G₁) (fb : Array (String × G₁)) :
    (pointPairAcc (G₂ := G₂) (Gₜ := Gₜ) (p := p) L R).lhs.eval fb = L ∧
      (pointPairAcc (G₂ := G₂) (Gₜ := Gₜ) (p := p) L R).rhs.eval fb = R := by
  refine ⟨?_, ?_⟩ <;>
  · show AccMsm.eval { bases := #[_], scalars := #[1], fixedBaseScalars := #[] } fb = _
    rw [accMsm_eval_single]; simp [gsmul_one]

omit [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₂)] [Module (ZMod p) (Additive Gₜ)] P in
/-- The evaluation of a point-pair accumulator never panics (audit F11): neither side has a
    fixed-base name, and each has one base and one scalar. -/
theorem pointPairAcc_evalChecked (L R : G₁) (fb : Array (String × G₁)) :
    (pointPairAcc (G₂ := G₂) (Gₜ := Gₜ) (p := p) L R).lhs.evalChecked fb =
        .ok ((pointPairAcc (G₂ := G₂) (Gₜ := Gₜ) (p := p) L R).lhs.eval fb) ∧
      (pointPairAcc (G₂ := G₂) (Gₜ := Gₜ) (p := p) L R).rhs.evalChecked fb =
        .ok ((pointPairAcc (G₂ := G₂) (Gₜ := Gₜ) (p := p) L R).rhs.eval fb) :=
  ⟨AccMsm.evalChecked_of (by simp [pointPairAcc]) rfl,
    AccMsm.evalChecked_of (by simp [pointPairAcc]) rfl⟩

/-- The port's `decideBool` of a false equality is `false`. -/
private theorem decideBool_false {α : Type} {a b : α} (d : Decidable (a = b)) (h : a ≠ b) :
    decideBool d = false := by
  cases d with
  | isTrue h' => exact absurd h' h
  | isFalse _ => rfl

/-- **Encoder B is defined exactly on pairs without identity** (Moonlight's
    `wrap_acc_public_input` returns `None` when a side is the identity; study §3.2). -/
theorem pointPairPublicInput_isSome_iff (enc : AccumulatorEncoding) (codec : G1Codec G₁)
    (L R : G₁) :
    (pointPairPublicInput (P := P) enc codec L R).isSome ↔ L ≠ 1 ∧ R ≠ 1 := by
  unfold pointPairPublicInput
  by_cases hL : L = 1
  · have : decideBool (P.decEqG₁ L 1) = true := (decideBool_iff _).mpr hL
    simp [this, hL]
  · by_cases hR : R = 1
    · have : decideBool (P.decEqG₁ R 1) = true := (decideBool_iff _).mpr hR
      simp [this, hR]
    · simp [decideBool_false (P.decEqG₁ L 1) hL, decideBool_false (P.decEqG₁ R 1) hR, hL, hR]

/-- **Round trip of B: reading the encoder's output gives back the point pair.**

    * Statement: when encoder B (`pointPairPublicInput`, the eight coordinate words of `L`
      then of `R`) is defined on `L`, `R` with output `ws`, the public inputs
      `pre ++ ws` (as field elements) are read by `readAccB` at offset `pre.size` as
      `pointPairAcc L R`, whatever the prefix `pre`.
    * Hypotheses: `hshape`, `hc`, `hp` as in `accPoint_accPointCoordWords`; `hws`, the
      encoder is defined, which rules out the identity.
    * Does not say: that the circuit's public inputs end after the eight words. `readAccB`
      requires them to (`api.rs`: a point pair has no tail), and the statement puts nothing
      after `ws`.
    * Used by: `accumulatorOk_pointPairPublicInput_iff`. -/
theorem readAccB_pointPairPublicInput (enc : AccumulatorEncoding)
    (hshape : enc.limbShapeOk = true) (codec : G1Codec G₁)
    (hc : Midfall.Assumptions.G1CodecLaws codec) (hp : 2 ^ 224 ≤ p) (L R : G₁)
    (ws : Array Word256) (hws : pointPairPublicInput (P := P) enc codec L R = some ws)
    (pre : Array (Fr p)) :
    readAccB (G₂ := G₂) (Gₜ := Gₜ) codec pre.size (pre ++ ws.map wordFr) =
      some (pointPairAcc L R) := by
  -- Strategy: the encoder is defined, so neither point is the identity and the output is the
  -- two point encodings; each reads back by `accPoint_accPointCoordWords`, at literal indices
  -- past the prefix.
  have hne := (pointPairPublicInput_isSome_iff (P := P) enc codec L R).mp (by rw [hws]; rfl)
  have hws' : ws = accPointCoordWords enc codec L ++ accPointCoordWords enc codec R := by
    unfold pointPairPublicInput at hws
    rw [decideBool_false (P.decEqG₁ L 1) hne.1, decideBool_false (P.decEqG₁ R 1) hne.2] at hws
    simp at hws; exact hws.symm
  obtain ⟨a0, a1, a2, a3, ha, hLpt⟩ := accPoint_accPointCoordWords enc hshape codec hc hp L hne.1
  obtain ⟨b0, b1, b2, b3, hb, hRpt⟩ := accPoint_accPointCoordWords enc hshape codec hc hp R hne.2
  rw [hws', Array.map_append, ha, hb, show (#[a0, a1, a2, a3] ++ #[b0, b1, b2, b3] : Array (Fr p))
    = #[a0, a1, a2, a3, b0, b1, b2, b3] from rfl]
  have hw : ∀ i, i < 8 → accWord (pre ++ #[a0, a1, a2, a3, b0, b1, b2, b3]) (pre.size + i) =
      (#[a0, a1, a2, a3, b0, b1, b2, b3].getD i 0).val := by
    intro i hi
    unfold accWord
    rw [getD_append_right pre _ i 0 (by simpa using hi)]
  have e0 : accWord (pre ++ #[a0, a1, a2, a3, b0, b1, b2, b3]) pre.size = a0.val := hw 0 (by decide)
  have e1 : accWord (pre ++ #[a0, a1, a2, a3, b0, b1, b2, b3]) (pre.size + 1) = a1.val :=
    hw 1 (by decide)
  have e2 : accWord (pre ++ #[a0, a1, a2, a3, b0, b1, b2, b3]) (pre.size + 2) = a2.val :=
    hw 2 (by decide)
  have e3 : accWord (pre ++ #[a0, a1, a2, a3, b0, b1, b2, b3]) (pre.size + 3) = a3.val :=
    hw 3 (by decide)
  have e4 : accWord (pre ++ #[a0, a1, a2, a3, b0, b1, b2, b3]) (pre.size + 4) = b0.val :=
    hw 4 (by decide)
  have e5 : accWord (pre ++ #[a0, a1, a2, a3, b0, b1, b2, b3]) (pre.size + 5) = b1.val :=
    hw 5 (by decide)
  have e6 : accWord (pre ++ #[a0, a1, a2, a3, b0, b1, b2, b3]) (pre.size + 6) = b2.val :=
    hw 6 (by decide)
  have e7 : accWord (pre ++ #[a0, a1, a2, a3, b0, b1, b2, b3]) (pre.size + 7) = b3.val :=
    hw 7 (by decide)
  unfold readAccB
  rw [ite_eq_left (by simp), e0, e1, e2, e3, e4, e5, e6, e7, hLpt, hRpt]

/-- The 128 zero bytes of the identity's encoding are the EIP-2537 frame of `(0, 0)`. -/
private theorem zeros128_eq : natToBytesBE 0 128 = eipBytes 0 0 := by
  unfold eipBytes
  rw [show (128 : ℕ) = 48 + 80 from rfl, natToBytesBE_zero_prefix 0 48 80 (by positivity),
    show (80 : ℕ) = 16 + 64 from rfl, natToBytesBE_zero_prefix 0 16 64 (by positivity),
    show (64 : ℕ) = 48 + 16 from rfl, natToBytesBE_zero_prefix 0 48 16 (by positivity)]

omit [Module (ZMod p) (Additive G₁)] in
/-- **A point read by `accPoint` is never the identity.**

    * Statement: if four words read as `Q`, then `Q ≠ 1`.
    * Hypothesis `hc`: decoding re-encodes to the input bytes and the identity encodes to 128
      zero bytes. A decoding of the frame of `(x, y) ≠ (0, 0)` to the identity would
      re-encode to zeros, whose frame is `(0, 0)`.
    * Used by: `readAccB_ne_one`. -/
theorem accPoint_ne_one (codec : G1Codec G₁) (hc : Midfall.Assumptions.G1CodecLaws codec)
    {a0 a1 a2 a3 : ℕ} {Q : G₁} (h : accPoint codec a0 a1 a2 a3 = some Q) : Q ≠ 1 := by
  -- Strategy: if the point were the identity, decoding would re-encode to the identity's
  -- 128 zero bytes; the EIP frame of those is `(0, 0)`, which `accPoint` excluded.
  unfold accPoint at h
  cases hx : accCoord a0 a1 with
  | none => rw [hx] at h; cases h
  | some x =>
    cases hy : accCoord a2 a3 with
    | none => rw [hx, hy] at h; cases h
    | some y =>
      rw [hx, hy] at h
      dsimp only at h
      split at h
      · cases h
      · rename_i hne
        intro hQ
        subst hQ
        have hb := hc.eipRoundtrip _ _ h
        rw [hc.toEip_one, zeros128_eq] at hb
        have f1 := coordOfEip_frame x y
          (Nat.lt_trans (accCoord_lt hx) accFpModulus_lt_256_48)
          (Nat.lt_trans (accCoord_lt hy) accFpModulus_lt_256_48)
        have f0 := coordOfEip_frame 0 0 (by positivity) (by positivity)
        unfold eipBytes at hb
        rw [← hb] at f1
        exact hne ⟨f1.1.symm.trans f0.1, f1.2.symm.trans f0.2⟩

omit [Group G₂] [Group Gₜ] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₂)] [Module (ZMod p) (Additive Gₜ)] P in
/-- **Under B there is no identity.** A reading by `readAccB` has two sides that evaluate to
    points other than the identity, whatever the fixed bases. B has no flag word, and SPEC §2.3
    excludes `(0, 0)`, the only frame that could stand for the identity. Hypothesis `hc` as in
    `accPoint_ne_one`. -/
theorem readAccB_ne_one (codec : G1Codec G₁) (hc : Midfall.Assumptions.G1CodecLaws codec)
    (o : ℕ) (inst : Array (Fr p)) (a : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (h : readAccB codec o inst = some a) (fb : Array (String × G₁)) :
    a.lhs.eval fb ≠ 1 ∧ a.rhs.eval fb ≠ 1 := by
  -- Unfold `readAccB` and follow its two `match`es: the failing branches contradict `h`. When both
  -- points `L`, `R` are read, the accumulator is `pointPairAcc L R`, whose sides evaluate to `L`
  -- and `R` (`pointPairAcc_eval`), and `accPoint_ne_one` says neither is the identity.
  unfold readAccB at h
  split at h
  · split at h
    · rename_i L R hL hR
      cases h
      rw [(pointPairAcc_eval L R fb).1, (pointPairAcc_eval L R fb).2]
      exact ⟨accPoint_ne_one codec hc hL, accPoint_ne_one codec hc hR⟩
    · cases h
  · cases h

end PointWords

/-! ## 6. Sides as propositions, flag 1, and the reading of A unfolded -/

section Sides
variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type} [Group G₁]

/-- **The side of A at `q` denotes the point `Q`** (SPEC §2.3, "Side"): either the flag word
    is 1 and `Q` is the identity, whatever the four coordinate words, or the flag word is 0
    and the four words read as `Q`. Any other flag denotes nothing. The scalar of the side is
    the word after the flag; it is not part of this proposition. -/
def AccSideIs (codec : G1Codec G₁) (inst : Array (Fr p)) (q : ℕ) (Q : G₁) : Prop :=
  (inst.getD (q + 4) 0 = 1 ∧ Q = 1) ∨
    (inst.getD (q + 4) 0 = 0 ∧
      accPoint codec (accWord inst q) (accWord inst (q + 1)) (accWord inst (q + 2))
        (accWord inst (q + 3)) = some Q)

/-- `accSideA` reads `(Q, s)` exactly when the side denotes `Q` and `s` is the word after
    the flag. -/
theorem accSideA_eq_some_iff (codec : G1Codec G₁) (inst : Array (Fr p)) (q : ℕ) (Q : G₁)
    (s : Fr p) :
    accSideA codec inst q = some (Q, s) ↔ AccSideIs codec inst q Q ∧ s = inst.getD (q + 5) 0 := by
  -- Strategy: generalise the flag, scalar and point reading, then split on the flag.
  unfold accSideA AccSideIs
  dsimp only
  generalize inst.getD (q + 4) 0 = f
  generalize inst.getD (q + 5) 0 = s5
  generalize accPoint codec (accWord inst q) (accWord inst (q + 1)) (accWord inst (q + 2))
    (accWord inst (q + 3)) = pt
  by_cases h1 : f = 1
  · subst h1
    simp only [ite_true, Option.some.injEq, Prod.mk.injEq, true_and, one_ne_zero, false_and,
      or_false]
    constructor
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  · by_cases h0 : f = 0
    · subst h0
      cases pt with
      | none => simp
      | some Q' =>
          simp only [h1, ite_false, ite_true, Option.map_some, Option.some.injEq,
            Prod.mk.injEq, false_and, true_and, false_or]
          constructor
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    · simp [h1, h0]

/-- A side denotes at most one point. -/
theorem accSideIs_unique {codec : G1Codec G₁} {inst : Array (Fr p)} {q : ℕ} {Q Q' : G₁}
    (h : AccSideIs codec inst q Q) (h' : AccSideIs codec inst q Q') : Q = Q' := by
  have e := (accSideA_eq_some_iff codec inst q Q (inst.getD (q + 5) 0)).mpr ⟨h, rfl⟩
  have e' := (accSideA_eq_some_iff codec inst q Q' (inst.getD (q + 5) 0)).mpr ⟨h', rfl⟩
  rw [e] at e'
  cases e'
  rfl

/-- With flag 1, a side reads as the identity and the word after the flag. -/
theorem accSideA_flag_one (codec : G1Codec G₁) (inst : Array (Fr p)) (q : ℕ)
    (h : inst.getD (q + 4) 0 = 1) : accSideA codec inst q = some (1, inst.getD (q + 5) 0) := by
  unfold accSideA
  dsimp only
  rw [ite_eq_left h]

variable {G₂ Gₜ : Type}

/-- **`readAccA` unfolded.** The reading is defined exactly when the twelve words fit
    (`o + 12 ≤ size`), the tail is empty or has one word per name, and both sides denote
    points; the accumulator read is then the literal record with those points, the scalars at
    `o + 5` and `o + 11`, and the names zipped with the tail. Used by
    `accumulatorOk_pointAndScalar_iff`. -/
theorem readAccA_eq_some_iff (codec : G1Codec G₁) (names : Array String) (o : ℕ)
    (inst : Array (Fr p)) (a : KzgAcc (Fr p) G₁ G₂ Gₜ) :
    readAccA codec names o inst = some a ↔
      (o + 12 ≤ inst.size ∧
        (inst.size - (o + 12) = 0 ∨ inst.size - (o + 12) = names.size)) ∧
      ∃ PL PR : G₁, AccSideIs codec inst o PL ∧ AccSideIs codec inst (o + 6) PR ∧
        a = { lhs := { bases := #[PL], scalars := #[inst.getD (o + 5) 0], fixedBaseScalars := #[] }
              rhs := { bases := #[PR], scalars := #[inst.getD (o + 11) 0],
                       fixedBaseScalars := (names.toList.zip
                         ((List.range (inst.size - (o + 12))).map
                           fun j => inst.getD (o + 12 + j) 0)).toArray } } := by
  -- Strategy: split on the size condition and on the two side readings; each side reading
  -- is turned into `AccSideIs` by `accSideA_eq_some_iff`, and uniqueness gives the converse.
  have h11 : o + 6 + 5 = o + 11 := by omega
  unfold readAccA
  by_cases hcond : o + 12 ≤ inst.size ∧
      (inst.size - (o + 12) = 0 ∨ inst.size - (o + 12) = names.size)
  · rw [ite_eq_left hcond]
    simp only [hcond, true_and]
    cases hL : accSideA codec inst o with
    | none =>
        simp only [reduceCtorEq, false_iff, not_exists, not_and]
        intro PL PR hPL _ _
        have := (accSideA_eq_some_iff codec inst o PL _).mpr ⟨hPL, rfl⟩
        rw [hL] at this; cases this
    | some l =>
        obtain ⟨PL, sL⟩ := l
        have hl := (accSideA_eq_some_iff codec inst o PL sL).mp hL
        cases hR : accSideA codec inst (o + 6) with
        | none =>
            simp only [reduceCtorEq, false_iff, not_exists, not_and]
            intro PL' PR hPL' hPR _
            have := (accSideA_eq_some_iff codec inst (o + 6) PR _).mpr ⟨hPR, rfl⟩
            rw [hR] at this; cases this
        | some r =>
            obtain ⟨PR, sR⟩ := r
            have hr := (accSideA_eq_some_iff codec inst (o + 6) PR sR).mp hR
            rw [h11] at hr
            simp only [Option.some.injEq]
            constructor
            · intro h
              refine ⟨PL, PR, hl.1, hr.1, ?_⟩
              rw [← h, hl.2, hr.2]
            · rintro ⟨PL', PR', hPL', hPR', rfl⟩
              rw [accSideIs_unique hl.1 hPL', accSideIs_unique hr.1 hPR', hl.2, hr.2]
  · rw [ite_eq_right hcond]
    simp only [reduceCtorEq, false_iff, not_and]
    intro h; exact absurd h hcond

/-- **Under A, flag 1 makes the coordinate words irrelevant.**

    * Statement: if the side at `q` (one of the two sides, `o` or `o + 6`) has flag 1 in
      `inst`, then any `inst'` of the same size that agrees with `inst` outside the four
      coordinate words of that side gives the same reading.
    * Hypotheses: `hq`, the side is one of the two read; `hsize`, the size decides the tail;
      `hsame` leaves only the four coordinate words free.
    * Does not say: anything about the contract, which also ignores them
      (`AccumulatorHelpers.yul`, `load_acc_point` with `is_id`). This is SPEC §2.3's choice
      "whatever the coordinates", against the study's proposed statement, which asks for
      canonical identity words. -/
theorem readAccA_flag_one_congr (codec : G1Codec G₁) (names : Array String) (o : ℕ)
    (inst inst' : Array (Fr p)) (q : ℕ) (hq : q = o ∨ q = o + 6)
    (hsize : inst'.size = inst.size) (hflag : inst.getD (q + 4) 0 = 1)
    (hsame : ∀ i, (i < q ∨ q + 4 ≤ i) → inst'.getD i 0 = inst.getD i 0) :
    readAccA (G₂ := G₂) (Gₜ := Gₜ) codec names o inst' =
      readAccA (G₂ := G₂) (Gₜ := Gₜ) codec names o inst := by
  -- The flagged side reads the same on both arrays: `accSideA_flag_one` ignores its coordinate
  -- words and `hsame` gives the flag and scalar (`hside`). The other side lies outside the free
  -- words, so `accSideA_congr` with `hsame` covers it (`hsides`, one case per value of `q`). The
  -- tail after `o + 12` agrees by `hsame` (`htail`); unfold `readAccA` and rewrite.
  have hside : accSideA codec inst' q = accSideA codec inst q := by
    have hflag' : inst'.getD (q + 4) 0 = 1 := by rw [hsame _ (Or.inr (Nat.le_refl _)), hflag]
    rw [accSideA_flag_one codec inst' q hflag', accSideA_flag_one codec inst q hflag,
      hsame (q + 5) (Or.inr (by omega))]
  have hsides : accSideA codec inst' o = accSideA codec inst o ∧
      accSideA codec inst' (o + 6) = accSideA codec inst (o + 6) := by
    rcases hq with rfl | rfl
    · exact ⟨hside, accSideA_congr codec _ _ _ _ (fun i _ => hsame _ (Or.inr (by omega)))⟩
    · exact ⟨accSideA_congr codec _ _ _ _ (fun i hi => hsame _ (Or.inl (by omega))), hside⟩
  have htail : ∀ j, inst'.getD (o + 12 + j) 0 = inst.getD (o + 12 + j) 0 := fun j =>
    hsame _ (Or.inr (by rcases hq with rfl | rfl <;> omega))
  unfold readAccA
  rw [hsize, hsides.1, hsides.2]
  simp only [htail]

end Sides

/-! ## 7. `accumulatorOk` unfolded: the table of SPEC §2.3 -/

section Unfold
variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- Without an accumulator the conjunct holds. -/
theorem accumulatorOk_none (E : VerifierEnv p G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) : accumulatorOk E params vk none inst :=
  trivial

/-- **`accumulatorOk` under A, as the table of SPEC §2.3.**

    * Statement: with encoding A at offset `o`, the conjunct holds exactly when (1) the
      twelve words fit (`o + 12 ≤ size`); (2) the tail after them is empty or has one word per
      name of `fixed_bases("self_vk", vk)`; (3) the sides at `o` and `o + 6` denote points
      `PL`, `PR` (`AccSideIs`); and (4) Rust's pairing equation holds on
      `L = s_L·PL` and `R = s_R·PR · ∏ t_i·B_i`, `s_L`, `s_R` the words at `o + 5`,
      `o + 11`, `t_i` the tail words and `B_i` the fixed bases looked up by name (the names
      in the order of `selfVkFixedBases`; `-G` is the negated generator,
      `selfVkFixedBases_minusG`).
    * Hypothesis `hk`: the encoding is A.
    * Does not say: that the names are distinct (then the tail length is
      `1 + #fixed + #perm`, as `api.rs:validate_for_vk` checks); a repeated name would be looked
      up to the same base.
    * Used by: SPEC §2.3, as the readable form of the definition. -/
theorem accumulatorOk_pointAndScalar_iff (E : VerifierEnv p G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (enc : AccumulatorEncoding) (inst : Array (Fr p))
    (hk : enc.kind = .pointAndScalar) :
    accumulatorOk E params vk (some enc) inst ↔
      enc.offset + 12 ≤ inst.size ∧
      (inst.size - (enc.offset + 12) = 0 ∨
        inst.size - (enc.offset + 12) = (selfVkFixedBaseNames (P := P) vk).size) ∧
      ∃ PL PR : G₁,
        AccSideIs E.g1 inst enc.offset PL ∧ AccSideIs E.g1 inst (enc.offset + 6) PR ∧
        rustPairingCheck params
          (gsmul (inst.getD (enc.offset + 5) 0) PL)
          (gsmul (inst.getD (enc.offset + 11) 0) PR *
            (((selfVkFixedBaseNames (P := P) vk).toList.zip
                ((List.range (inst.size - (enc.offset + 12))).map
                  fun j => inst.getD (enc.offset + 12 + j) 0)).map
              fun nt => gsmul nt.2
                (AccMsm.lookupFixedBase (selfVkFixedBases (P := P) vk) nt.1)).prod) := by
  -- Strategy: unfold through `readAccA_eq_some_iff`, then rewrite the check into the pairing
  -- equation (`kzgAcc_check_iff`) and each side's evaluation into a product
  -- (`accMsm_eval_single`).
  simp only [accumulatorOk, readAcc, hk]
  simp only [readAccA_eq_some_iff]
  constructor
  · rintro ⟨a, ⟨hcond, PL, PR, hPL, hPR, rfl⟩, hchk⟩
    refine ⟨hcond.1, hcond.2, PL, PR, hPL, hPR, ?_⟩
    have hpc := ((kzgAcc_check_iff _ _ _).mp hchk).2.2
    rw [accMsm_eval_single, accMsm_eval_single] at hpc
    simpa using hpc
  · rintro ⟨h1, h2, PL, PR, hPL, hPR, hchk⟩
    refine ⟨_, ⟨⟨h1, h2⟩, PL, PR, hPL, hPR, rfl⟩, ?_⟩
    -- Neither side panics: the left has no fixed-base name, and every name on the right is
    -- one of `selfVkFixedBaseNames vk`, the keys of the table it is looked up in.
    refine (kzgAcc_check_iff _ _ _).mpr ⟨AccMsm.evalChecked_of (by simp) rfl,
      AccMsm.evalChecked_of ?_ rfl, ?_⟩
    · intro e he
      apply findIdx_isSome_of_mem
      exact (List.of_mem_zip he).1
    · rw [accMsm_eval_single, accMsm_eval_single]
      simpa using hchk

/-- **`accumulatorOk` under B, as the table of SPEC §2.3.**

    * Statement: with encoding B at offset `o`, the conjunct holds exactly when the public
      inputs end with the eight words at `o` (`o + 8 = size`), the first four read as a point
      `L`, the last four as a point `R`, and Rust's pairing equation holds on `L`, `R`.
    * Hypothesis `hk`: the encoding is B.
    * Does not say: anything about the fixed bases, which B never uses.
    * Used by: SPEC §2.3, as the readable form of the definition. -/
theorem accumulatorOk_pointPair_iff (E : VerifierEnv p G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (enc : AccumulatorEncoding) (inst : Array (Fr p)) (hk : enc.kind = .pointPair) :
    accumulatorOk E params vk (some enc) inst ↔
      enc.offset + 8 = inst.size ∧
      ∃ L R : G₁,
        accPoint E.g1 (accWord inst enc.offset) (accWord inst (enc.offset + 1))
          (accWord inst (enc.offset + 2)) (accWord inst (enc.offset + 3)) = some L ∧
        accPoint E.g1 (accWord inst (enc.offset + 4)) (accWord inst (enc.offset + 5))
          (accWord inst (enc.offset + 6)) (accWord inst (enc.offset + 7)) = some R ∧
        rustPairingCheck params L R := by
  -- Strategy: unfold `readAccB`, case on the two point readings, and rewrite the check of a
  -- point pair (`kzgAcc_check_iff`, `pointPairAcc_eval`).
  simp only [accumulatorOk, readAcc, hk]
  unfold readAccB
  by_cases hs : enc.offset + 8 = inst.size
  · rw [ite_eq_left hs]
    simp only [hs, true_and]
    cases hL : accPoint E.g1 (accWord inst enc.offset) (accWord inst (enc.offset + 1))
        (accWord inst (enc.offset + 2)) (accWord inst (enc.offset + 3)) with
    | none => simp
    | some L =>
        cases hR : accPoint E.g1 (accWord inst (enc.offset + 4)) (accWord inst (enc.offset + 5))
            (accWord inst (enc.offset + 6)) (accWord inst (enc.offset + 7)) with
        | none => simp
        | some R =>
            simp only [Option.some.injEq, exists_eq_left']
            rw [kzgAcc_check_iff, and_iff_right (pointPairAcc_evalChecked L R _).1,
              and_iff_right (pointPairAcc_evalChecked L R _).2,
              (pointPairAcc_eval L R _).1, (pointPairAcc_eval L R _).2]
            constructor
            · intro h; exact ⟨L, R, rfl, rfl, h⟩
            · rintro ⟨L', R', rfl, rfl, h⟩; exact h
  · rw [ite_eq_right hs]
    simp [hs]

/-- **On the A encoder's output, `accumulatorOk` is Rust's `Accumulator::check`.** For a
    collapsed accumulator `a` keyed by the names of `fixed_bases("self_vk", vk)`, written by
    the encoder after a prefix of length `offset`, the conjunct holds exactly when Rust's
    check accepts `a`. Hypotheses as in `readAccA_asPublicInput`, plus `hk` (encoding A) and
    `hpre` (the accumulator sits at the configured offset). Does not say that the public
    inputs end after the accumulator words: the statement puts nothing after them. -/
theorem accumulatorOk_asPublicInput_iff (E : VerifierEnv p G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (enc : AccumulatorEncoding) (hk : enc.kind = .pointAndScalar)
    (hshape : enc.limbShapeOk = true) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hp : 2 ^ 224 ≤ p) (hp' : p < 2 ^ 256) (a : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (ha : CollapsedShape (selfVkFixedBaseNames (P := P) vk) a) (pre : Array (Fr p))
    (hpre : pre.size = enc.offset) :
    accumulatorOk E params vk (some enc)
        (pre ++ (KzgAcc.asPublicInput enc E.g1 a).map wordFr) ↔
      KzgAcc.check a params (selfVkFixedBases (P := P) vk) = .ok true := by
  simp only [accumulatorOk, readAcc, hk]
  rw [← hpre, readAccA_asPublicInput enc hshape E.g1 hc hp hp' _ a ha pre]
  simp

/-- **On the B encoder's output, `accumulatorOk` is Rust's pairing check on the pair.** For
    `L`, `R` on which Moonlight's encoder is defined, written after a prefix of length
    `offset`, the conjunct holds exactly when `rustPairingCheck params L R`, which is what
    Moonlight's `verify_wrap_proof` runs (`DualMSM::new(L, R).check`; study §5). Hypotheses
    as in `readAccB_pointPairPublicInput`, plus `hk` and `hpre`. -/
theorem accumulatorOk_pointPairPublicInput_iff (E : VerifierEnv p G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (enc : AccumulatorEncoding) (hk : enc.kind = .pointPair)
    (hshape : enc.limbShapeOk = true) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hp : 2 ^ 224 ≤ p) (L R : G₁) (ws : Array Word256)
    (hws : pointPairPublicInput (P := P) enc E.g1 L R = some ws) (pre : Array (Fr p))
    (hpre : pre.size = enc.offset) :
    accumulatorOk E params vk (some enc) (pre ++ ws.map wordFr) ↔ rustPairingCheck params L R := by
  simp only [accumulatorOk, readAcc, hk]
  rw [← hpre, readAccB_pointPairPublicInput enc hshape E.g1 hc hp L R ws hws pre]
  simp only [Option.some.injEq, exists_eq_left']
  rw [kzgAcc_check_iff, and_iff_right (pointPairAcc_evalChecked L R _).1,
    and_iff_right (pointPairAcc_evalChecked L R _).2,
    (pointPairAcc_eval L R _).1, (pointPairAcc_eval L R _).2]

end Unfold

/-! ## 8. The `-G` base of `selfVkFixedBases` -/

section MinusG

/-- A string that starts with `s` is not `-G` and does not sort before it (`'-' < 's'`). -/
private theorem name_head (s : String) (h : s.toList.head? = some 's') : s ≠ "-G" ∧ ¬ s < "-G" := by
  -- The first part: `"-G"` starts with `'-'`, not `'s'`. The second: write `s` as `'s' :: l` and
  -- unfold `String.lt_iff`; `'s' :: l < ['-', 'G']` would need `'s' < '-'` at the first
  -- character, which `decide` refutes, and the heads differ, so no other case applies.
  constructor
  · intro e; rw [e] at h; simp at h
  · rw [String.lt_iff]
    intro hl
    obtain ⟨c, l, hc⟩ : ∃ c l, s.toList = c :: l := by
      cases hs : s.toList with
      | nil => rw [hs] at h; simp at h
      | cons c l => exact ⟨c, l, rfl⟩
    rw [hc] at h hl
    simp at h
    subst h
    rw [show "-G".toList = ['-', 'G'] from rfl] at hl
    cases hl with
    | rel h' => exact absurd h' (by decide)

/-- The names of fixed commitments under `self_vk` start with `s`. -/
private theorem fixedName_head (i : ℕ) : (fixedCommitmentName "self_vk" i).toList.head? = some 's' := by
  simp [fixedCommitmentName, String.toList_append]

/-- The names of permutation commitments under `self_vk` start with `s`. -/
private theorem permName_head (i : ℕ) : (permCommitmentName "self_vk" i).toList.head? = some 's' := by
  simp [permCommitmentName, String.toList_append]

variable {G₁ : Type}

/-- Inserting a name that sorts after `-G` into a map that starts with `-G` keeps `-G` first. -/
private theorem go_head (g : G₁) (k : String) (v : G₁) (rest : List (String × G₁)) (hk : k ≠ "-G" ∧ ¬ k < "-G") :
    accMapInsert.go k v (("-G", g) :: rest) = ("-G", g) :: accMapInsert.go k v rest := by
  rw [accMapInsert.go]
  have h1 : (k == "-G") = false := by simpa using hk.1
  simp [h1, hk.2]

/-- A run of insertions of names that sort after `-G` keeps `-G` first. -/
private theorem foldl_head (g : G₁) (keys : List ℕ) (name : ℕ → String) (val : ℕ → G₁)
    (hname : ∀ i, name i ≠ "-G" ∧ ¬ name i < "-G") (m : Array (String × G₁))
    (hm : ∃ rest, m.toList = ("-G", g) :: rest) :
    ∃ rest, (keys.foldl (fun m i => accMapInsert m (name i) (val i)) m).toList = ("-G", g) :: rest := by
  induction keys generalizing m with
  | nil => exact hm
  | cons i is ih =>
      apply ih
      obtain ⟨rest, hr⟩ := hm
      refine ⟨accMapInsert.go (name i) (val i) rest, ?_⟩
      unfold accMapInsert
      rw [List.toList_toArray, hr, go_head g _ _ _ (hname i)]

/-- Looking up `-G` in a map that starts with `-G` returns its base. -/
private theorem lookup_head [Group G₁] (g : G₁) (m : Array (String × G₁)) (rest : List (String × G₁))
    (hm : m.toList = ("-G", g) :: rest) : AccMsm.lookupFixedBase m "-G" = g := by
  obtain ⟨l⟩ := m
  simp at hm
  subst hm
  unfold AccMsm.lookupFixedBase
  simp [List.findIdx?_cons]

variable {p : ℕ} [Fact (Nat.Prime p)] {G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The `-G` base of `selfVkFixedBases` is the negated generator** (Rust's
    `fixed_bases`, `mod.rs:113-133`, inserts `-S::C::generator()` under `-G`). Storing
    `(1 : G₁)⁻¹` there, the identity in multiplicative notation, would be wrong (audit,
    "Known items"); this theorem pins the table this file defines. It is what lets
    `accumulatorOk_pointAndScalar_iff` be read as the SPEC §2.3 table, whose first fixed base
    is `-G`. -/
theorem selfVkFixedBases_minusG (vk : VerifyingKey (Fr p) G₁) :
    AccMsm.lookupFixedBase (selfVkFixedBases (P := P) vk) "-G" = P.g₁⁻¹ := by
  -- Strategy: `-G` is inserted first, and every later name starts with `s`, which sorts
  -- after `-`, so each insertion leaves `-G` at the head of the list.
  obtain ⟨rest, hr⟩ := foldl_head P.g₁⁻¹ (List.range vk.permutation.commitments.size)
    (permCommitmentName "self_vk") (fun i => vk.permutation.commitments.getD i 1)
    (fun i => name_head _ (permName_head i)) _
    (foldl_head P.g₁⁻¹ (List.range vk.fixedCommitments.size)
      (fixedCommitmentName "self_vk") (fun i => vk.fixedCommitments.getD i 1)
      (fun i => name_head _ (fixedName_head i)) _ ⟨[], rfl⟩)
  exact lookup_head _ _ rest hr

end MinusG

end Midfall.Reference
