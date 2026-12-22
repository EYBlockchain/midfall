import Midfall.Proofs.Algebra.Stages.Accumulator.Load
import Midfall.Proofs.Algebra.Stages.Accumulator.Msm
import Midfall.Proofs.Algebra.Stages.Early

/-!
# Midfall.Proofs.Algebra.Stages.Accumulator.Typed: the sides as points and scalars

## Purpose
The words that the decoder leaves are the point that the Reference's reader gives, and `accT` is one
product for each side when no scalar follows the accumulator. No code here: this is the typed half
of `acc_sem`. Layer: algebra (SPEC §10), part 1, group W1 of docs/STAGES.md.

## Main definitions
* `fourBytes`, `ptAt`: the 128 bytes of four words, and the element with this form.
* `sideT`, `sideScalar`: the point and the scalar of a side. `sideLen`: the words of a side.
* `bothT`: the check on the two sides.

## Main statements
* `ptAt_coords`, `ptAt_zero`: the element of two coordinates, and of four zero words.
* `pointWords_bind`: **the decoder's words and `accPoint` give the same point.**
* `ptWords_bind`: the same for a side, with its flag and its scalar.
* `accT_eq`: **`accT` is `bothT`** when the plan has no tail.

## Proof strategy
The two words of a coordinate are its 16-48 frame (`eipCoordFrame`), so the four words of a point
are `eipBytes`. The flag is compared as a number in the code and as a field element in `accSideA`; 0
and 1 are the same in both. A multiplication with one pair is `gsmul` (`msmSpecific_eq_prod`), and
the point pair's scalar 1 does nothing (`gsmul_one`).

## Assumptions
`G1CodecLaws` for the identity (`toEip_one`, `ofEip_toEip`).

## Not covered
A plan with a tail: `accT` has a value there that the code's annotations do not follow (see
`acc_sem`).

## References
`Midfall/Reference/AccumulatorVerdict.lean` (`accPoint`, `accSideA`), `Stages/Early.lean` (`accT`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir (AccKind AccPlan)
open Midfall.Ir.Bytes (wordBytes wordsBytes)
open Midfall.Proofs.Yul.Bytes Midfall.Proofs.Algebra

section Points
variable {G : Type} {g1 : G1Codec G}

/-- The bytes of four words. -/
def fourBytes (ws : ℕ → U256) : Bytes := ⟨(wordsBytes ws 4).toArray⟩

/-- The group element whose 128-byte form is the four words `ws`, if there is one. -/
def ptAt (g1 : G1Codec G) (ws : ℕ → U256) : Option G := g1.ofEip? (fourBytes ws)

/-- They are 128 bytes. -/
theorem fourBytes_size (ws : ℕ → U256) : (fourBytes ws).size = Midfall.Yul.g1Bytes :=
  wordsBytes_length ws 4

/-- Only the first four words count. -/
theorem ptAt_congr {ws ws' : ℕ → U256} (h : ∀ j < 4, ws j = ws' j) : ptAt g1 ws = ptAt g1 ws' := by
  have e : wordsBytes ws 4 = wordsBytes ws' 4 := by
    simp only [wordsBytes, List.range_succ, List.range_zero, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, h 0 (by omega), h 1 (by omega), h 2 (by omega),
      h 3 (by omega)]
  rw [ptAt, ptAt, fourBytes, fourBytes, e]

/-- The two words of a coordinate below the modulus are its padded 64 bytes. -/
theorem coord_bytes {x : ℕ} (hx : x < accFpModulus) :
    wordBytes (coordHi x) ++ wordBytes (coordLo x) =
      (natToBytesBE 0 16 ++ natToBytesBE x 48).data.toList := by
  rw [← eipCoordFrame x (eipCoord_hi_lt_128 x hx), wordBytes_eq, wordBytes_eq,
    bytesNatBE_eq_natToBytesBE, bytesNatBE_eq_natToBytesBE]
  rfl

/-- The words of two coordinates below the modulus are the element with the bytes `eipBytes x y`,
    if there is one. -/
theorem ptAt_coords {x y : ℕ} (hx : x < accFpModulus) (hy : y < accFpModulus) :
    ptAt g1 (fun j => [coordHi x, coordLo x, coordHi y, coordLo y].getD j 0) =
      g1.ofEip? (eipBytes x y) := by
  refine congrArg g1.ofEip? (ByteArray.ext (Array.toList_inj.mp ?_))
  have h : wordsBytes (fun j => [coordHi x, coordLo x, coordHi y, coordLo y].getD j 0) 4 =
      (wordBytes (coordHi x) ++ wordBytes (coordLo x)) ++
        (wordBytes (coordHi y) ++ wordBytes (coordLo y)) := by
    simp [wordsBytes, List.range_succ]
  refine h.trans ?_
  rw [coord_bytes hx, coord_bytes hy, eipBytes]
  simp

variable [Group G]

/-- Four zero words are the identity. -/
theorem ptAt_zero (hc : G1CodecLaws g1) : ptAt g1 (fun _ => 0) = some 1 := by
  have h := ptAt_coords (g1 := g1) (x := 0) (y := 0) (by decide) (by decide)
  have h0 : (fun j => [coordHi 0, coordLo 0, coordHi 0, coordLo 0].getD j 0) = fun _ => 0 := by
    funext j
    rcases j with _ | _ | _ | _ | j <;> rfl
  rw [h0] at h
  rw [h, eipBytes, ← natToBytesBE_zero_128, ← hc.toEip_one, hc.ofEip_toEip]

/-! ### One side -/

/-- **One side of the accumulator**, at word `q` of the public inputs: its point and its scalar,
    which is 1 for a point pair. -/
def sideT (g1 : G1Codec G) (kind : AccKind) (inst : Array (Fr r)) (q : ℕ) : Option (G × Fr r) :=
  match kind with
  | .pointPair => (accPoint g1 (accWord inst q) (accWord inst (q + 1)) (accWord inst (q + 2))
      (accWord inst (q + 3))).map fun P => (P, 1)
  | .pointAndScalar => accSideA g1 inst q

/-- The scalar of a side. -/
def sideScalar (kind : AccKind) (inst : Array (Fr r)) (q : ℕ) : Fr r :=
  match kind with
  | .pointPair => 1
  | .pointAndScalar => inst.getD (q + 5) 0

omit [Group G] in
/-- **The decoder's words and the Reference's reader agree on a point.** -/
theorem pointWords_bind (a0 a1 a2 a3 : ℕ) :
    (pointWords none a0 a1 a2 a3).bind (ptAt g1) = accPoint g1 a0 a1 a2 a3 := by
  rw [pointWords, ite_eq_right (by simp), ite_eq_left (.inl rfl), accPoint]
  cases h1 : accCoord a0 a1 with
  | none => rfl
  | some x =>
      cases h2 : accCoord a2 a3 with
      | none => rfl
      | some y =>
          dsimp only
          by_cases h0 : x = 0 ∧ y = 0
          · rw [ite_eq_left h0, ite_eq_left h0]; rfl
          · rw [ite_eq_right h0, ite_eq_right h0, Option.bind_some]
            exact ptAt_coords (accCoord_lt h1) (accCoord_lt h2)

/-- **A side's words, read as an element, are the side of the Reference**, with its scalar.

    In words: decode the public inputs from word `q` on, take the element with these 128 bytes, and
    add the scalar. This is `sideT`: `accPoint` with the scalar 1 for a point pair, `accSideA` with
    a flag. Each side has no value for the same inputs. Used by `side_call`. -/
theorem ptWords_bind (hc : G1CodecLaws g1) (kind : AccKind) (inst : Array (Fr r)) (q : ℕ) :
    (ptWords kind fun j => accWord inst (q + j)).bind
        (fun ws => (ptAt g1 ws).map fun Q => (Q, sideScalar kind inst q)) =
      sideT g1 kind inst q := by
  cases kind with
  | pointPair =>
      rw [sideT, ← pointWords_bind, Option.map_bind]
      rfl
  | pointAndScalar =>
      have hr : Fact (1 < r) := ⟨(Fact.out : Nat.Prime r).one_lt⟩
      have h1 : inst.getD (q + 4) 0 = 1 ↔ accWord inst (q + 4) = 1 := by
        rw [accWord, ZMod.val_eq_one (Fact.out : 1 < r)]
      have h0 : inst.getD (q + 4) 0 = 0 ↔ accWord inst (q + 4) = 0 := by
        rw [accWord, ZMod.val_eq_zero]
      show (pointWords (some (accWord inst (q + 4))) (accWord inst q) (accWord inst (q + 1))
        (accWord inst (q + 2)) (accWord inst (q + 3))).bind _ = accSideA g1 inst q
      unfold accSideA
      dsimp only
      by_cases e1 : accWord inst (q + 4) = 1
      · rw [ite_eq_left (h1.mpr e1), e1, pointWords, ite_eq_left rfl, Option.bind_some,
          ptAt_zero hc]
        rfl
      · rw [ite_eq_right (mt h1.mp e1)]
        by_cases e0 : accWord inst (q + 4) = 0
        · rw [ite_eq_left (h0.mpr e0), ← pointWords_bind, Option.map_bind, e0,
            pointWords_coords (.inr rfl), pointWords_coords (.inl rfl)]
          rfl
        · rw [ite_eq_right (mt h0.mp e0), pointWords, ite_eq_right (by simp [e1]),
            ite_eq_right (by simp [e0])]
          rfl

/-! ### Both sides -/

/-- The words from the start of the left side to the start of the right one. -/
def sideLen : AccKind → ℕ
  | .pointPair => 4
  | .pointAndScalar => 6

variable [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

/-- **The check of the accumulator, when no scalar follows it**, on the two sides. -/
def bothT (g1 : G1Codec G) (kind : AccKind) (inst : Array (Fr r)) (o : ℕ) :
    Option (Option (G × G)) :=
  match sideT g1 kind inst o, sideT g1 kind inst (o + sideLen kind) with
  | some L, some R => some (some (gsmul L.2 L.1, gsmul R.2 R.1))
  | _, _ => none

/-- **Without a tail, `accT` is one product for each side.** `gen` and `vk` do not matter then:
    they only give the bases of the tail. Used by `acc_sem`. -/
theorem accT_eq {p : Midfall.Gen.Plan} {A : AccPlan} (hA : p.acc = some A) (ht : p.accTail = 0)
    (gen : G) (vk : VerifyingKey (Fr r) G) (inst : Array (Fr r)) :
    accT g1 gen p vk inst = bothT g1 A.kind inst A.offset := by
  have hb : accTailBasesT gen p vk = [] := by rw [accTailBasesT, ite_eq_left ht]
  unfold accT
  unfold Midfall.Gen.Plan.acc at hA
  obtain ⟨e, he, rfl⟩ := Option.map_eq_some_iff.mp hA
  rw [he]
  obtain ⟨o, nl, nb, kind⟩ := e
  cases kind with
  | pointPair =>
      dsimp only [bothT, sideT, sideLen]
      cases accPoint g1 (accWord inst o) (accWord inst (o + 1)) (accWord inst (o + 2))
        (accWord inst (o + 3)) with
      | none => rfl
      | some L =>
          cases accPoint g1 (accWord inst (o + 4)) (accWord inst (o + 4 + 1))
            (accWord inst (o + 4 + 2)) (accWord inst (o + 4 + 3)) with
          | none => rfl
          | some R => simp [gsmul_one]
  | pointAndScalar =>
      dsimp only [bothT, sideT, sideLen]
      rw [hb]
      cases accSideA g1 inst o with
      | none => rfl
      | some L =>
          cases accSideA g1 inst (o + 6) with
          | none => rfl
          | some R => simp [msmSpecific_eq_prod]

end Points

end Midfall.Proofs.Algebra.Stages
