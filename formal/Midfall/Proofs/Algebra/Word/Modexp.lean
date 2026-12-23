import Midfall.Proofs.Algebra.Meaning.Opening
import Midfall.Proofs.Yul.Bytes
import Midfall.Spec.Precompiles
import Midfall.Spec.Assumptions.Eip2537

/-!
# Midfall.Proofs.Algebra.Word.Modexp: `scalar_inv` computes the field inverse

## Purpose
The `scalar_inv` call site's meaning (`Midfall.Proofs.Algebra.si_sem`) holds for any precompile
function: `y` is whatever the modexp precompile answers on the frame `[32, 32, 32, x, r - 2, r]`.
This file links it to the specification: the frame is the specification's inversion frame
(`Midfall.Yul.modexpInvFrame`), so with honest precompiles (`Midfall.Spec.HonestPrecompiles`)
the answer is the 32 bytes of `x⁻¹` in `ZMod r`, and `y · x ≡ 1 (mod r)`. It also identifies the
printed modulus with the specification's. It is the only algebra file that imports the
specification (SPEC §3). Layer: algebra (SPEC §3, §11).

**Hazard.** This file loads Mathlib (through `Midfall.Spec.Assumptions.Eip2537`). With Mathlib
loaded, `2 ^ 256` elaborates through `Monoid.npow`, and plain `simp` on bounds such as
`a % r < 2 ^ 256` can loop or fail; bounds here are closed by `exact` with a decided inequality,
or by `simp only [BitVec.toNat_ofNat]` and `Nat.mod_eq_of_lt`, never by plain `simp`.

## Main definitions
None.

## Main statements
* `frMod_eq_r`, `frMod_eq_blsR`: the printed modulus `frMod` is the scalar field's order.
* `wordBytes_eq`: the bytes of a word are the specification's big-endian encoding.
* `siIn_frame`: `scalar_inv`'s precompile input is `modexpInvFrame x`.
* `siIn_sent`: this input has the shape for which honest precompiles are assumed.
* `siIn_honest`: with honest precompiles, the answer on it is the bytes of `x⁻¹`.
* `si_inv_link`: **`let y := scalar_inv(z)` binds the inverse of `z` modulo `r`**, with honest
  precompiles, for a nonzero canonical argument.

## Proof strategy
`siIn_frame`: each of the six frame words by `wordBytes_eq`, then both sides are the same list.
`siIn_honest`: `HonestPrecompiles` at the modexp relation, with the specification's
`modexpInv_correct`. `si_inv_link`: `si_sem`, the answer by `siIn_honest`, its bytes read back
(`wordFrom_wordBytes`), the product by field arithmetic in `ZMod r`.

## Assumptions
`HonestPrecompiles` (the precompiles answer as the specification's relations say); for
`si_inv_link`, `0 < x < r`.

## References
SPEC §7 (precompiles), §8, §18.8; `Midfall.Spec.Assumptions.Eip2537.modexpInv_correct`. Moved from
the slice (SPEC §18.8).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul.Bytes

/-- **The printed modulus is the scalar field's order**: `frMod` of `Midfall.Ir.Helpers` is
    `Midfall.Assumptions.r` (CompPoly's `BLS12_381.scalarFieldSize`). -/
theorem frMod_eq_r : frMod = Midfall.Assumptions.r := by decide

/-- `frMod` is the specification's `blsR`, by definition (the same literal). -/
theorem frMod_eq_blsR : frMod = Midfall.Yul.blsR := rfl

/-- **The bytes of a word are the specification's big-endian encoding** (`bytesNatBE`, 32
    bytes). Used by `siIn_frame` and `si_inv_link`. -/
theorem wordBytes_eq (w : U256) :
    Bytes.wordBytes w = (Midfall.Yul.bytesNatBE w.toNat 32).data.toList := by
  apply List.ext_getElem (by simp [Bytes.wordBytes, Midfall.Yul.bytesNatBE])
  intro i h1 h2
  simp [Bytes.wordBytes, Midfall.Yul.bytesNatBE, byteAt_eq]

open Midfall.Yul in
/-- **`scalar_inv`'s input is the specification's inversion frame** (`modexpInvFrame`). Used by
    `siIn_honest`. -/
theorem siIn_frame (x : U256) : ByteArray.mk (siIn x).toArray = modexpInvFrame x.toNat := by
  -- Strategy: each of the six words by `wordBytes_eq`; then both sides are the same list.
  have e32 : Bytes.wordBytes (BitVec.ofNat 256 32) = (bytesNatBE 32 wordBytes).data.toList := by
    rw [wordBytes_eq]; rfl
  have e2 : Bytes.wordBytes (BitVec.ofNat 256 frMod - BitVec.ofNat 256 2) =
      (bytesNatBE (blsR - 2) wordBytes).data.toList := by
    rw [wordBytes_eq]; rfl
  have er : Bytes.wordBytes (BitVec.ofNat 256 frMod) =
      (bytesNatBE blsR wordBytes).data.toList := by
    rw [wordBytes_eq]; rfl
  have ex := wordBytes_eq x
  cases hf : modexpInvFrame x.toNat with
  | mk d =>
  congr 1
  apply Array.toList_inj.mp
  have hd : d.toList = (modexpInvFrame x.toNat).data.toList := by rw [hf]
  rw [hd]
  simp only [siIn, CallIO.input, Bytes.wordsBytes, frameStore, Store.set,
    List.range_succ, List.range_zero, List.flatMap_append, List.flatMap_singleton,
    List.flatMap_nil]
  simp [e32, e2, er, ex, modexpInvFrame, modexpFrame, bytesOfWords, bytesAppend,
    Midfall.Bytes.empty, wordBytes]

open Midfall.Yul in
/-- **`scalar_inv`'s input has the shape that the assumption on modexp speaks of**: 192 bytes that
    begin with the length words 32, 32, 32 (`Midfall.Spec.SentByContract`). True for any argument
    `x`, also one that is not canonical. Used by `siIn_honest`. -/
theorem siIn_sent (x : U256) : Midfall.Spec.SentByContract modexpAddress (siIn x) := by
  -- Strategy: the frame by `siIn_frame`; it is the header, 96 bytes, and then three words.
  have h : siIn x = (bytesOfWords [32, 32, 32]).data.toList ++
      ((bytesNatBE x.toNat wordBytes).data.toList ++
        ((bytesNatBE (blsR - 2) wordBytes).data.toList ++
          (bytesNatBE blsR wordBytes).data.toList)) := by
    have := congrArg (fun b : Bytes => b.data.toList) (siIn_frame x)
    simpa [modexpInvFrame, modexpFrame, bytesAppend, wordBytes] using this
  have h0 : (bytesOfWords [32, 32, 32]).data.toList.length = modexpHeaderBytes := by decide
  have hw (v : ℕ) : (bytesNatBE v wordBytes).data.toList.length = 32 := by
    simp [bytesNatBE, wordBytes]
  refine .inl ⟨rfl, ?_, ?_⟩
  · rw [h, List.length_append, List.length_append, List.length_append, h0, hw, hw, hw]; rfl
  · rw [h, List.take_left' h0]

open Midfall.Yul in
/-- **The honest modexp answer on `scalar_inv`'s frame**: for `0 < x < r`, the 32 bytes of
    `x⁻¹` in `ZMod r` (from `modexpInv_correct`). Used by `si_inv_link`. -/
theorem siIn_honest (P : Precompiles) (product : PairingProduct)
    (hP : Midfall.Spec.HonestPrecompiles P product) (x : U256) (h0 : 0 < x.toNat)
    (hr : x.toNat < frMod) :
    P (BitVec.ofNat 256 5) (siIn x) =
      some (bytesNatBE ((x.toNat : ZMod blsR)⁻¹).val wordBytes).data.toList := by
  -- Strategy: `HonestPrecompiles` at the modexp relation; the frame by `siIn_frame`; the input
  -- is valid because the model's output exists (`modexpInv_correct`).
  have hm := Midfall.Assumptions.modexpInv_correct x.toNat h0 hr
  have h := hP _ (by simp [honestRelations] : modexpRelation ∈ honestRelations product) (siIn x)
    (siIn_sent x)
  rw [show modexpRelation.address = BitVec.ofNat 256 5 from rfl] at h
  rw [h, siIn_frame]
  have hv : modexpValidInput (modexpInvFrame x.toNat) = true := by
    simp only [modexpValidInput]
    revert hm
    simp only [modexpOutput, modexpParse?]
    split <;> simp_all
  simp [ExternalCallRelation.respond, hv, modexpRelation, hm]
  rfl

open Midfall.Yul in
/-- **`let y := scalar_inv(z)` binds the inverse of `z` modulo `r`** (proved, not assumed).

    In words: with honest precompiles, for any helper table with `scalar_inv`'s printed entry and
    any variables with `z = x`, `0 < x < r`, the call site ends normally, binding `y` to a number
    below `r` whose product with `x` is `1` modulo `r`.

    Hypotheses: `hP` (honest precompiles); `hF` (the helper entry); `hx`, `h0`, `hr` (the argument
    is a nonzero canonical scalar).

    What it does not say: anything for `x ≥ r` (the helper does not reduce its argument; the
    caller's arguments are canonical by construction).

    Used to tie the opening family to the specification's field arithmetic. -/
theorem si_inv_link (P : Precompiles) (product : PairingProduct) (C : Ctx) (env : ExecEnv)
    (y z : String) (s : Nat) {A : Nat} (V : Vars) (σ : Store) (x : U256)
    (hP : Midfall.Spec.HonestPrecompiles P product)
    (hF : C.F.lookup "scalar_inv" = some (siSig A).2) (hx : look V z = some x) (h0 : x ≠ 0)
    (hr : x.toNat < frMod) :
    ∃ w σ', (siCallPC y z s A).toACode.sem C env (Oracle.ordinary P) V σ = .next ((y, w) :: V) σ' ∧
      (w.toNat * x.toNat) % frMod = 1 ∧ w.toNat < frMod := by
  -- Strategy: `si_sem`; the answer by `siIn_honest`; its bytes read back by `wordBytes_eq` and
  -- `wordFrom_wordBytes`; the product by `ZMod` arithmetic in the field `ZMod blsR`.
  -- (1) the argument is positive and the inverse fits a word; (2) the meaning, the honest
  -- answer and its length; (3) the bound word; (4) the product.
  -- (1)
  have hx0 : 0 < x.toNat := by
    rcases Nat.eq_zero_or_pos x.toNat with h | h
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) h0
    · exact h
  have hlt : ((x.toNat : ZMod blsR)⁻¹).val < blsR := ZMod.val_lt _
  have hW : ((x.toNat : ZMod blsR)⁻¹).val < 2 ^ 256 := Nat.lt_trans hlt (by decide)
  have hout : (bytesNatBE ((x.toNat : ZMod blsR)⁻¹).val wordBytes).data.toList =
      Bytes.wordBytes (BitVec.ofNat 256 ((x.toNat : ZMod blsR)⁻¹).val) := by
    rw [wordBytes_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW]; rfl
  -- (2)
  rw [si_sem C env P y z s V σ x hF hx, ite_eq_right h0, siIn_honest P product hP x hx0 hr, hout]
  have hlen : siIO.lenOk (Bytes.wordBytes (BitVec.ofNat 256 ((x.toNat : ZMod blsR)⁻¹).val)) =
      true := by simp [CallIO.lenOk, Bytes.wordBytes]
  refine ⟨_, _, by dsimp only; rw [ite_eq_left hlen], ?_⟩
  -- (3)
  have hy : siIO.answer (frameStore σ x)
      (Bytes.wordBytes (BitVec.ofNat 256 ((x.toNat : ZMod blsR)⁻¹).val)) 0 =
      BitVec.ofNat 256 ((x.toNat : ZMod blsR)⁻¹).val := by
    rw [CallIO.answer, overlay_same_len _ _ (by simp [Bytes.wordBytes, Bytes.wordsBytes]),
      show 32 * 0 = 0 from rfl, wordFrom_wordBytes]
  rw [hy, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hW, frMod_eq_blsR]
  refine ⟨?_, hlt⟩
  -- (4)
  have hne : (x.toNat : ZMod blsR) ≠ 0 := fun h => by
    have hd := (ZMod.natCast_eq_zero_iff x.toNat blsR).mp h
    exact absurd (Nat.le_of_dvd hx0 hd) (by rw [frMod_eq_blsR] at hr; omega)
  have hxv : (x.toNat : ZMod blsR).val = x.toNat :=
    ZMod.val_natCast_of_lt (by rw [frMod_eq_blsR] at hr; exact hr)
  rw [show ((x.toNat : ZMod blsR)⁻¹).val * x.toNat % blsR =
    ((x.toNat : ZMod blsR)⁻¹ * (x.toNat : ZMod blsR)).val by rw [ZMod.val_mul, hxv],
    inv_mul_cancel₀ hne, ZMod.val_one]

end Midfall.Proofs.Algebra
