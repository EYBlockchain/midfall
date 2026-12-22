import Midfall.Proofs.Algebra.Word.Modexp

/-!
# Midfall.Proofs.Algebra.Field.Word: the word of a field element

## Purpose
The contract keeps scalars as words below `r`; the Reference verifier computes in `Fr r = ZMod r`.
`wd a` is the word of the field element `a`. Each arithmetic form the generator prints takes such
words to such a word, so the meaning of a block whose inputs are words of field elements can be
computed in the field directly, with no intermediate statement about numbers modulo `r`. Layer:
algebra (SPEC §3), the step from words to the field.

## Main definitions
* `Scal`: the scalar field of the headline statements, `Fr Midfall.Assumptions.r`.
* `wd a`: the canonical representative of `a`, as a word.
* `invStore σ a`: the store after `scalar_inv` on `wd a`.

## Main statements
* `wd_mul`, `wd_add`, `wd_sub`: `mulmod(a, b, r)`, `addmod(a, b, r)`, `addmod(a, sub(r, b), r)`.
* `wd_eq_zero`: `wd a` is the word 0 exactly when `a = 0`. `wd_inj`: `wd` is injective.
* `si_field`: **`let y := scalar_inv(z)` binds the field inverse**, and rejects on 0; the call
  changes only the region `fr` (`invStore_ne`).

## Proof strategy
Compare the numbers (`BitVec.toNat`, `ZMod.val`). `si_field` from the call's meaning `si_sem` and
the honest answer `siIn_honest`.

## Assumptions
`si_field` takes honest precompiles (`Midfall.Spec.HonestPrecompiles`).

## References
SPEC §5.6, §7, §8; `Midfall.Proofs.Algebra.Word.Modexp` (the same fact in numbers modulo `r`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Yul.Bytes

/-- The scalar field, as in the headline statements. -/
abbrev Scal : Type := Fr Midfall.Assumptions.r

/-- **The word of a field element**: its canonical representative, below `r`. -/
def wd (a : Scal) : U256 := BitVec.ofNat 256 a.val

/-- `wd a` as a number. -/
theorem wd_toNat (a : Scal) : (wd a).toNat = a.val := by
  rw [wd, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (ZMod.val_lt a) (by decide))

/-- `wd` is injective. -/
theorem wd_inj {a b : Scal} (h : wd a = wd b) : a = b :=
  ZMod.val_injective _ (by rw [← wd_toNat, ← wd_toNat, h])

/-- `wd a` is the word 0 exactly when `a` is 0. -/
theorem wd_eq_zero (a : Scal) : wd a = 0 ↔ a = 0 :=
  ⟨fun h => wd_inj (h.trans (by simp [wd])), fun h => by simp [h, wd]⟩

/-- A word that is a number below `r` is the word of that number's class. -/
theorem eq_wd {w : U256} {a : Scal} (h : w.toNat = a.val) : w = wd a :=
  BitVec.eq_of_toNat_eq (h.trans (wd_toNat a).symm)

/-- `mulmod(a, b, r)` is the product. -/
theorem wd_mul (a b : Scal) : Op3.eval .mulmod (wd a) (wd b) rW = wd (a * b) :=
  eq_wd (by rw [mulmod_r, wd_toNat, wd_toNat, ZMod.val_mul, frMod_eq_r])

/-- `addmod(a, b, r)` is the sum. -/
theorem wd_add (a b : Scal) : Op3.eval .addmod (wd a) (wd b) rW = wd (a + b) :=
  eq_wd (by rw [addmod_r, wd_toNat, wd_toNat, ZMod.val_add, frMod_eq_r])

/-- `addmod(a, sub(r, b), r)` is the difference: `r - b` does not wrap, since `b < r`. -/
theorem wd_sub (a b : Scal) :
    Op3.eval .addmod (wd a) (Op2.eval .sub rW (wd b)) rW = wd (a - b) := by
  have hb : b.val < frMod := by rw [frMod_eq_r]; exact ZMod.val_lt b
  have hr : rW.toNat = frMod := by decide
  have hs : (Op2.eval .sub rW (wd b)).toNat = frMod - b.val := by
    have hle : (wd b).toNat ≤ rW.toNat := by rw [wd_toNat, hr]; omega
    exact (BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)).trans (by rw [wd_toNat, hr])
  refine eq_wd ?_
  have h : a - b = ((a.val + (frMod - b.val) : Nat) : Scal) := by
    have h0 : ((frMod : Nat) : Scal) = 0 := by rw [frMod_eq_r]; exact ZMod.natCast_self _
    rw [Nat.cast_add, Nat.cast_sub hb.le, h0, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    ring
  rw [addmod_r, hs, wd_toNat, h, ZMod.val_natCast, frMod_eq_r]

/-! ### `scalar_inv` -/

/-- The store after `scalar_inv` on `wd a`: the frame, its first word overwritten by the answer. -/
def invStore (σ : Store) (a : Scal) : Store :=
  Store.setOut (frameStore σ (wd a)) siIO (Bytes.wordBytes (wd a⁻¹))

/-- **`scalar_inv` changes only its frame**, the region `fr`. -/
theorem invStore_ne (σ : Store) (a : Scal) {k : Slot} (h : ∀ i, k ≠ .mem "fr" i) :
    invStore σ a k = σ k := by
  cases k with
  | var x => simp [invStore, Store.setOut, frameStore, Store.set]
  | mem r i =>
      have hr : r ≠ "fr" := fun he => h i (by rw [he])
      simp [invStore, Store.setOut, frameStore, Store.set, hr]

/-- **`let y := scalar_inv(z)` binds the inverse, in the field.**

    In words: with honest precompiles, when `z` holds the word of `a`, the call site rejects if
    `a = 0`, and otherwise ends normally with `y` bound to the word of `a⁻¹`.

    Hypotheses: `hP`, honest precompiles; `hF`, the helper table has `scalar_inv`'s printed entry;
    `hz`, the argument.

    What it says beyond `si_inv_link`: the value on 0, and the store after the call.

    Used by every block that inverts a scalar. -/
theorem si_field {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}
    (hP : Midfall.Spec.HonestPrecompiles Pc product) {C : Ctx} (env : ExecEnv) {A : Nat}
    (hF : C.F.lookup "scalar_inv" = some (siSig A).2) (y z : String) (s : Nat) {V : Vars}
    (σ : Store)
    {a : Scal} (hz : look V z = some (wd a)) :
    (siCallPC y z s A).toACode.sem C env (Oracle.ordinary Pc) V σ =
      if a = 0 then .reject else .next ((y, wd a⁻¹) :: V) (invStore σ a) := by
  rw [si_sem C env Pc y z s V σ (wd a) hF hz]
  by_cases h : a = 0
  · rw [ite_eq_left ((wd_eq_zero a).mpr h), ite_eq_left h]
  · have h0 : 0 < (wd a).toNat := by
      rw [wd_toNat]; exact Nat.pos_of_ne_zero fun h' => h ((ZMod.val_eq_zero a).mp h')
    have hr : (wd a).toNat < frMod := by rw [wd_toNat, frMod_eq_r]; exact ZMod.val_lt a
    have hans : Pc (BitVec.ofNat 256 5) (siIn (wd a)) = some (Bytes.wordBytes (wd a⁻¹)) := by
      rw [siIn_honest Pc product hP _ h0 hr, wordBytes_eq, wd_toNat, wd_toNat,
        show ((a.val : Nat) : ZMod Midfall.Yul.blsR) = a from ZMod.natCast_zmod_val a]
      rfl
    have hlen : siIO.lenOk (Bytes.wordBytes (wd a⁻¹)) = true := by
      simp [CallIO.lenOk, Bytes.wordBytes]
    rw [ite_eq_right (fun h' => h ((wd_eq_zero a).mp h')), ite_eq_right h, hans]
    dsimp only
    rw [ite_eq_left hlen, CallIO.answer, overlay_same_len _ _ (by
      simp [Bytes.wordBytes, Bytes.wordsBytes]), show 32 * 0 = 0 from rfl, wordFrom_wordBytes,
      invStore]

end Midfall.Proofs.Algebra
