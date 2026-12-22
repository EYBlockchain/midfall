import Midfall.Proofs.Algebra.Local

/-!
# Midfall.Proofs.Algebra.Stages.Direct.Loose: words that are a scalar, but for one case

## Purpose
In the direct quotient a variable does not always hold the canonical representative of its scalar:
`sub(r, x)` is `r`, and not 0, if `x` is 0. This file defines the relation that such a word has to
its scalar, and proves that the field operations keep it. Layer: algebra (SPEC §10).

## Main definitions
* `Loose w a`: the word `w` is a number at most `r` in the class of `a`.
* `Has V x a`: the variable `x` has such a word.

## Main statements
* `loose_wd`: the canonical representative is one.
* `Loose.add`, `Loose.mul`: `addmod` and `mulmod` of loose words are canonical representatives.
* `Loose.neg`: `sub(r, w)` is a loose word.

## Proof strategy
Arithmetic on the numbers of the words.

## Assumptions
None.

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Direct/Tree.lean` (`px`); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Assumptions (r)

/-! ### Loose words -/

/-- **`w` is a number at most `r` in the class of `a`.** The canonical representative of `a` is one;
    `r` is another one for `a = 0`. -/
def Loose (w : U256) (a : Scal) : Prop := w.toNat ≤ frMod ∧ ((w.toNat : ℕ) : Scal) = a

/-- The canonical representative. -/
theorem loose_wd (a : Scal) : Loose (wd a) a := by
  refine ⟨?_, ?_⟩
  · rw [wd_toNat, frMod_eq_r]; exact (ZMod.val_lt a).le
  · rw [wd_toNat, ZMod.natCast_zmod_val]

/-- `addmod` of loose words is the canonical representative of the sum. -/
theorem Loose.add {u w : U256} {a b : Scal} (hu : Loose u a) (hw : Loose w b) :
    Op3.eval .addmod u w rW = wd (a + b) := by
  refine eq_wd ?_
  rw [addmod_r, ← hu.2, ← hw.2, ← Nat.cast_add, ZMod.val_natCast, frMod_eq_r]

/-- `mulmod` of loose words is the canonical representative of the product. -/
theorem Loose.mul {u w : U256} {a b : Scal} (hu : Loose u a) (hw : Loose w b) :
    Op3.eval .mulmod u w rW = wd (a * b) := by
  refine eq_wd ?_
  rw [mulmod_r, ← hu.2, ← hw.2, ← Nat.cast_mul, ZMod.val_natCast, frMod_eq_r]

/-- `sub(r, w)` is a loose word of `-a`: it is `r` if `w` is 0. -/
theorem Loose.neg {w : U256} {a : Scal} (h : Loose w a) : Loose (Op2.eval .sub rW w) (-a) := by
  have hr : rW.toNat = frMod := by decide
  have hs : (Op2.eval .sub rW w).toNat = frMod - w.toNat :=
    (BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hr]; exact h.1))).trans (by rw [hr])
  refine ⟨by omega, ?_⟩
  have h0 : ((frMod : Nat) : Scal) = 0 := by rw [frMod_eq_r]; exact ZMod.natCast_self _
  rw [hs, Nat.cast_sub h.1, h0, h.2, zero_sub]

/-- **The variable `x` has a loose word of `a`.** -/
def Has (V : Vars) (x : String) (a : Scal) : Prop := ∃ w, look V x = some w ∧ Loose w a

/-- A variable's value in an expression. -/
theorem Has.eval {env : ExecEnv} {V : Vars} {σ : Store} {x : String} {a : Scal} (h : Has V x a) :
    Loose ((pv x).toAExpr.eval env V σ) a := by
  obtain ⟨w, h1, h2⟩ := h
  simpa [PExpr.toAExpr, AExpr.eval, h1] using h2

/-- The same lookup, the same value. -/
theorem Has.of_look {V V' : Vars} {x : String} {a : Scal} (h : Has V x a)
    (e : look V' x = look V x) : Has V' x a := h.imp fun _ h => ⟨e.trans h.1, h.2⟩

end Midfall.Proofs.Algebra.Stages.Direct
