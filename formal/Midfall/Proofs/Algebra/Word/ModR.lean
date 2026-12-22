import Midfall.Ir.Helpers

/-!
# Midfall.Proofs.Algebra.Word.ModR: words as numbers modulo `r`

## Purpose
The verifier computes in the scalar field with `mulmod` and `addmod` by the word `r` (`frMod`).
A block's meaning is stated on words, as the code computes them; to compare it with the
specification, which works with numbers modulo `r`, each word-level expression is read as a
number. This file gives that reading once, for every family: `mulmod`, `addmod`, the running
product `x^k`, and its 128-bit truncation. Layer: algebra (SPEC §3, §11).

## Main definitions
* `rW`: `r` as a word.
* `powW x k`: the running product as the code computes it (`1`, then `mulmod(previous, x, r)`).
* `powE trunc x s`: power `s`, truncated to its low 128 bits when `trunc`.
* `polyS e p k`: `Σ_{s ≤ k} e s · p s` over the naturals.

## Main statements
* `mulmod_r`, `addmod_r`: `mulmod`/`addmod` by `r`, as numbers.
* `powW_toNat`: **the running product is `x^k mod r`**.
* `powE_toNat`: power `s` as a number, truncated or not.

## Proof strategy
Unfold `Op3.eval`; `r < 2^256` is decided; the bounds are closed by `exact` with
`Nat.mod_eq_of_lt` (never by plain `simp`, see `Midfall.Proofs.Algebra.Word.Modexp`).

## Assumptions
None.

## References
SPEC §8, §18.8. Moved from the slice (SPEC §18.8).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Algebra
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir

/-- `r` (the scalar field's order, `frMod`) as a word. -/
abbrev rW : U256 := BitVec.ofNat 256 frMod

/-- The running product as the code computes it: `1`, then `mulmod(previous, x, r)`. -/
def powW (x : U256) : Nat → U256
  | 0 => BitVec.ofNat 256 1
  | k + 1 => Op3.eval .mulmod (powW x k) x rW

/-- Power `s` as the `x4` block binds it: the product, truncated to 128 bits when `trunc`. -/
def powE (trunc : Bool) (x : U256) (s : Nat) : U256 :=
  if trunc then powW x s &&& BitVec.ofNat 256 mask128 else powW x s

/-- `Σ_{s ≤ k} e s · p s` over the naturals. -/
def polyS (e p : Nat → Nat) : Nat → Nat
  | 0 => e 0
  | k + 1 => polyS e p k + e (k + 1) * p (k + 1)

/-- `r > 1`. -/
theorem frMod_pos : 1 < frMod := by decide

/-- `mulmod` by `r`, as numbers. -/
theorem mulmod_r (a b : U256) : (Op3.eval .mulmod a b rW).toNat = a.toNat * b.toNat % frMod := by
  have h2 : rW.toNat = frMod := by decide
  have h3 : a.toNat * b.toNat % frMod < 2 ^ 256 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  simp only [Op3.eval, h2]; exact Nat.mod_eq_of_lt h3

/-- `addmod` by `r`, as numbers. -/
theorem addmod_r (a b : U256) :
    (Op3.eval .addmod a b rW).toNat = (a.toNat + b.toNat) % frMod := by
  have h2 : rW.toNat = frMod := by decide
  have h3 : (a.toNat + b.toNat) % frMod < 2 ^ 256 :=
    Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  simp only [Op3.eval, h2]; exact Nat.mod_eq_of_lt h3

/-- **The running product is `x^k mod r`**, as numbers. -/
theorem powW_toNat (x : U256) : ∀ k, (powW x k).toNat = x.toNat ^ k % frMod
  | 0 => by simp [powW, Nat.mod_eq_of_lt frMod_pos]
  | k + 1 => by rw [powW, mulmod_r, powW_toNat x k, Nat.mod_mul_mod, Nat.pow_succ]

/-- **Power `s` as a number**: `x^s mod r`, reduced to its low 128 bits when `trunc`. -/
theorem powE_toNat (trunc : Bool) (x : U256) (s : Nat) :
    (powE trunc x s).toNat =
      if trunc then x.toNat ^ s % frMod % 2 ^ 128 else x.toNat ^ s % frMod := by
  cases trunc
  · simp [powE, powW_toNat]
  · simp only [powE, ite_true, BitVec.toNat_and, powW_toNat,
      show (BitVec.ofNat 256 mask128).toNat = 2 ^ 128 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]

end Midfall.Proofs.Algebra
