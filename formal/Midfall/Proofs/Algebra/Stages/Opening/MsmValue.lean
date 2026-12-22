import Midfall.Proofs.Algebra.Meaning.Opening
import Midfall.Proofs.Algebra.Stages.Opening.FEval

/-!
# Midfall.Proofs.Algebra.Stages.Opening.MsmValue: the powers of `x4` and `v`

## Purpose
The first half of sub-block 5 of the opening section: the powers of `x4` in variables, and the value
`v` of the last opening, on field elements. Layer: algebra (SPEC §10), part 1,
group W6 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `powW_wd`, `powE_wd`: the powers that the block declares are the typed ones, cut or not.
* `vAcc_wd`, `vFin_wd`: **`v` is the typed sum `vT`.**

## Proof strategy
The words are those of `x4_sem_at` (`Meaning/Opening.lean`). Inductions with `wd_mul`, `wd_add`.

## Assumptions
None.

## Not covered
The commitment that `v` belongs to: MsmPairs.lean, MsmWrite.lean.

## References
`proofs/solidity-verifier/src/lowering/kzg/mod.rs:1551-1582`; deployed contract lines 3187–3213.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir
open Midfall.Gen (Plan)

/-! ### The values, in the field -/

/-- The product that the block keeps is the power of the challenge. -/
theorem powW_wd (x : Fr r) : ∀ k, powW (wd x) k = wd (x ^ k)
  | 0 => by rw [powW, pow_zero, wd, ZMod.val_one]
  | k + 1 => by rw [powW, powW_wd x k, wd_mul, pow_succ]

/-- **The powers that the block declares are the typed ones**, cut or not. -/
theorem powE_wd (trunc : Bool) (x : Fr r) (k : ℕ) : powE trunc (wd x) k = wd (powT trunc x k) := by
  cases trunc
  · simp [powE, powT, powW_wd]
  · rw [powE, ite_eq_left rfl, powW_wd, powT, ite_eq_left rfl, ← and_mask_wd]
    rfl

/-- `v` after the terms of the sets `0, …, k`. -/
theorem vAcc_wd (trunc : Bool) (cd : List UInt8) (q : U256) (x : Fr r) (e : ℕ → Fr r) :
    ∀ k, (∀ s ≤ k, wordFrom cd (q + BitVec.ofNat 256 (32 * s)).toNat = wd (e s)) →
      vAcc trunc cd q (wd x) k = wd ((List.range (k + 1)).map fun s => powT trunc x s * e s).sum
  | 0, h => by
      have h0 := h 0 (Nat.le_refl 0)
      rw [Nat.mul_zero, BitVec.add_zero] at h0
      simp [vAcc, h0, powT_zero]
  | k + 1, h => by
      rw [vAcc, vAcc_wd trunc cd q x e k fun s hs => h s (by omega), qW, h (k + 1) (Nat.le_refl _),
        powE_wd, wd_mul, wd_add, List.range_succ (n := k + 1), List.map_append, List.sum_append]
      simp [mul_comm]

/-- **`v` is the typed sum**: the evaluations at `x3` of the point sets and `f_eval`, each times the
    power of `x4` of its position. The evaluations are where the variable `q` says. -/
theorem vFin_wd {G : Type} (p : Plan) (rd : Reads (Fr r) G) (cd : List UInt8) (q : U256) (fe : Fr r)
    (hn : 0 < p.sets.length) (h : ∀ s < p.sets.length,
      wordFrom cd (q + BitVec.ofNat 256 (32 * s)).toNat = wd (rd.qEvals.getD s 0)) :
    vFin (cutT p) cd q (wd rd.x4) (wd fe) p.sets.length = wd (vT p rd fe) := by
  rw [vFin, vAcc_wd (cutT p) cd q rd.x4 (fun s => rd.qEvals.getD s 0) _ fun s hs => h s (by omega),
    powE_wd, wd_mul, wd_add, show p.sets.length - 1 + 1 = p.sets.length by omega, vT, mul_comm fe]

end Midfall.Proofs.Algebra.Stages
