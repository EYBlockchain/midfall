import Midfall.Proofs.Algebra.Stages.EarlyCode

/-!
# Midfall.Proofs.Algebra.Stages.Lagrange.Loops: a loop that writes consecutive words

## Purpose
The Lagrange block and its helper `batch_invert` are made of loops that write one word of a table in
each round. This file gives the two things their proofs share: the rule for a loop whose state
before each round is known, and the store after some rounds. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `writes σ reg ix f n`: the store after the words `f 0, …, f (n-1)` were written to the slots
  `reg[ix 0], …, reg[ix (n-1)]`, in this order.

## Main statements
* `forN_sem`: **a loop whose state before round `j` is `(FV j, Fσ j)`** ends in the state `n`.
  `forN_flat`: the same for a loop whose blocks declare no variable.
* `writes_at`, `writes_not`, `writes_other`, `writes_reg`: the words of `writes`.

## Proof strategy
`forN_sem` is `forIter_inv` with the invariant "the state is `(FV j, Fσ j)`". The lemmas on `writes`
are inductions on `n`.

## Assumptions
None.

## Not covered
Loops that reject or leave.

## References
`Midfall/Proofs/Algebra/Rules.lean` (`forIter_inv`, `forCursor_sem`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall.Ir Midfall.Proofs.Algebra

/-- **A loop with a known state before each round.**

    In words: `init` leads to the state `(FV 0, Fσ 0)`; from the state `j < n` the body ends
    normally with variables `Vb j`, whose outer part `Wb j` the post block turns into `FV (j + 1)`,
    and the store is then `Fσ (j + 1)`. Then the loop ends in the state `n`, less the variables of
    `init`.

    What it does not say: anything about the loop's condition. The meaning runs the annotated count
    (`Midfall/Ir/Sem.lean`). -/
theorem forN_sem {C : Ctx} {env : ExecEnv} {ω : Oracle} {n : ℕ} {init : List ACode} {c : AExpr}
    {post body : ℕ → List ACode} {V : Vars} {σ : Store} (FV Vb Wb Vp : ℕ → Vars) (Fσ : ℕ → Store)
    (hi : semL C env ω init V σ = .next (FV 0) (Fσ 0))
    (hb : ∀ j < n, semL C env ω (body j) (FV j) (Fσ j) = .next (Vb j) (Fσ (j + 1)))
    (hb' : ∀ j < n, restoreV (FV j) (Vb j) = Wb j)
    (hp : ∀ j < n, semL C env ω (post j) (Wb j) (Fσ (j + 1)) = .next (Vp j) (Fσ (j + 1)))
    (hp' : ∀ j < n, restoreV (Wb j) (Vp j) = FV (j + 1)) :
    (ACode.forN n init c post body).sem C env ω V σ = .next (restoreV V (FV n)) (Fσ n) := by
  obtain ⟨V', σ', h, hV, hσ⟩ := forIter_inv
    (iterStep (fun i W τ => blockRes W (semL C env ω (body i) W τ))
      (fun i W τ => blockRes W (semL C env ω (post i) W τ)))
    (fun j V' σ' => V' = FV j ∧ σ' = Fσ j) n 0 (fun j _ hj V' σ' h => by
      obtain ⟨rfl, rfl⟩ := h
      have hj' : j < n := by omega
      refine ⟨_, _, ?_, rfl, rfl⟩
      simp only [iterStep, hb j hj', blockRes_next, hb' j hj', hp j hj', hp' j hj']) (FV 0) (Fσ 0)
      ⟨rfl, rfl⟩
  subst hV hσ
  rw [Nat.zero_add] at h
  rw [ACode.sem, hi]
  dsimp only
  rw [h, blockRes_next]

/-- `forN_sem` for a body and a post block that declare no variable: `FV j` before round `j`, `Wb j`
    between the body and the post block, all of one length. -/
theorem forN_flat {C : Ctx} {env : ExecEnv} {ω : Oracle} {n : ℕ} {init : List ACode} {c : AExpr}
    {post body : ℕ → List ACode} {V : Vars} {σ : Store} (FV Wb : ℕ → Vars) (Fσ : ℕ → Store)
    (hl : ∀ j, (Wb j).length = (FV j).length) (hl' : ∀ j, (FV (j + 1)).length = (Wb j).length)
    (hi : semL C env ω init V σ = .next (FV 0) (Fσ 0))
    (hb : ∀ j < n, semL C env ω (body j) (FV j) (Fσ j) = .next (Wb j) (Fσ (j + 1)))
    (hp : ∀ j < n, semL C env ω (post j) (Wb j) (Fσ (j + 1)) = .next (FV (j + 1)) (Fσ (j + 1))) :
    (ACode.forN n init c post body).sem C env ω V σ = .next (restoreV V (FV n)) (Fσ n) :=
  forN_sem FV Wb Wb (fun j => FV (j + 1)) Fσ hi hb (fun j _ => restoreV_same _ _ (hl j)) hp
    fun j _ => restoreV_same _ _ (hl' j)

/-! ### Consecutive writes -/

/-- **The store after `n` writes** to the region `reg`: word `f t` to the slot `ix t`, for `t = 0`
    to `n - 1`. -/
def writes (σ : Store) (reg : RegionName) (ix : ℕ → ℕ) (f : ℕ → U256) : ℕ → Store
  | 0 => σ
  | n + 1 => (writes σ reg ix f n).set (.mem reg (ix n)) (f n)

section Writes
variable (σ : Store) (reg : RegionName) (ix : ℕ → ℕ) (f : ℕ → U256)

/-- A slot that is not written keeps its word. -/
theorem writes_not {k : Slot} : ∀ (n : ℕ), (∀ t < n, k ≠ .mem reg (ix t)) →
    writes σ reg ix f n k = σ k
  | 0, _ => rfl
  | n + 1, h => by
      show (if k = _ then _ else writes σ reg ix f n k) = _
      rw [ite_eq_right (h n (by omega)), writes_not n fun t ht => h t (by omega)]

/-- A written slot has its word, when the slots are different. -/
theorem writes_at {t : ℕ} : ∀ (n : ℕ), (∀ s < n, ∀ t < n, ix s = ix t → s = t) → t < n →
    writes σ reg ix f n (.mem reg (ix t)) = f t
  | 0, _, h => absurd h (by omega)
  | n + 1, hi, h => by
      show (if Slot.mem reg (ix t) = _ then _ else writes σ reg ix f n _) = _
      by_cases e : t = n
      · subst e; exact ite_eq_left rfl
      · rw [ite_eq_right fun h' => e (hi t h n (by omega) (Slot.mem.inj h').2),
          writes_at n (fun s hs t ht => hi s (by omega) t (by omega)) (by omega)]

/-- A slot of another region keeps its word. -/
theorem writes_reg {reg' : RegionName} (i n : ℕ) (h : reg' ≠ reg) :
    writes σ reg ix f n (.mem reg' i) = σ (.mem reg' i) :=
  writes_not σ reg ix f n fun _ _ e => h (Slot.mem.inj e).1

/-- Consecutive writes from `reg[i]` on: the slots outside keep their words. -/
theorem writes_other {i n : ℕ} {k : Slot} (h : ¬ cells reg i n k) :
    writes σ reg (fun t => i + t) f n k = σ k :=
  writes_not σ reg _ f n fun t ht e => h ⟨t, ht, e⟩

/-- Consecutive writes from `reg[i]` on: the words. -/
theorem writes_up {i n t : ℕ} (h : t < n) :
    writes σ reg (fun t => i + t) f n (.mem reg (i + t)) = f t :=
  writes_at σ reg (fun t => i + t) f n (fun s _ t _ e => by omega) h

end Writes

end Midfall.Proofs.Algebra.Stages
