import Midfall.Reference.Exec.Trash
import MidfallSecurity.Core.Count
import MidfallSecurity.Piop.Vanishing.Gates

/-!
# Midfall.Security.Vanishing.Trash: the trash argument

## What this file is
The trash identity `Σ_i r^(k-1-i)·C_i - (1 - q)·t` (`Exec/Trash.lean:169-181`, Rust
`plonk/trash.rs:58-88`), the relation it enforces (constraints vanish where the selector is
exactly `1`), the count of bad trash challenges (`k - 1`), the converse, and the example that a
non-boolean selector row is unconstrained.

## What it is for
Chapter B, item 3.

## Where it sits
Imports `Gates`, `Core/Count`, the Reference `Exec/Trash`. Imported by `Quotient`.

## Main declarations
`trashIdentity`, `TrashHoldsOn`, `foldl_horner_eq_sum`, `exists_trash_value_iff`, `badTrash`,
`atMost_badTrash`, `exists_trash_poly`, `trash_expressions_eq`.

## How to read it
Crude skeleton: `sorry` proofs with strategy comments.

## What it does not do
No probability; no link of `t` to a commitment (layer E).
-/

set_option autoImplicit false

namespace Midfall.Security.Vanishing

open Midfall.Halo2 Polynomial

variable {F : Type} [Field F]

/-- The compressed constraint `Σ_i C (r ^ (k-1-i)) · C_i` of a trashcan (Horner, left fold). -/
noncomputable def trashCompressed (env : PolyEnv F) (τ : TrashArgument F) (r : F) : F[X] :=
  ∑ i : Fin τ.constraintExpressions.size,
    C (r ^ (τ.constraintExpressions.size - 1 - i.val)) * denotePoly env τ.constraintExpressions[i]

/-- The identity of a trashcan for challenge `r` and trash polynomial `t`. -/
noncomputable def trashIdentity (env : PolyEnv F) (τ : TrashArgument F) (r : F) (t : F[X]) :
    F[X] :=
  trashCompressed env τ r - (1 - denotePoly env τ.selector) * t

/-- The trash relation on the rows: where the selector is `1`, each constraint is `0`. -/
def TrashHoldsOn (env : PolyEnv F) (τ : TrashArgument F) (n : ℕ) : Prop :=
  ∀ i < n, (denotePoly env τ.selector).eval (env.ω ^ i) = 1 →
    ∀ c ∈ τ.constraintExpressions, (denotePoly env c).eval (env.ω ^ i) = 0

/-- **In words:** the Reference's left fold is the sum with descending powers. -/
theorem foldl_horner_eq_sum (r : F) (cs : List F) :
    cs.foldl (fun acc e => acc * r + e) 0
      = ∑ i : Fin cs.length, r ^ (cs.length - 1 - i.val) * cs.get i := by
  -- `List.reverseRecOn`, `List.foldl_append`, `Fin.sum_univ_castSucc`, `pow_succ`.
  sorry

/-- **In words:** a trash value exists iff the selector is not `1` or the compressed value is `0`. -/
theorem exists_trash_value_iff (q comp : F) :
    (∃ t : F, comp - (1 - q) * t = 0) ↔ (q = 1 → comp = 0) := by
  -- `q = 1`: the product vanishes. Otherwise `t := comp / (1 - q)`, `sub_ne_zero`, `field_simp`.
  sorry

/-- The bad trash challenges: some `t` makes the identity vanish on the rows, yet the relation
    fails. A function of `env` (fixed before `r`); `t` is chosen after `r`. -/
def badTrash (env : PolyEnv F) (τ : TrashArgument F) (n : ℕ) : Set F :=
  {r | (∃ t : F[X], ZeroOnRows env.ω n (trashIdentity env τ r t)) ∧ ¬ TrashHoldsOn env τ n}

/-- **In words:** at most `k - 1` trash challenges hide a violated selected row.
    **Hypotheses:** none (if the relation holds the set is empty). **Does not say:** that the
    relation holds. **Proof:** below. Error term `k - 1`. -/
theorem atMost_badTrash (env : PolyEnv F) (τ : TrashArgument F) (n : ℕ) :
    AtMost (badTrash env τ n) (τ.constraintExpressions.size - 1) := by
  -- At a violating row `a = ω^i` the factor `1 - q(a)` is `0`, so a bad `r` is a root of
  -- `Σ_i C_i(a) · Y^(k-1-i)`, non-zero of degree `≤ k - 1`: `atMost_sum_mul_pow` after `Fin.revPerm`.
  sorry

/-- All trashcans together: every identity vanishes for some `t`, yet some relation fails. -/
def badTrashAll (env : PolyEnv F) (cs : ConstraintSystem F) (n : ℕ) : Set F :=
  {r | (∀ τ ∈ cs.trashcans, ∃ t : F[X], ZeroOnRows env.ω n (trashIdentity env τ r t)) ∧
       ¬ ∀ τ ∈ cs.trashcans, TrashHoldsOn env τ n}

/-- The largest number of constraints of a trashcan. -/
def maxTrashLen (cs : ConstraintSystem F) : ℕ :=
  (cs.trashcans.toList.map (·.constraintExpressions.size)).foldr max 0

/-- **In words:** error `max_τ (k_τ - 1)`, not a sum: a bad `r` is bad for one violated trashcan. -/
theorem atMost_badTrashAll (env : PolyEnv F) (cs : ConstraintSystem F) (n : ℕ) :
    AtMost (badTrashAll env cs n) (maxTrashLen cs - 1) := by
  -- Pick a violated `τ`; `badTrashAll ⊆ badTrash env τ n`; `atMost_badTrash`, `AtMost.mono`.
  sorry

/-- **In words (converse):** if the relation holds on the rows, then for every `r` a trash
    polynomial of degree below `n` makes the identity vanish on the rows. -/
theorem exists_trash_poly (env : PolyEnv F) (τ : TrashArgument F) {n : ℕ}
    (hω : IsPrimitiveRoot env.ω n) (hsat : TrashHoldsOn env τ n) (r : F) :
    ∃ t : F[X], t.natDegree < n ∧ ZeroOnRows env.ω n (trashIdentity env τ r t) := by
  -- `Lagrange.interpolate` on `{ω^i}` of `comp(a) / (1 - q(a))` (`0` where `q(a) = 1`);
  -- `Lagrange.eval_interpolate_at_node`, `Lagrange.degree_interpolate_lt`, `exists_trash_value_iff`.
  sorry

/-- **In words:** with true evaluation arrays, the Reference's `Trash.expressions` returns the
    identity at `x` with the read trash value (`= .ok _`). **Hypotheses:** `hread` every selector
    and constraint is readable; `hE` the arrays. -/
theorem trash_expressions_eq {p : ℕ} [Fact (Nat.Prime p)] (env : PolyEnv (Fr p))
    (cs : ConstraintSystem (Fr p)) (τ : TrashArgument (Fr p)) (r x : Fr p) (ev : Trash.Eval (Fr p))
    (ae fe ie ch : Array (Fr p)) (hE : EvalsTrue env cs x ae fe ie ch)
    (hread : τ.selector.readable cs = true ∧ ∀ c ∈ τ.constraintExpressions, c.readable cs = true) :
    Trash.expressions ev τ r ae fe ie ch
      = .ok #[(trashCompressed env τ r).eval x
          - (1 - (denotePoly env τ.selector).eval x) * ev.trashEval] := by
  -- As `evaluate_verifierCallbacks_eq` for `Trash.evalCallbacks`; `List.foldlM` in `Except` is
  -- the pure fold; `foldl_horner_eq_sum`; `eval_finsetSum`.
  sorry

section Example

/-- `17` is prime, for the examples over `ZMod 17`. -/
local instance fact17' : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- A non-boolean selector row is unconstrained (SPEC §5.4, R/04 §2.2): selector `2`,
    constraint `5`; a trash value exists although the constraint is not `0`. -/
example : (∃ t : ZMod 17, (5 : ZMod 17) - (1 - 2) * t = 0) ∧ (5 : ZMod 17) ≠ 0 :=
  ⟨⟨12, by decide⟩, by decide⟩

end Example

end Midfall.Security.Vanishing
