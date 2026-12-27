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
`trashIdentity`, `TrashHoldsOn`, `atMost_sum_mul_pow_rev`, `foldl_horner_map_eq_sum`,
`foldl_horner_eq_sum`, `exists_trash_value_iff`, `badTrash`, `atMost_badTrash`,
`size_le_maxTrashLen`, `atMost_badTrashAll`, `exists_trash_poly`, `evaluate_evalCallbacks_eq`,
`foldlM_horner_eq_ok`, `trash_expressions_eq`.

## How to read it
Every proof is complete (2026-12-27). `exists_trash_poly` carries `0 < n` since statement change
C6 (`docs/security/statement-changes.md`).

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

/-- **A non-zero vector combined by descending powers of a challenge.**
    * In words: for `k` field elements `a 0, …, a (k-1)`, not all zero, at most `k - 1`
      challenges `y` give `∑ i, a i * y ^ (k - 1 - i) = 0`. This is the count behind the trash
      challenge (`atMost_badTrash`) and the powers of `y` (`atMost_badY`, `Quotient.lean`), both of
      which give the first entry the highest power.
    * Hypotheses: `ha`, some entry is not zero (so `k ≥ 1`).
    * Does not say: anything for other weights.
    * Proof: reverse the order of the entries (`Fin.revPerm`), which turns the descending powers
      into ascending ones, and apply Core's `atMost_sum_mul_pow`. -/
theorem atMost_sum_mul_pow_rev {k : ℕ} {a : Fin k → F} (ha : a ≠ 0) :
    AtMost {y : F | ∑ i : Fin k, a i * y ^ (k - 1 - i.val) = 0} (k - 1) := by
  -- 1. `k = 0` is excluded by `ha`. 2. With `k = m + 1`, the reversed vector is non-zero and
  -- its ascending sum is the descending sum of `a` (`Equiv.sum_comp Fin.revPerm`).
  cases k with
  | zero => exact absurd (_root_.funext fun i => Fin.elim0 i) ha
  | succ m =>
    have hb : (fun i : Fin (m + 1) => a (Fin.rev i)) ≠ 0 := by
      intro h
      apply ha
      funext i
      simpa using congrFun h (Fin.rev i)
    refine (atMost_sum_mul_pow hb).mono ?_ (by simp)
    intro y hy
    change ∑ i : Fin (m + 1), a i * y ^ (m + 1 - 1 - i.val) = 0 at hy
    change ∑ i : Fin (m + 1), a (Fin.rev i) * y ^ (i : ℕ) = 0
    rw [← Equiv.sum_comp Fin.revPerm (fun i => a i * y ^ (m + 1 - 1 - i.val))] at hy
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hy
    have hi := i.isLt
    simp only [Fin.revPerm_apply, Fin.val_rev]
    congr 2
    omega

/-- **The Horner fold of mapped values.**
    * In words: folding `acc ↦ acc * r + v e` from `0` over a list computes
      `Σ_i r ^ (len - 1 - i) · v (l_i)`: the first entry gets the highest power.
    * Hypotheses: none.
    * Does not say: anything about faults (the pure fold; `foldlM_horner_eq_ok` for `Except`).
    * Proof: below. Used by `foldl_horner_eq_sum` (with `v = id`) and `trash_expressions_eq`. -/
theorem foldl_horner_map_eq_sum {α : Type} (r : F) (v : α → F) (l : List α) :
    l.foldl (fun acc e => acc * r + v e) 0
      = ∑ i : Fin l.length, r ^ (l.length - 1 - i.val) * v (l.get i) := by
  -- Generalise the initial value `a` of the fold: `foldl a l = a * r ^ |l| + Σ …`, by induction
  -- on `l` (`List.foldl_cons`, `Fin.sum_univ_succ`: the head gets `r ^ |tail|`); then `a = 0`.
  have key : ∀ (a : F) (l : List α), l.foldl (fun acc e => acc * r + v e) a
      = a * r ^ l.length + ∑ i : Fin l.length, r ^ (l.length - 1 - i.val) * v (l.get i) := by
    intro a l
    induction l generalizing a with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons, ih]
      change _ = a * r ^ (xs.length + 1) + ∑ i : Fin (xs.length + 1),
        r ^ (xs.length + 1 - 1 - i.val) * v ((x :: xs).get i)
      rw [Fin.sum_univ_succ]
      have hs : ∑ i : Fin xs.length,
            r ^ (xs.length + 1 - 1 - (Fin.succ i).val) * v ((x :: xs).get (Fin.succ i))
          = ∑ i : Fin xs.length, r ^ (xs.length - 1 - i.val) * v (xs.get i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Fin.val_succ, show xs.length + 1 - 1 - (i.val + 1) = xs.length - 1 - i.val by omega]
        rfl
      rw [hs]
      have h0 : (x :: xs).get 0 = x := rfl
      simp only [Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel, h0]
      ring
  rw [key, zero_mul, zero_add]

/-- **In words:** the Reference's left fold is the sum with descending powers. -/
theorem foldl_horner_eq_sum (r : F) (cs : List F) :
    cs.foldl (fun acc e => acc * r + e) 0
      = ∑ i : Fin cs.length, r ^ (cs.length - 1 - i.val) * cs.get i := by
  -- `foldl_horner_map_eq_sum` with `v = id` (`List.reverseRecOn` is not needed: the general
  -- lemma inducts from the left with the initial value generalised).
  exact foldl_horner_map_eq_sum r id cs

/-- **In words:** a trash value exists iff the selector is not `1` or the compressed value is `0`. -/
theorem exists_trash_value_iff (q comp : F) :
    (∃ t : F, comp - (1 - q) * t = 0) ↔ (q = 1 → comp = 0) := by
  -- `q = 1`: the product vanishes. Otherwise `t := comp / (1 - q)`, `sub_ne_zero`, `field_simp`.
  constructor
  · rintro ⟨t, ht⟩ rfl
    simpa using ht
  · intro h
    by_cases hq : q = 1
    · exact ⟨0, by simp [h hq]⟩
    · have hq' : (1 : F) - q ≠ 0 := sub_ne_zero.2 (Ne.symm hq)
      exact ⟨comp / (1 - q), by field_simp; ring⟩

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
  -- `Σ_i C_i(a) · Y^(k-1-i)`, non-zero of degree `≤ k - 1`: `atMost_sum_mul_pow` after `Fin.revPerm`
  -- (`atMost_sum_mul_pow_rev`). The violating row does not depend on `r`. If the relation holds,
  -- the set is empty.
  by_cases hsat : TrashHoldsOn env τ n
  · exact (atMost_empty _).mono (fun r hr => hr.2 hsat) (Nat.zero_le _)
  · simp only [TrashHoldsOn, not_forall, exists_prop] at hsat
    obtain ⟨i, hi, hq, c, hc, hne⟩ := hsat
    -- The values of the constraints at the violating row: not all zero.
    let a : Fin τ.constraintExpressions.size → F :=
      fun j => (denotePoly env τ.constraintExpressions[j]).eval (env.ω ^ i)
    have ha : a ≠ 0 := by
      obtain ⟨j, hj, rfl⟩ := Array.mem_iff_getElem.1 hc
      intro h0
      exact hne (by simpa [a] using congrFun h0 ⟨j, hj⟩)
    refine (atMost_sum_mul_pow_rev ha).mono ?_ le_rfl
    rintro r ⟨⟨t, ht⟩, -⟩
    have h := ht i hi
    simp only [trashIdentity, trashCompressed, eval_sub, eval_mul, eval_finsetSum, eval_C, eval_one,
      hq, sub_self, zero_mul, sub_zero] at h
    exact Eq.trans (Finset.sum_congr rfl fun j _ => mul_comm _ _) h

/-- All trashcans together: every identity vanishes for some `t`, yet some relation fails. -/
def badTrashAll (env : PolyEnv F) (cs : ConstraintSystem F) (n : ℕ) : Set F :=
  {r | (∀ τ ∈ cs.trashcans, ∃ t : F[X], ZeroOnRows env.ω n (trashIdentity env τ r t)) ∧
       ¬ ∀ τ ∈ cs.trashcans, TrashHoldsOn env τ n}

/-- The largest number of constraints of a trashcan. -/
def maxTrashLen (cs : ConstraintSystem F) : ℕ :=
  (cs.trashcans.toList.map (·.constraintExpressions.size)).foldr max 0

/-- **A trashcan has at most `maxTrashLen` constraints.**
    * In words: the number of constraints of any trashcan of `cs` is at most the largest one.
    * Hypotheses: `hτ`, the trashcan is one of `cs`.
    * Does not say: that the maximum is attained.
    * Proof: a member of a list is at most its `foldr max 0` (induction on the list). Used by
      `atMost_badTrashAll`. -/
theorem size_le_maxTrashLen {cs : ConstraintSystem F} {τ : TrashArgument F}
    (hτ : τ ∈ cs.trashcans) : τ.constraintExpressions.size ≤ maxTrashLen cs := by
  -- Every member of a list of naturals is at most its `foldr max 0`.
  have key : ∀ (l : List ℕ), ∀ x ∈ l, x ≤ l.foldr max 0 := by
    intro l
    induction l with
    | nil => simp
    | cons y ys ih =>
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_max_left _ _
      · exact (ih x hx).trans (le_max_right _ _)
  exact key _ _ (List.mem_map.2 ⟨τ, by simpa using hτ, rfl⟩)

/-- **In words:** error `max_τ (k_τ - 1)`, not a sum: a bad `r` is bad for one violated trashcan. -/
theorem atMost_badTrashAll (env : PolyEnv F) (cs : ConstraintSystem F) (n : ℕ) :
    AtMost (badTrashAll env cs n) (maxTrashLen cs - 1) := by
  -- Pick a violated `τ` (it does not depend on `r`); `badTrashAll ⊆ badTrash env τ n`;
  -- `atMost_badTrash`, `AtMost.mono`, `size_le_maxTrashLen`. If none is violated, the set is empty.
  by_cases hall : ∀ τ ∈ cs.trashcans, TrashHoldsOn env τ n
  · exact (atMost_empty _).mono (fun r hr => hr.2 hall) (Nat.zero_le _)
  · simp only [not_forall, exists_prop] at hall
    obtain ⟨τ, hτ, hbad⟩ := hall
    refine (atMost_badTrash env τ n).mono ?_ (Nat.sub_le_sub_right (size_le_maxTrashLen hτ) 1)
    rintro r ⟨hex, -⟩
    exact ⟨hex τ hτ, hbad⟩

/-- **In words (converse):** if the relation holds on the rows, then for every `r` a trash
    polynomial of degree below `n` makes the identity vanish on the rows.
    **Hypotheses:** `hω`, the rows are the `n` distinct points `ω ^ i`; `hn`, there is a row
    (statement change C6, `docs/security/statement-changes.md`: with `n = 0` no polynomial has
    degree `< 0`, and an element of infinite order is a primitive `0`-th root); `hsat`, the trash
    relation holds on the rows.
    **Does not say:** that `t` is the trash polynomial an honest prover commits to.
    **Proof:** below (Lagrange interpolation). -/
theorem exists_trash_poly (env : PolyEnv F) (τ : TrashArgument F) {n : ℕ}
    (hω : IsPrimitiveRoot env.ω n) (hn : 0 < n) (hsat : TrashHoldsOn env τ n) (r : F) :
    ∃ t : F[X], t.natDegree < n ∧ ZeroOnRows env.ω n (trashIdentity env τ r t) := by
  -- 1. The rows `ω ^ i`, `i < n`, are distinct (`hω.pow_inj`).
  -- 2. `t` := `Lagrange.interpolate` on `{ω^i}` of `comp(a) / (1 - q(a))` (`0` where `q(a) = 1`):
  --    degree `< n` (`Lagrange.degree_interpolate_lt`; `hn` covers `t = 0`), and it takes those
  --    values on the rows (`Lagrange.eval_interpolate_at_node`).
  -- 3. At row `a`: if `q(a) = 1`, every constraint vanishes (`hsat`), so `comp(a) = 0` and the
  --    identity is `0 - 0 · t(a)`; otherwise `(1 - q(a)) · comp(a) / (1 - q(a)) = comp(a)`
  --    (as in `exists_trash_value_iff`).
  classical
  -- Step 1.
  have hinj : Set.InjOn (fun i : ℕ => env.ω ^ i) ↑(Finset.range n) := fun i hi j hj h =>
    hω.pow_inj (Finset.mem_range.1 (Finset.mem_coe.1 hi))
      (Finset.mem_range.1 (Finset.mem_coe.1 hj)) h
  -- Step 2.
  let vals : ℕ → F := fun i => (trashCompressed env τ r).eval (env.ω ^ i) /
    (1 - (denotePoly env τ.selector).eval (env.ω ^ i))
  obtain ⟨t, htdeg, htval⟩ : ∃ t : F[X], t.degree < n ∧ ∀ i < n, t.eval (env.ω ^ i) = vals i :=
    ⟨Lagrange.interpolate (Finset.range n) (fun i => env.ω ^ i) vals,
      by simpa using Lagrange.degree_interpolate_lt vals hinj,
      fun i hi => Lagrange.eval_interpolate_at_node vals hinj (Finset.mem_range.2 hi)⟩
  refine ⟨t, ?_, ?_⟩
  · by_cases ht : t = 0
    · rw [ht, natDegree_zero]
      exact hn
    · exact (natDegree_lt_iff_degree_lt ht).2 htdeg
  -- Step 3.
  · intro i hi
    simp only [trashIdentity, eval_sub, eval_mul, eval_one, htval i hi, vals]
    by_cases hq : (denotePoly env τ.selector).eval (env.ω ^ i) = 1
    · have hc : (trashCompressed env τ r).eval (env.ω ^ i) = 0 := by
        simp only [trashCompressed, eval_finsetSum, eval_mul, eval_C]
        exact Finset.sum_eq_zero fun j _ => by
          rw [hsat i hi hq τ.constraintExpressions[j] (by simp), mul_zero]
      rw [hq, hc]
      ring
    · have hq' : (1 : F) - (denotePoly env τ.selector).eval (env.ω ^ i) ≠ 0 :=
        sub_ne_zero.2 (Ne.symm hq)
      field_simp
      ring

/-- **A trash query that names the key's query reads the true value.**
    * In words: as `queryEvalsAt_eq_of_namesQuery` (`Gates.lean`), for the trash argument's own
      reading `Trash.indexQuery` (same meaning, other panic site).
    * Hypotheses: `hE`, the array is true position by position; `h`, the index names the query.
    * Does not say: anything about an index that does not name its query.
    * Proof: case on `idx` and on `qs[i]?`. Used by `evaluate_evalCallbacks_eq`. -/
theorem indexQuery_eq_of_namesQuery {p : ℕ} [Fact (Nat.Prime p)] {qs : Array (Column × Rotation)}
    {evals : Array (Fr p)} {idx : Option ℕ} {col : ℕ} {rot : Rotation} (site : String)
    (g : ℕ → ℤ → Fr p)
    (hE : ∀ (i : ℕ) (q : Column × Rotation), qs[i]? = some q →
      evals[i]? = some (g q.1.index q.2.int))
    (h : Midfall.Spec.namesQuery qs idx col rot = true) :
    Trash.indexQuery evals idx site = .ok (g col rot.int) := by
  -- Case on the index and on the key's query at that position.
  cases idx with
  | none => simp [Midfall.Spec.namesQuery] at h
  | some i =>
    unfold Midfall.Spec.namesQuery at h
    cases hq : qs[i]? with
    | none => simp [hq] at h
    | some q =>
      simp only [hq, Bool.and_eq_true, beq_iff_eq] at h
      simp [Trash.indexQuery, Trash.atIndex, hE i q hq, h.1, h.2, bind, Except.bind]

/-- **The trash argument evaluates a readable expression to its denotation at `x`.**
    * In words: as `evaluate_verifierCallbacks_eq` (`Gates.lean`), for the trash argument's
      callbacks `Trash.evalCallbacks` (`trash.rs:67-80`): with true evaluation arrays, a readable
      expression evaluates, with no fault, to the value at `x` of its denoted polynomial.
    * Hypotheses: `hE`, the arrays; `hread`, the expression is readable (H2).
    * Does not say: anything about an unreadable expression.
    * Proof: induction on `e`, as `evaluate_verifierCallbacks_eq`; the callbacks are written in
      `do` notation, which reduces on `.ok` values. Used by `trash_expressions_eq`. -/
theorem evaluate_evalCallbacks_eq {p : ℕ} [Fact (Nat.Prime p)] (env : PolyEnv (Fr p))
    (cs : ConstraintSystem (Fr p)) (x : Fr p) (ae fe ie ch : Array (Fr p))
    (hE : EvalsTrue env cs x ae fe ie ch) (e : Expression (Fr p)) (hread : e.readable cs = true) :
    Expression.evaluate (Trash.evalCallbacks ae fe ie ch) e = .ok ((denotePoly env e).eval x) := by
  -- Induction on `e`; leaves by `indexQuery_eq_of_namesQuery` and `hE.chal`, inner nodes by the
  -- induction hypotheses.
  induction e with
  | constant c => simp [Expression.evaluate, Trash.evalCallbacks, denotePoly]
  | selector s => simp [Expression.readable] at hread
  | fixed q =>
      simp only [Expression.readable] at hread
      simp only [Expression.evaluate, Trash.evalCallbacks, denotePoly, eval_comp, eval_mul,
        eval_C, eval_X]
      exact indexQuery_eq_of_namesQuery _ (fun c ρ => (env.fixed c).eval (env.ω ^ ρ * x))
        hE.fixed hread
  | advice q =>
      simp only [Expression.readable] at hread
      simp only [Expression.evaluate, Trash.evalCallbacks, denotePoly, eval_comp, eval_mul,
        eval_C, eval_X]
      exact indexQuery_eq_of_namesQuery _ (fun c ρ => (env.advice c).eval (env.ω ^ ρ * x))
        hE.advice hread
  | «instance» q =>
      simp only [Expression.readable] at hread
      simp only [Expression.evaluate, Trash.evalCallbacks, denotePoly, eval_comp, eval_mul,
        eval_C, eval_X]
      exact indexQuery_eq_of_namesQuery _ (fun c ρ => (env.inst c).eval (env.ω ^ ρ * x))
        hE.inst hread
  | challenge c =>
      simp only [Expression.readable, decide_eq_true_eq] at hread
      simp [Expression.evaluate, Trash.evalCallbacks, Trash.atIndex, denotePoly, hE.chal _ hread]
  | negated a ih =>
      simp only [Expression.readable] at hread
      rw [Expression.evaluate, ih hread]
      simp [Trash.evalCallbacks, denotePoly, bind, Except.bind, pure, Except.pure]
  | sum a b iha ihb =>
      simp only [Expression.readable, Bool.and_eq_true] at hread
      rw [Expression.evaluate, iha hread.1, ihb hread.2]
      simp [Trash.evalCallbacks, denotePoly, bind, Except.bind, pure, Except.pure]
  | product a b iha ihb =>
      simp only [Expression.readable, Bool.and_eq_true] at hread
      rw [Expression.evaluate, iha hread.1, ihb hread.2]
      simp [Trash.evalCallbacks, denotePoly, bind, Except.bind, pure, Except.pure]
  | scaled a c ih =>
      simp only [Expression.readable] at hread
      rw [Expression.evaluate, ih hread]
      simp [Trash.evalCallbacks, denotePoly, bind, Except.bind, pure, Except.pure]

/-- **The monadic Horner fold with no fault is the pure fold.**
    * In words: if every element's evaluation `g e` succeeds with value `v e`, the `Except` fold
      `acc ↦ acc * r + (← g e)` succeeds with the pure fold of `acc ↦ acc * r + v e`.
    * Hypotheses: `hg`, every evaluation succeeds.
    * Does not say: which fault is raised otherwise.
    * Proof: induction on the list, the initial value generalised (`List.foldlM_cons`; a bind on
      `.ok` reduces). Used by `trash_expressions_eq`. -/
theorem foldlM_horner_eq_ok {α : Type} (r : F) (g : α → Except Fault F) (v : α → F)
    (l : List α) (hg : ∀ e ∈ l, g e = .ok (v e)) (a : F) :
    (l.foldlM (init := a) fun acc e => do pure (acc * r + (← g e)))
      = .ok (l.foldl (fun acc e => acc * r + v e) a) := by
  -- Induction on `l`, generalising the accumulator.
  induction l generalizing a with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.foldlM_cons, hg y (by simp), List.foldl_cons]
    exact ih (fun e he => hg e (by simp [he])) _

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
  -- As `evaluate_verifierCallbacks_eq` for `Trash.evalCallbacks` (`evaluate_evalCallbacks_eq`);
  -- `List.foldlM` in `Except` is the pure fold (`foldlM_horner_eq_ok`); the pure fold is the sum
  -- with descending powers (`foldl_horner_map_eq_sum`); `eval_finsetSum` on `trashCompressed`.
  have hsel := evaluate_evalCallbacks_eq env cs x ae fe ie ch hE τ.selector hread.1
  have hcs : ∀ c ∈ τ.constraintExpressions.toList,
      Expression.evaluate (Trash.evalCallbacks ae fe ie ch) c = .ok ((denotePoly env c).eval x) :=
    fun c hc => evaluate_evalCallbacks_eq env cs x ae fe ie ch hE c (hread.2 c (by simpa using hc))
  unfold Trash.expressions
  simp only []
  rw [foldlM_horner_eq_ok r _ (fun c => (denotePoly env c).eval x) _ hcs 0]
  simp only [hsel, bind, Except.bind, pure, Except.pure, foldl_horner_map_eq_sum]
  simp only [trashCompressed, eval_finsetSum, eval_mul, eval_C]
  rfl

section Example

/-- `17` is prime, for the examples over `ZMod 17`. -/
local instance fact17' : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- A non-boolean selector row is unconstrained (SPEC §5.4, R/04 §2.2): selector `2`,
    constraint `5`; a trash value exists although the constraint is not `0`. -/
example : (∃ t : ZMod 17, (5 : ZMod 17) - (1 - 2) * t = 0) ∧ (5 : ZMod 17) ≠ 0 :=
  ⟨⟨12, by decide⟩, by decide⟩

end Example

end Midfall.Security.Vanishing
