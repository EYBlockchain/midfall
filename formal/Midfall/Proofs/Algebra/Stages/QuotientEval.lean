import Midfall.Proofs.Algebra.Stages.QuotientFamilies
import Midfall.Proofs.Quotient.Lines

/-!
# Midfall.Proofs.Algebra.Stages.QuotientEval: an expression that was lowered has a value

## Purpose
The typed quotient block takes the value of an expression with `exprT`, which is 0 where the
Reference's evaluator fails. This file proves that the evaluator does not fail on the expressions of
a planned key, for the three families that evaluate expressions (gates, lookups, trash arguments),
and gives the trash arguments' identities as a closed form. No machine words. Layer: algebra
(SPEC §10).

## Main definitions
* `Sized`: the lists of values have one entry for each query and each challenge of the key.

## Main statements
* `evaluate_ok`: an expression that the generator lowered has the value `exprT`, with the closures
  of the gates, of the lookups and of the trash arguments.
* `sized`: the values of the typed proof have the sizes of the key.
* `trash_lowered`: the planner lowered every expression of the trash arguments.
* `trash_ok`, `trashIds_eq`: the Reference's trash identities are `trashVal`.

## Proof strategy
Induction on the expression, along `lowerN` (`lower` is `lowerN` with the columns forgotten):
`lowerN` refuses a virtual selector and a query whose number is not one of the key's list, so
every number is in range.

## Assumptions
None.

## Not covered
The values themselves: that memory has them is `evalWords_of_quotIn`
(`Stages/Quotient/GatesWords.lean`).

## References
`proofs/src/plonk/mod.rs:524-551`, `plonk/logup.rs:416-434`, `plonk/trash.rs:58-89`;
`Midfall/Proofs/Quotient/Lower.lean` (`lowerN_correct`, the same induction with a memory).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Gen (Plan)
open Midfall.Ir.Qvm (PermPlan LookupPlan QTrash)
open Midfall.Gen.Quotient hiding gateIds
open Midfall.Proofs.Algebra Midfall.Proofs.Quotient

/-- **The lists of values have the sizes of the key**: one value for each query of each kind, and
    one for each challenge that the layout `L` has an address for. -/
structure Sized (cs : ConstraintSystem (Fr r)) (L : QLayout) (a : IdIn (Fr r)) : Prop where
  /-- The advice queries. -/
  advice : a.advice.size = cs.adviceQueries.size
  /-- The fixed queries. -/
  fixed : a.fixed.size = cs.fixedQueries.size
  /-- The instance queries. -/
  inst : a.inst.size = cs.instanceQueries.size
  /-- The challenges. -/
  chal : ∀ j, (L.challenge j).isSome → j < a.chal.size

/-- A query with a number in range has its value, in the lookups' closures. -/
private theorem logup_query {xs : Array (Fr r)} {idx : Option Nat} {i : Nat} {v : Fr r}
    (hi : idx = some i) (h : xs[i]? = some v) (s : String) : Logup.indexQuery xs idx s = .ok v := by
  subst hi
  change Logup.atIndex xs i s = _
  simp [Logup.atIndex, h]

/-- And in the trash arguments' closures. -/
private theorem trash_query {xs : Array (Fr r)} {idx : Option Nat} {i : Nat} {v : Fr r}
    (hi : idx = some i) (h : xs[i]? = some v) (s : String) : Trash.indexQuery xs idx s = .ok v := by
  subst hi
  change Trash.atIndex xs i s = _
  simp [Trash.atIndex, h]

/-- **An expression that the generator lowered has a value.**

    In words: let `lower` succeed on the expression `e`, and let the lists of values have the sizes
    of the key. Then the Reference's evaluator succeeds on `e` with the closures of the gates
    (`plonk/mod.rs:530-541`), of the lookups (`logup.rs:416-434`) and of the trash arguments
    (`trash.rs:67-80`), and all three give the same value, `exprT`.

    The three sets of closures differ in the line that a panic names; no closure panics here.

    What it does not say: which values the lists have.

    Used by `trashIds_eq`, and by the comparison with the Reference (`partiallyVia_ok`,
    `Stages/QuotientV/Identities.lean`). -/
theorem evaluate_ok {cs : ConstraintSystem (Fr r)} {L : QLayout} {e : Expression (Fr r)}
    {t : QExpr (Fr r)} (h : lower cs L e = .ok t) {a : IdIn (Fr r)} (hs : Sized cs L a) :
    Expression.evaluate (Expression.verifierCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e) ∧
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e) ∧
      Expression.evaluate (Trash.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e) := by
  -- Strategy: some value is enough, because `exprT` is the first evaluation; induction along
  -- `lowerN`.
  replace h := lower_eq_ok.1 h
  obtain ⟨n, h, -⟩ := h
  suffices hv : ∃ v,
      Expression.evaluate (Expression.verifierCallbacks a.advice a.fixed a.inst a.chal) e = .ok v ∧
      Expression.evaluate (Logup.evalCallbacks a.advice a.fixed a.inst a.chal) e = .ok v ∧
      Expression.evaluate (Trash.evalCallbacks a.advice a.fixed a.inst a.chal) e = .ok v by
    obtain ⟨v, h1, h2, h3⟩ := hv
    have : exprT a e = v := by rw [exprT, h1]; rfl
    exact this ▸ ⟨h1, h2, h3⟩
  -- a query's number is in range
  have hq : ∀ {qs : Array (Column × Rotation)} {xs : Array (Fr r)} {idx : Option Nat} {col : Nat}
      {rot : Rotation}, isQuery qs idx col rot = true → xs.size = qs.size →
      ∃ i v, idx = some i ∧ xs[i]? = some v := by
    intro qs xs idx col rot h h'
    obtain ⟨i, q, h1, h2, -⟩ := isQuery_spec h
    have hi : i < xs.size := h' ▸ (Array.getElem?_eq_some_iff.1 h2).1
    exact ⟨i, xs[i], h1, Array.getElem?_eq_getElem hi⟩
  induction e generalizing n with
  | constant c => exact ⟨c, rfl, rfl, rfl⟩
  | selector s => cases h
  | fixed q =>
    obtain ⟨h1, -⟩ := queryN_spec h
    obtain ⟨i, v, hi, hv⟩ := hq h1 hs.fixed
    exact ⟨v, by simp [Expression.evaluate, Expression.verifierCallbacks, queryEvalsAt, hi, hv],
      logup_query hi hv _, trash_query hi hv _⟩
  | advice q =>
    obtain ⟨h1, -⟩ := queryN_spec h
    obtain ⟨i, v, hi, hv⟩ := hq h1 hs.advice
    exact ⟨v, by simp [Expression.evaluate, Expression.verifierCallbacks, queryEvalsAt, hi, hv],
      logup_query hi hv _, trash_query hi hv _⟩
  | «instance» q =>
    obtain ⟨h1, -⟩ := queryN_spec h
    obtain ⟨i, v, hi, hv⟩ := hq h1 hs.inst
    exact ⟨v, by simp [Expression.evaluate, Expression.verifierCallbacks, queryEvalsAt, hi, hv],
      logup_query hi hv _, trash_query hi hv _⟩
  | challenge c =>
    have h1 : (L.challenge c.index).isSome := by
      have hw := (queryN_spec h).2
      simp only [evalWord] at hw
      cases ha : L.challenge c.index with
      | none => rw [ha] at hw; simp at hw
      | some a => rfl
    have hi := hs.chal c.index h1
    have hv : a.chal[c.index]? = some a.chal[c.index] := Array.getElem?_eq_getElem hi
    exact ⟨a.chal[c.index], by simp [Expression.evaluate, Expression.verifierCallbacks, hv],
      by simp [Expression.evaluate, Logup.evalCallbacks, Logup.atIndex, hv],
      by simp [Expression.evaluate, Trash.evalCallbacks, Trash.atIndex, hv]⟩
  | negated e ih =>
    obtain ⟨x, h1, -⟩ := bind_ok h
    obtain ⟨v, e1, e2, e3⟩ := ih _ h1
    exact ⟨-v, by simp only [Expression.evaluate, e1]; rfl,
      by simp only [Expression.evaluate, e2]; rfl, by simp only [Expression.evaluate, e3]; rfl⟩
  | sum e f ihe ihf =>
    obtain ⟨x, h1, h⟩ := bind_ok h
    obtain ⟨z, h2, -⟩ := bind_ok h
    obtain ⟨v, e1, e2, e3⟩ := ihe _ h1
    obtain ⟨w, f1, f2, f3⟩ := ihf _ h2
    exact ⟨v + w, by simp only [Expression.evaluate, e1, f1]; rfl,
      by simp only [Expression.evaluate, e2, f2]; rfl,
      by simp only [Expression.evaluate, e3, f3]; rfl⟩
  | product e f ihe ihf =>
    obtain ⟨x, h1, h⟩ := bind_ok h
    obtain ⟨z, h2, -⟩ := bind_ok h
    obtain ⟨v, e1, e2, e3⟩ := ihe _ h1
    obtain ⟨w, f1, f2, f3⟩ := ihf _ h2
    exact ⟨v * w, by simp only [Expression.evaluate, e1, f1]; rfl,
      by simp only [Expression.evaluate, e2, f2]; rfl,
      by simp only [Expression.evaluate, e3, f3]; rfl⟩
  | scaled e c ih =>
    obtain ⟨x, h1, -⟩ := bind_ok h
    obtain ⟨v, e1, e2, e3⟩ := ih _ h1
    exact ⟨v * c, by simp only [Expression.evaluate, e1]; rfl,
      by simp only [Expression.evaluate, e2]; rfl, by simp only [Expression.evaluate, e3]; rfl⟩

/-- **The Reference's trash identity**, with the closed form `trashVal` (`trash.rs:58-89`).

    In words: when every expression of the argument has the value `exprT`, the Reference's function
    succeeds and returns one identity: the constraints compressed by the trash challenge, minus the
    evaluation where the selector is not 1. -/
theorem trash_ok {a : IdIn (Fr r)} {ev : Trash.Eval (Fr r)} {t : TrashArgument (Fr r)}
    (hv : ∀ e, e = t.selector ∨ e ∈ t.constraintExpressions →
      Expression.evaluate (Trash.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e)) :
    Trash.expressions ev t a.tau a.advice a.fixed a.inst a.chal =
      .ok #[trashVal a ev.trashEval t] := by
  have hf : ∀ (l : List (Expression (Fr r))) (c : Fr r), (∀ e ∈ l,
      Expression.evaluate (Trash.evalCallbacks a.advice a.fixed a.inst a.chal) e =
        .ok (exprT a e)) →
      (l.foldlM (init := c) fun acc e => do
        pure (acc * a.tau + (← Expression.evaluate
          (Trash.evalCallbacks a.advice a.fixed a.inst a.chal) e))) =
      Except.ok (ε := Fault) (l.foldl (fun s e => s * a.tau + exprT a e) c) := by
    intro l
    induction l with
    | nil => intro c _; rfl
    | cons e l ih =>
      intro c h
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
      rw [List.foldlM_cons, h1]
      exact ih _ h2
  unfold Trash.expressions
  dsimp only
  rw [hf _ 0 fun e he => hv e (.inr (by simpa using he)), hv _ (.inl rfl)]
  rfl

/-- An expression that was lowered for generated code was lowered. -/
theorem lift_ok {cs : ConstraintSystem (Fr r)} {L : QLayout} {e : Expression (Fr r)}
    {n : Midfall.Ir.Qvm.NExpr} (h : liftQ (lowerN cs L e) = .ok n) :
    ∃ x, lower cs L e = .ok x := by
  unfold liftQ Except.mapError at h
  split at h <;> cases h
  exact ⟨_, lower_of_lowerN (by assumption)⟩

section Planned
variable {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {pp : PermPlan}
  {ls : List LookupPlan} {ts : List QTrash} (S : QCommon p vk pp ls ts) (rd : Reads (Fr r) G)
  (lg : Lagr (Fr r))
include S

/-- The plan's lists are those of the typed key: the challenges, the number of trash arguments. -/
theorem QCommon.protocol_eq : ∃ (vk' : VerifyingKey (Fr r) Bytes) (F : Features),
    vk'.cs = vk.cs ∧ p.protocol = .ofKey vk' F := by
  obtain ⟨I, z, h⟩ := S.plan
  have hc : I.vk.cs = vk.cs := by rw [← plan_input h, S.cs]
  obtain ⟨P, S', h1, -, rfl⟩ := plan_eq h
  obtain ⟨-, -, h1⟩ := bind_ok h1
  obtain ⟨-, -, h1⟩ := bind_ok h1
  dsimp only at h1
  split at h1
  · cases h1
  · cases h1; exact ⟨I.vk, _, hc, rfl⟩

/-- **The values of the typed proof have the sizes of the key.** -/
theorem sized : Sized vk.cs p.qWords.toQLayout (idInOf p.protocol vk rd lg) := by
  refine ⟨by simp [idInOf], by simp [idInOf], by simp [idInOf], fun j hj => ?_⟩
  obtain ⟨vk', F, hc, hP⟩ := S.protocol_eq
  have h1 : (p.protocol.challengePhases.flatten.idxOf? j).isSome := by
    have : (p.qWords.toQLayout.challenge j).isSome =
      (p.protocol.challengePhases.flatten.idxOf? j).isSome := by
      simp [Plan.qWords, Plan.qLayout]
    rwa [← this]
  have h2 : j ∈ p.protocol.challengePhases.flatten := by simpa using h1
  rw [hP] at h2
  simp only [Midfall.Gen.ProtocolPlan.ofKey, List.mem_flatten, List.mem_map] at h2
  obtain ⟨_, ⟨ph, -, rfl⟩, h2⟩ := h2
  have h3 : j < vk'.cs.numChallenges := by
    simpa using (List.mem_filter.1 h2).1
  simpa [idInOf, ← hc] using h3

omit rd lg in
/-- **Every expression of a trash argument was lowered**: its selector, its constraints; because the
    planner lowered them (`trashTerms`), or it would have failed. With `evaluate_ok` each has a
    value. Used by `trashIds_eq`, and by the comparison with the Reference (`partiallyVia_ok`),
    which needs the success of the evaluation and not only the value. -/
theorem trash_lowered : ∀ t ∈ vk.cs.trashcans.toList,
    ∀ e, e = t.selector ∨ e ∈ t.constraintExpressions →
      ∃ x, lower vk.cs p.qWords.toQLayout e = .ok x := by
  have ht := S.trash
  unfold trashTerms at ht
  dsimp only at ht
  split at ht
  · cases ht
  next hlen =>
  intro t hm e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
  have hi2 : i < p.qWords.trash.length := (not_not.1 hlen).symm ▸ hi
  have hz : (vk.cs.trashcans.toList[i], p.qWords.trash[i]) ∈
      vk.cs.trashcans.toList.zip p.qWords.trash :=
    List.mem_of_getElem? (i := i) (List.getElem?_zip_eq_some.2
      ⟨List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi2⟩)
  obtain ⟨w, -, h1⟩ := forall₂_mem (mapM_ok ht).flip _ hz
  obtain ⟨es, h2, h1⟩ := bind_ok h1
  obtain ⟨s, h3, -⟩ := bind_ok h1
  rcases he with rfl | he
  · exact lift_ok h3
  · obtain ⟨n, -, h4⟩ := forall₂_mem (mapM_ok h2).flip e (Array.mem_toList_iff.2 he)
    exact lift_ok h4

/-- **The Reference's trash identities are the closed form.**

    In words: for a planned key there is one evaluation for each trash argument, and the identities
    that the Reference computes from them are `trashVal`, in order. Used by `trashBody_folds` and
    `counts_eq`. -/
theorem trashIds_eq :
    (idInOf p.protocol vk rd lg).trash.size = vk.cs.trashcans.size ∧
      trashIds (idInOf p.protocol vk rd lg) vk.cs =
        ((idInOf p.protocol vk rd lg).trash.toList.zip vk.cs.trashcans.toList).map fun t =>
          trashVal (idInOf p.protocol vk rd lg) t.1.trashEval t.2 := by
  obtain ⟨vk', F, hc, hP⟩ := S.protocol_eq
  refine ⟨by simp [idInOf, hP, Midfall.Gen.ProtocolPlan.ofKey, hc], ?_⟩
  have hs := sized S rd lg
  generalize idInOf p.protocol vk rd lg = a at hs ⊢
  rw [trashIds, ← List.flatMap_singleton' (List.map _ _), List.flatMap_map]
  refine List.flatMap_congr fun t ht => ?_
  rw [trash_ok fun e he => ?_]
  · rfl
  · obtain ⟨x, hx⟩ := trash_lowered S t.2 (List.of_mem_zip ht).2 e he
    exact (evaluate_ok hx hs).2.2

end Planned

end Midfall.Proofs.Algebra.Stages
