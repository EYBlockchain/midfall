import Midfall.Proofs.Quotient.Lower
import Midfall.Reference.Exec.Verifier

/-!
# Midfall.Proofs.Quotient.Selector: the Reference verifier evaluates simple selectors to 1

## Purpose
`lower` replaces a query of a simple selector by the constant 1. This is right because the Reference
verifier does not read an evaluation for it and puts 1 in its place. The hypothesis
`EvalWords.simple` says so; this file proves it from the verifier's own code, for every proof, so
that it is not an assumption about the contract. Layer: algebra (SPEC §3).

## Main definitions
None.

## Main statements
* `readFixedEvals_simple`: when the fixed evaluations were read, the entry of every query of a
  simple selector's column is 1.

## Proof strategy
The verifier walks the fixed queries in order and inserts 1 at the query's number. An insertion at
number `k` does not move the entries before `k`, and later insertions are at larger numbers, so an
inserted 1 stays where it is. Induction on the queries not yet walked.

## Assumptions
None.

## References
`proofs/src/plonk/verifier.rs:395-412`; `Midfall/Reference/Exec/Verifier.lean` (`readFixedEvals`).
-/
set_option autoImplicit false

namespace Midfall.Proofs.Quotient
open Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)]

/-- A computation in `TranscriptM` that ends well: its first step does, and so does the rest. -/
theorem tbind_ok {α β : Type} {x : TranscriptM α} {f : α → TranscriptM β} {t : Transcript}
    {r : β × Transcript} (h : (x >>= f) t = .ok r) :
    ∃ a t1, x t = .ok (a, t1) ∧ f a t1 = .ok r := by
  obtain ⟨⟨a, t1⟩, h1, h2⟩ := bind_ok (x := x t) (f := fun q => f q.1 q.2) h
  exact ⟨a, t1, h1, h2⟩

/-- **The walk over the queries from number `k` on**: it keeps the entries before `k`, and puts 1 at
    the number of every query that `P` selects. -/
theorem insertOnes (P : Column × Rotation → Bool) (site : String) :
    ∀ (qs : List (Column × Rotation)) (k : Nat) (acc out : List (Fr p)) (t t' : Transcript),
      ((List.zip (List.range' k qs.length) qs).foldlM (init := acc) fun acc step =>
        if P step.2 then StateT.lift (Verifier.listInsertAt acc step.1 1 site)
        else (pure acc : TranscriptM (List (Fr p)))) t = .ok (out, t') →
      (∀ i, i < k → out[i]? = acc[i]?) ∧
      ∀ j q, qs[j]? = some q → P q = true → out[k + j]? = some 1 := by
  -- Strategy: induction on the queries; one step keeps the entries before `k` and, when it
  -- inserts, has 1 at `k`, which the rest of the walk keeps because it starts at `k + 1`.
  intro qs
  induction qs with
  | nil =>
      intro k acc out t t' h
      cases h
      exact ⟨fun _ _ => rfl, fun j q hq => by simp at hq⟩
  | cons q qs ih =>
      intro k acc out t t' h
      rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.foldlM_cons] at h
      obtain ⟨acc1, t1, h1, h2⟩ := tbind_ok h
      obtain ⟨keep, ones⟩ := ih (k + 1) acc1 out t1 t' h2
      have step : (∀ i, i < k → acc1[i]? = acc[i]?) ∧ (P q = true → acc1[k]? = some 1) := by
        dsimp only at h1
        split at h1
        · unfold Verifier.listInsertAt at h1
          split at h1
          · cases h1
          · next hk =>
            cases h1
            have hl : (acc.take k).length = k := by simp; omega
            refine ⟨fun i hi => ?_, fun _ => ?_⟩
            · rw [List.append_assoc, List.getElem?_append_left (by omega),
                List.getElem?_take_of_lt hi]
            · rw [List.append_assoc, List.getElem?_append_right (by omega), hl]; simp
        · next hP => cases h1; exact ⟨fun _ _ => rfl, fun h => absurd h hP⟩
      refine ⟨fun i hi => (keep i (by omega)).trans (step.1 i hi), fun j x hx hPx => ?_⟩
      cases j with
      | zero => cases hx; exact (keep k (by omega)).trans (step.2 hPx)
      | succ j => rw [← ones j x hx hPx]; congr 1; omega

/-- **A simple selector's evaluation is 1.**

    In words: when the Reference verifier has read the fixed evaluations of a key `cs` from any
    transcript and returned `fe`, then for every fixed query `i` whose column is a simple
    selector's, `fe` has 1 at number `i`.

    Used for the field `simple` of `EvalWords`: `fe` there is this array. -/
theorem readFixedEvals_simple {cs : ConstraintSystem (Fr p)} {t t' : Transcript}
    {fe : Array (Fr p)} (h : Verifier.readFixedEvals cs t = .ok (fe, t')) {i : Nat}
    {q : Column × Rotation} (hq : cs.fixedQueries[i]? = some q)
    (hs : cs.hasSimpleSelectorCol q.1.index = true) : fe[i]? = some 1 := by
  -- Strategy: the guard cannot have failed; then the walk is `insertOnes` over all queries, from 0.
  unfold Verifier.readFixedEvals at h
  dsimp only at h
  split at h
  · cases h
  · obtain ⟨read, t1, -, h⟩ := tbind_ok h
    obtain ⟨out, t2, h1, h2⟩ := tbind_ok h
    cases h2
    have := (insertOnes (fun q => cs.hasSimpleSelectorCol q.1.index) _ cs.fixedQueries.toList 0
      read.toList out t1 t' (by rw [← List.range_eq_range', Array.length_toList]; exact h1)).2 i q
      (by simpa using hq) hs
    simpa using this

end Midfall.Proofs.Quotient
