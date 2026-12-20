import Midfall.Compiler.Runs

/-! Cardinality of the actual native quotient families. Truncating zips,
the missing final permutation rotation and empty arguments are all retained.
No transcript-width or nonzero-denominator assumption is needed here. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2
variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

def permCount (cs : ConstraintSystem (Fr p)) (d : Nat)
    (sets : Array (Permutation.SetEvaluated (Fr p)))
    (common : Permutation.CommonEvaluated (Fr p)) : Nat :=
  let n := min sets.size (min (Permutation.numChunksOf cs.permutation.columns.size (d - 2))
                              (Permutation.numChunksOf common.permutationEvals.size (d - 2)))
  (if sets.size = 0 then 0 else 2) + (sets.size - 1) + n

theorem perm_count (cs : ConstraintSystem (Fr p)) (d : Nat)
    (sets : Array (Permutation.SetEvaluated (Fr p)))
    (common : Permutation.CommonEvaluated (Fr p)) (ad fx inst : Array (Fr p))
    (l0 lLast lBlind beta gamma x delta : Fr p) {es : Array (Fr p)}
    (ok : Permutation.expressions cs d sets common ad fx inst l0 lLast lBlind beta gamma x delta =
      .ok es) : es.size = permCount cs d sets common := by
  unfold Permutation.expressions at ok
  by_cases hd : 0 < d - 2 <;> simp only [hd, ↓reduceIte] at ok
  · obtain ⟨mid, hm, rest⟩ := Runs.bind.mp ok
    obtain ⟨products, hp, result⟩ := Runs.bind.mp rest
    have mlen := Runs.length_mapM hm
    have plen := Runs.length_mapM hp
    simp only [List.length_zip, List.length_drop, Array.length_toList,
      List.length_range] at mlen plen
    cases result
    simp only [List.size_toArray, List.length_append, mlen, plen, permCount]
    have hf : sets[0]?.isSome = true ↔ 0 < sets.size := by simp
    have hl : sets.toList.reverse.head?.isSome = true ↔ 0 < sets.size := by
      rw [List.head?_eq_getElem?]
      simp
    split <;> rename_i hfirst <;> rw [hfirst] at hf
    all_goals
      split <;> rename_i hlast <;> rw [hlast] at hl
      all_goals
        simp only [Option.isSome_some, Option.isSome_none, Bool.false_eq_true, true_iff,
          false_iff] at hf hl
        simp only [List.length_cons, List.length_nil]
        split <;> omega
  · contradiction

def lookupCount (pair : Logup.Evals (Fr p) × LogupChunkedArgument (Fr p)) : Nat :=
  min pair.2.inputExpressionChunks.size pair.1.helperEvals.size + 2

theorem lookup_count (ev : Logup.Evals (Fr p)) (l0 lLast lBlind theta beta : Fr p)
    (arg : LogupChunkedArgument (Fr p)) (ad fx inst challenges : Array (Fr p))
    {es : Array (Fr p)}
    (ok : Logup.expressions ev l0 lLast lBlind theta beta arg ad fx inst challenges = .ok es) :
    es.size = lookupCount (ev, arg) := by
  unfold Logup.expressions at ok
  obtain ⟨_, _, rest⟩ := Runs.bind.mp ok
  obtain ⟨_, _, rest⟩ := Runs.bind.mp rest
  obtain ⟨_, _, rest⟩ := Runs.bind.mp rest
  obtain ⟨s, hr, result⟩ := Runs.bind.mp rest
  have len := Runs.forIn_count (count := fun t => t.2.size) (ok := hr) (by
    rintro ⟨chunk, helper⟩ st out h
    obtain ⟨_, _, h⟩ := Runs.bind.mp h
    obtain ⟨_, _, h⟩ := Runs.bind.mp h
    cases h
    exact ⟨_, rfl, Array.size_push _⟩)
  cases result
  simp [lookupCount] at len ⊢
  omega

theorem trash_count (ev : Trash.Eval (Fr p)) (arg : TrashArgument (Fr p)) (trash : Fr p)
    (ad fx inst challenges : Array (Fr p)) {es : Array (Fr p)}
    (ok : Trash.expressions ev arg trash ad fx inst challenges = .ok es) : es.size = 1 := by
  unfold Trash.expressions at ok
  obtain ⟨_, _, rest⟩ := Runs.bind.mp ok
  obtain ⟨_, _, result⟩ := Runs.bind.mp rest
  cases result
  rfl

#assert_axioms perm_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms lookup_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms trash_count [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
