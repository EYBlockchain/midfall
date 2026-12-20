import Midfall.Compiler.Counts

/-! Compute the bucket vector of a successful native evaluation, including
the exact number of emitted non-gate identities. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2
variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

abbrev Chunks (p : ℕ) := Array (LogupChunkedArgument (Fr p))

def chunk (vk : VerifyingKey (Fr p) G) : Except Fault (Chunks p) :=
  mapExceptArray (fun l => l.chunkByDegree vk.csDegree) vk.cs.lookups

def extra (vk : VerifyingKey (Fr p) G) (a : Arguments p) (chunks : Chunks p) : Nat :=
  permCount vk.cs vk.csDegree a.pe a.common +
  ((a.le.toList.zip chunks.toList).map lookupCount).sum +
  min a.te.size vk.cs.trashcans.size

private theorem flat_same {A : Type} (xs : List A) (n : A → Nat) :
    xs.flatMap (fun x => List.replicate (n x) (none : Option Nat)) =
      List.replicate (xs.map n).sum none := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.flatMap_cons, ih, List.map_cons, List.sum_cons, List.replicate_add]

theorem finish_shape (vk : VerifyingKey (Fr p) G) (a : Arguments p) (v : Values (Fr p))
    (tri : LagrangeTriple (Fr p)) (gates : Terms p) {es : Terms p}
    (ok : finish vk a v tri gates = .ok es) :
    ∃ cs, chunk vk = .ok cs ∧ es.toList.map Prod.fst =
      gates.toList.map Prod.fst ++ List.replicate (extra vk a cs) none := by
  unfold finish at ok
  obtain ⟨perm, hp, rest⟩ := Runs.bind.mp ok
  obtain ⟨cs, hc, rest⟩ := Runs.bind.mp rest
  obtain ⟨ls, hl, rest⟩ := Runs.bind.mp rest
  obtain ⟨ts, ht, result⟩ := Runs.bind.mp rest
  have pn := perm_count _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp
  have lv := Runs.fold_projection Prod.fst
    (fun pair => List.replicate (lookupCount pair) (none : Option Nat)) (ok := hl) (by
      intro pair s t hs
      obtain ⟨out, he, hend⟩ := Runs.bind.mp hs
      cases hend
      have hn := lookup_count _ _ _ _ _ _ _ _ _ _ _ he
      simp [Function.comp_def, List.map_const', hn])
  have tv := Runs.fold_projection Prod.fst
    (fun _ => List.replicate 1 (none : Option Nat)) (ok := ht) (by
      intro pair s t hs
      obtain ⟨out, he, hend⟩ := Runs.bind.mp hs
      cases hend
      have hn := trash_count _ _ _ _ _ _ _ he
      simp [Function.comp_def, List.map_const', hn])
  refine ⟨cs, hc, ?_⟩
  cases result
  rw [flat_same _ lookupCount] at lv
  rw [flat_same _ (fun _ => 1)] at tv
  simp only [Array.toList_append, List.map_append, lv, tv]
  simp [extra, Function.comp_def, List.map_const', pn, List.replicate_add,
    -List.replicate_append_replicate]

theorem native_shape (vk : VerifyingKey (Fr p) G) (a : Arguments p)
    (read : Slot → Fr p) {rows : List (Identity (Fr p))}
    (compiled : compileGates vk.cs vk.cs.gates.toList = some rows)
    {es : Terms p} (ok : native vk a (values vk.cs read) = .ok es) :
    ∃ cs, chunk vk = .ok cs ∧ es.toList.map Prod.fst =
      rows.map Prod.fst ++ List.replicate (extra vk a cs) none := by
  rw [native_gates_correct vk a read compiled] at ok
  unfold withGates at ok
  obtain ⟨tri, _, rest⟩ := Runs.bind.mp ok
  have h := finish_shape vk a (values vk.cs read) tri (evalRows read rows).toArray rest
  simpa [evalRows, Function.comp_def] using h

#assert_axioms finish_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_shape [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
