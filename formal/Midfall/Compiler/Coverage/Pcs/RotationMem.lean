import Midfall.Compiler.Coverage.Pcs.Materialize

/-! Rotation lookup totality and exact reflection rules for every emitted row and fold. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
namespace Render

variable {s : IntermediateSets} {m : ConstraintSystemMeta} {d : Data}
  {w : VerifierMemoryLayout} {bs : Grouping} {cs : List CommitmentEntry}
  {i j : Nat} {r : Int} {ps : List Int} {p : Pass} {a : Cursor} {tr : Bool}

theorem insert_mem (r y : Int) (xs : List Int) :
    r ∈ btreeSetInsert intCmp y xs ↔ r = y ∨ r ∈ xs := by
  induction xs with
  | nil => simp [btreeSetInsert]
  | cons z xs ih =>
    rw [btreeSetInsert.eq_2]
    cases h : intCmp y z with
    | lt => simp
    | eq =>
      have he : y = z := by
        unfold intCmp at h
        split at h
        · contradiction
        · split at h
          · rename_i hb; exact eq_of_beq hb
          · contradiction
      simp [he]
    | gt =>
      dsimp only
      simp only [List.mem_cons,ih]
      tauto

theorem tree_mem (r : Int) (xs : List Int) :
    r ∈ btreeSetFromList intCmp xs ↔ r ∈ xs := by
  have go (ys : List Int) :
      r ∈ xs.foldl (fun t x => btreeSetInsert intCmp x t) ys ↔ r ∈ ys ∨ r ∈ xs := by
    induction xs generalizing ys with
    | nil => simp
    | cons a xs ih => rw [List.foldl_cons,ih,insert_mem,List.mem_cons,or_assoc]; tauto
  simpa only [btreeSetFromList,List.not_mem_nil,false_or] using go []

theorem rotations_mem :
    r ∈ rotations s ↔ ∃ points ∈ s.pointSets, r ∈ points := by
  simp [rotations,tree_mem]

theorem indexOf (h : r ∈ rotations s) :
    (rotations s).findIdx? (fun x => x == r) = some ((rotations s).idxOf r) :=
  List.findIdx?_eq_some_of_exists ⟨r,h,by simp⟩

variable {A B : Type} {xs : List A}
theorem enum (xs : List A) : (enumIdx xs).map Prod.snd = xs := by
  exact List.map_snd_zip (by simp)

theorem mapped {g : A → Except Fault B} {f : A → B} (h : ∀ a ∈ xs, g a = .ok (f a)) :
    xs.mapM g = .ok (xs.map f) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.mapM_cons,h a (by simp),ih (fun a ha => h a (List.mem_cons_of_mem _ ha))]
    rfl

theorem folded {g : B → A → Except Fault B} {f : B → A → B} {init : B}
    (h : ∀ b a, a ∈ xs → g b a = .ok (f b a)) :
    xs.foldlM g init = .ok (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldlM_cons,h _ a (by simp)]
    exact ih (fun b a ha => h b a (List.mem_cons_of_mem _ ha))

end Render

end Pcs


#assert_axioms Pcs.Render.insert_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.tree_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.rotations_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.indexOf [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.enum [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.mapped [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.folded [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
