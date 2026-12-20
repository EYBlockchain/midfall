import Midfall.Compiler.Opening.Live
import Midfall.Compiler.NativeSchedule.ReadRows

/-! Evaluation enriches the committed rows without changing their points. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions
open Midfall.LoweringV3 (findIdx?_congr listReplaceAt_map except_bind_ok)
open Midfall.CheckedGenerator.NativeSchedule (key)


open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)
open NativeSchedule (mapM_runs lookup_rows)
open Weights (Algebra Trace)

variable {α β G : Type} {t u : Transcript}

theorem read_projection {xs : List α} {ys : List β} {f : α → TranscriptM β}
    (project : β → α) (h : (xs.mapM f).run t = .ok (ys,u))
    (hf : ∀ {x y t u}, (f x).run t = .ok (y,u) → project y = x) :
    ys.map project = xs := by
  have hp := mapM_runs h
  clear h
  induction hp with
  | nil => rfl
  | cons h _ ih =>
    obtain ⟨_,_,he⟩ := h
    rw [List.map_cons,hf he,ih]

theorem read_matrix {xs : Array (Array α)} {ys : List (List β)} {f : α → TranscriptM β}
    (project : β → α) (h : (xs.toList.mapM (fun (row : Array α) => row.toList.mapM f)).run t = .ok (ys,u))
    (hf : ∀ {x y t u}, (f x).run t = .ok (y,u) → project y = x) :
    (ys.map List.toArray).toArray.map (Array.map project) = xs := by
  have he := read_projection (fun ys : List β => (ys.map project).toArray) h (by
    intro x y t' u' hs
    rw [read_projection project hs hf,Array.toArray_toList])
  simp only [List.map_toArray,List.map_map,Function.comp_def,he,Array.toArray_toList]

structure Retained (tr : Trace G) (a : Algebra G) : Prop where
  products : a.permutationsEvaluated.map (·.coms) = tr.permutations
  lookups : a.lookupsEvaluated.map (Array.map (·.committed)) = tr.lookups
  trash : a.trashcansEvaluated.map (Array.map (·.committed)) = tr.trashcans

set_option maxHeartbeats 1000000 in
theorem retained {g1 : G1Codec G} {vk : VerifyingKey (Fr r) G}
    {tr : Trace G} {a : Algebra G} {inst : Array (Fr r)}
    (h : (Verifier.readAlgebra g1 Features.solidity vk tr.permutations tr.lookups
      tr.trashcans 1 1 #[#[inst]]).run t = .ok (a,u)) :
    Retained tr a := by
  unfold Verifier.readAlgebra at h
  obtain ⟨_, _, _, h1⟩ := run_bind_ok h
  obtain ⟨_, _, _, h2⟩ := run_bind_ok h1
  obtain ⟨_, _, _, h3⟩ := run_bind_ok h2
  obtain ⟨_, _, _, h4⟩ := run_bind_ok h3
  obtain ⟨_, _, _, h5⟩ := run_bind_ok h4
  obtain ⟨_, _, _, h6⟩ := run_bind_ok h5
  obtain ⟨_, _, _, h7⟩ := run_bind_ok h6
  obtain ⟨_, _, hp, h8⟩ := run_bind_ok h7
  obtain ⟨_, _, hl, h9⟩ := run_bind_ok h8
  obtain ⟨_, _, ht, h10⟩ := run_bind_ok h9
  cases h10
  refine ⟨?_,read_matrix _ hl (fun he => (lookup_rows he).1),read_matrix _ ht ?_⟩
  · have he := read_projection (fun x => x.coms) hp (by
      intro x y t' u' hs
      unfold Permutation.Committed.evaluate at hs
      obtain ⟨_,_,_,hend⟩ := run_bind_ok hs
      cases hend
      rfl)
    exact (List.map_toArray.trans (congrArg List.toArray he)).trans Array.toArray_toList
  · intro x y t' u' hs
    unfold Trash.Committed.evaluate at hs
    obtain ⟨_,_,_,hend⟩ := run_bind_ok hs
    cases hend
    rfl

variable {tr : Trace G} {a : Algebra G}

theorem first_row_map (f : α → β) (xs : Array (Array α)) :
    (xs.map (Array.map f)).getD 0 #[] = (xs.getD 0 #[]).map f := by
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases xs[0]? <;> simp

theorem Retained.products_eq (h : Retained tr a) :
    permutations a =
      ((tr.permutations.map (·.permutationProductCommitments)).getD 0 #[]).toList := by
  rw [← h.products,Array.map_map]
  rfl

theorem Retained.lookups_eq (h : Retained tr a) :
    lookupComms a = (tr.lookups.getD 0 #[]).toList := by
  rw [← h.lookups,first_row_map,Array.toList_map]
  rfl

theorem Retained.trash_eq (h : Retained tr a) :
    trashComms a = (tr.trashcans.getD 0 #[]).toList.map (·.trashCommitment) := by
  rw [← h.trash,first_row_map,Array.toList_map,List.map_map]
  rfl

#assert_axioms retained [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
