import Midfall.Compiler.Coverage.Key
import Midfall.LoweringV3.TranscriptRows

/-! The native key supplies positive lookup chunks with bounded arity. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances

attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}


section Arrays

variable {α β : Type} {f : α → Except Fault β} {P : β → Prop}

private theorem map_go (xs : List α) (acc : Array β)
    (hx : ∀ x ∈ xs, ∃ y, f x = .ok y ∧ P y) (ha : ∀ y ∈ acc.toList, P y) :
    ∃ a, mapExceptArray.go f xs acc = .ok a ∧ a.size = acc.size + xs.length ∧
      ∀ y ∈ a.toList, P y := by
  induction xs generalizing acc with
  | nil => exact ⟨acc,rfl,rfl,ha⟩
  | cons x xs ih =>
    obtain ⟨v,hv,hp⟩ := hx x List.mem_cons_self
    obtain ⟨a,hg,hl,hres⟩ := ih (acc.push v)
      (fun _ he => hx _ (List.mem_cons_of_mem x he)) (by
        intro z hz
        simp only [Array.toList_push,List.mem_append,List.mem_singleton] at hz
        rcases hz with hz | rfl
        · exact ha _ hz
        · exact hp)
    refine ⟨a,?_,?_,hres⟩
    · rw [mapExceptArray.go,hv]; exact hg
    · rw [hl,Array.size_push,List.length_cons]; omega

theorem map_total (xs : Array α)
    (hx : ∀ x ∈ xs.toList, ∃ y, f x = .ok y ∧ P y) :
    ∃ a, mapExceptArray f xs = .ok a ∧ a.size = xs.size ∧ ∀ y ∈ a.toList, P y := by
  simpa only [Array.size_empty,Nat.zero_add,Array.length_toList,mapExceptArray] using
    map_go xs.toList #[] hx (by simp)

theorem go_size (fuel k : Nat) (xs : Array α) (a : Array (Array α)) :
    (rustChunks.go fuel k xs a).size ≤ a.size + fuel := by
  induction fuel generalizing xs a with
  | zero => exact le_rfl
  | succ n ih =>
    rw [rustChunks.go]
    split
    · omega
    · apply (ih _ _).trans
      rw [Array.size_push]
      omega

end Arrays

def chunks (v : Key) := mapExceptArray (fun (l : LogupBatchedArgument (Fr r)) => do
  let c ← l.chunkByDegree v.csDegree
  Except.ok c.numChunks) v.cs.lookups

theorem Circuit.chunks (h : Circuit vk n) :
    ∃ a, Coverage.chunks vk = .ok a ∧ a.size = vk.cs.lookups.size ∧
      ∀ count ∈ a.toList, count ≤ 33 := by
  apply map_total (P := fun n => n ≤ 33)
  intro l hl
  obtain ⟨nb,hn,hpos⟩ := LoweringV3.TranscriptRows.nbParallelLookupsPerChunk_ok_of_wf
    h.domain.wf hl
  obtain ⟨_,dims⟩ := h.bounded
  have hb := (dims.lookupShapes l hl).2.1
  let len := l.inputExpressions.size / nb + 1
  let result := rustChunks.go len nb l.inputExpressions #[]
  refine ⟨result.size,?_,?_⟩
  · rw [LogupBatchedArgument.chunkByDegree,hn]
    simp only [bind,Except.bind,rustChunks,ite_eq_right (Nat.ne_of_gt hpos),pure,Except.pure]
    rfl
  · have h := go_size len nb l.inputExpressions #[]
    have ht := Nat.div_le_self l.inputExpressions.size nb
    change result.size ≤ 0 + len at h
    unfold len at h
    omega


#assert_axioms map_total [propext, Classical.choice, Quot.sound] native []
#assert_axioms go_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.chunks [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
