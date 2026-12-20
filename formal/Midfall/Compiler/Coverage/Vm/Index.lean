import Midfall.Compiler.Coverage.VkSymbolic

/-! Resolve every allowed circuit query to a concrete index in the protocol's evaluation reader, independently of the eventual pointer representation. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

variable {v : Key} {n b j k : Nat} {cs : Array Nat} {s : Streams}
  {u : Slot} {f : Vm.Frame} {m l : VerifierMemoryLayout} {d : Data}
  {x y : Halo2VerifyingKey} {rows : Gates}

open Allocation

theorem assigned {α : Type} [BEq α] [LawfulBEq α] {a : α} {ks : List α} (h : a ∈ ks)
    (off : Nat) :
    ∃ j, off ≤ j ∧ j < off + ks.length ∧
      ∀ f : Nat → Allocation.Cell, hashMapGet (assign f off ks) a = some (f j) := by
  induction ks generalizing off with
  | nil => cases h
  | cons c ks ih =>
    by_cases eq : c = a
    · subst c
      refine ⟨off,le_rfl,by simp,?_⟩
      intro f
      simp [assign,hashMapGet]
    · obtain ⟨j,hj,hl,hg⟩ := ih (List.mem_of_ne_of_mem (Ne.symm eq) h) (off+1)
      refine ⟨j,by omega,by rw [List.length_cons]; omega,?_⟩
      intro f
      simpa [assign,hashMapGet,eq] using hg f

inductive Index (s : Streams) : Slot → Nat → Prop
  | advice {a : Nat} {k : Int} {j : Nat} (hj : j < s.evals.length)
      (atIndex : ∀ f, hashMapGet (tables s f).adviceEvals (a,k) = some (f j)) :
      Index s (.advice a k) j
  | fixed {a : Nat} {k : Int} {j : Nat} (hj : j < s.evals.length)
      (ordinary : a ∉ s.selectors)
      (atIndex : ∀ f, hashMapGet (tables s f).fixedEvals (a,k) = some (f j)) :
      Index s (.fixed a k) j
  | committed {j : Nat} (hj : j < s.evals.length)
      (atIndex : ∀ f, hashMapGet (tables s f).committedInstanceEvals (0,0) = some (f j)) :
      Index s (.instanceCol 0 0) j

theorem Index.bound (h : Index s u j) : j < s.evals.length := by
  cases h <;> assumption

theorem advice_index {a : Nat} {k : Int} (h : (a,k) ∈ s.adviceQ.map QueryKey.tuple) :
    ∃ j, Index s (.advice a k) j := by
  obtain ⟨j,_,hl,hg⟩ := assigned h s.committed.length
  rw [List.length_map] at hl
  exact ⟨j,.advice (by rw [Streams.length_evals]; omega) hg⟩

theorem fixed_index {a : Nat} {k : Int} (h : (a,k) ∈ s.fixedQ.map QueryKey.tuple)
    (ha : a ∉ s.selectors) : ∃ j, Index s (.fixed a k) j := by
  have ho : (a,k) ∈ s.ordinary.map QueryKey.tuple := by
    obtain ⟨q,hq,eq⟩ := List.mem_map.mp h
    have he : q.column = a := congrArg Prod.fst eq
    exact List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,by simp [he,ha]⟩,eq⟩
  obtain ⟨j,_,hl,hg⟩ := assigned ho (s.committed.length+s.adviceQ.length)
  rw [List.length_map] at hl
  exact ⟨j,.fixed (by rw [Streams.length_evals]; omega) ha hg⟩

theorem instance_index (h : (0,0) ∈ s.committed.map QueryKey.tuple) :
    ∃ j, Index s (.instanceCol 0 0) j := by
  obtain ⟨j,_,hl,hg⟩ := assigned h 0
  rw [List.length_map] at hl
  exact ⟨j,.committed (by rw [Streams.length_evals]; omega) hg⟩

theorem index (h : Initial v n b cs) (hu : u ∈ querySlots v.cs) :
    (∃ j, Index (schedule v b cs) u j) ∨ u = .instanceCol 1 0 := by
  simp only [querySlots,List.mem_append,List.mem_map,List.mem_filterMap,
    h.key.domain.wf.singlePhase,List.range_zero,List.not_mem_nil] at hu
  rcases hu with ((⟨q,hq,rfl⟩ | ⟨q,hq,eq⟩) | ⟨q,hq,rfl⟩) | ⟨j,hj,_⟩
  · left
    apply advice_index
    exact List.mem_map.mpr ⟨site q,List.mem_map.mpr ⟨q,hq,rfl⟩,rfl⟩
  · split at eq
    · cases eq
    · rename_i no
      cases eq
      left
      apply fixed_index
      · exact List.mem_map.mpr ⟨site q,List.mem_map.mpr ⟨q,hq,rfl⟩,rfl⟩
      · simp [schedule,no]
  · have hin : (q.1.index,q.2.int) ∈ ([(0,0),(1,0)] : List (Nat × Int)) := by
      rw [← h.key.queries.inputs]
      exact List.mem_map.mpr ⟨q,hq,rfl⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hin
    rcases hin with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
    · rw [h₀,h₁]
      left
      apply instance_index
      rw [h.key.committed]
      exact List.mem_cons_self
    · rw [h₀,h₁]; exact Or.inr rfl
  · contradiction


end Qvm

#assert_axioms Qvm.assigned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Index.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.advice_index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.fixed_index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.instance_index [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.index [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

