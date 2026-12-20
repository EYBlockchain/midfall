import Midfall.Compiler.Coverage.Vm.Parallel

/-! The stateful expression visitor reads only the corresponding native query word. This proof works for all memory addresses, including symbolic frames and physical addresses above four gigabytes. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Callback

open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {v : Key} {n b k : Nat} {cs : Array Nat}
  {l : LogupBatchedArgument FrR} {chunk : LogupChunkedArgument FrR}
  {ev : Evaluator FrR} {a : ConstraintSystemMeta} {d : Data} {δ : FrR}

variable {c : ConstraintSystem FrR} {e : Expression FrR} {f : Vm.Frame}
  {m : VerifierMemoryLayout} {x : Halo2VerifyingKey} {q : Column}
  {y z : Expression FrR} {term : FrR}
  {α β γ : Type} {i : Nat} {r₀ : Int}

structure Reads (c : ConstraintSystem FrR) (a : ConstraintSystemMeta) (d : Data) : Prop where
  advice : ∀ i r₀, (i,r₀) ∈ c.adviceQueries.toList.map columnSite →
    ∃ w, hashMapGet d.adviceEvals (i,r₀) = some w
  fixed : ∀ i r₀, (i,r₀) ∈ c.fixedQueries.toList.map columnSite →
    a.simpleSelectorCols.contains i = false → ∃ w, hashMapGet d.fixedEvals (i,r₀) = some w
  instance_ : ∀ i r₀, (i,r₀) ∈ c.instanceQueries.toList.map columnSite →
    i < a.numCommittedInstances → ∃ w, hashMapGet d.committedInstanceEvals (i,r₀) = some w

theorem reads (h : Initial v n b cs) (x : Halo2VerifyingKey)
    (m : VerifierMemoryLayout) (k : Nat) :
    Reads v.cs (input (schedule v b cs) x m k).meta_ (input (schedule v b cs) x m k).data := by
  constructor
  · intro i r₀ hi
    have hu : Slot.advice i r₀ ∈ querySlots v.cs := by
      obtain ⟨q,hq,hh⟩ := List.mem_map.mp hi
      rcases Prod.mk.inj hh with ⟨rfl,rfl⟩
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
        (List.mem_map.mpr ⟨q,hq,rfl⟩)))
    rcases index h hu with ⟨j,hj⟩ | he
    · cases hj with
      | advice _ hw => exact ⟨_,hw (Vk.Relative.cell m)⟩
    · cases he
  · intro i r₀ hi hn
    have hu : Slot.fixed i r₀ ∈ querySlots v.cs := by
      obtain ⟨q,hq,hh⟩ := List.mem_map.mp hi
      rcases Prod.mk.inj hh with ⟨rfl,rfl⟩
      have hx := (selector_flag h x m k q hq).symm.trans hn
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_filterMap.mpr ⟨q,hq,by simp [hx]⟩)))
    rcases index h hu with ⟨j,hj⟩ | he
    · cases hj with
      | fixed _ _ hw => exact ⟨_,hw (Vk.Relative.cell m)⟩
    · cases he
  · intro i r₀ hi hn
    have hu : Slot.instanceCol i r₀ ∈ querySlots v.cs := by
      obtain ⟨q,hq,hh⟩ := List.mem_map.mp hi
      rcases Prod.mk.inj hh with ⟨rfl,rfl⟩
      exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩))
    rcases index h hu with ⟨j,hj⟩ | he
    · cases hj with
      | committed _ hw => exact ⟨_,hw (Vk.Relative.cell m)⟩
    · cases he
      exact (Nat.lt_irrefl 1 hn).elim

theorem site_mem {qs : Array (Column × Rotation)} {j : Option Nat}
    (h : Site qs j i r₀) : (i,r₀) ∈ qs.toList.map columnSite := by
  obtain ⟨q,hq,rfl,rfl⟩ := mem_site h
  exact List.mem_map.mpr ⟨q,hq,rfl⟩

theorem Reads.labels (h : Reads c a d) : Reads (Diagnostics.cs c) a d :=
  ⟨h.advice,h.fixed,h.instance_⟩

theorem term_labels : Term (Diagnostics.cs c) e ↔ Term c e := by
  induction e <;> simp only [Term, *] <;> rfl

end Callback

end Qvm

#assert_axioms Qvm.Callback.reads [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.site_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.Reads.labels [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Callback.term_labels [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

