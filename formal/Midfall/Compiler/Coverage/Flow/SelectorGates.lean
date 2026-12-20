import Midfall.Compiler.Coverage.Flow.SelectorOrder

/-! Every nonconstant identity label comes from a simple selector of the original circuit. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open PlanNew (pn)
open Vm (Term)
open Direct (Slot)
open Direct.Structured (Inputs Bindings querySlots queryLayout load image bindings Bound)
open Allocation (tables)


namespace Selectors
open QuotientFold (sortedNats)
open Fold (Bucket insertKey keys active labelsOK)
variable {xs ys : List Bucket} {indices : List Nat}
  {x y : Bucket} {a n k : Nat} {v : Key} {cs : Array Nat}


variable {g : Gate (Fr r)} {i : Nat} {gs : List (Gate (Fr r))} {rows : Direct.Gates}
  {l : Vm.Plan}

theorem target (h : Circuit v n) (hg : g ∈ v.cs.gates.toList) (he : Direct.target g = some i) :
    i ∈ (schedule v a cs).selectors := by
  unfold Direct.target at he
  dsimp only at he
  split at he
  · rename_i j js hj
    cases he
    have hm : i ∈ (g.queriedSelectors.toList.filter (·.isSimple)).map (·.index) := by
      rw [hj]; exact List.mem_cons_self
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hn,hh⟩ := List.mem_filter.mp hs
    obtain ⟨hb,hw⟩ := h.queries.targets _ hg s hn hh
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hb,hw⟩
  · contradiction

theorem gates (h : Circuit v n) (hg : ∀ g ∈ gs, g ∈ v.cs.gates.toList)
    (he : Direct.compileGates v.cs gs = some rows)
    (hi : some i ∈ rows.map Prod.fst) : i ∈ (schedule v a cs).selectors := by
  induction gs generalizing rows with
  | nil => cases he; contradiction
  | cons g gs ih =>
    rw [Direct.compileGates] at he
    obtain ⟨es,_,he⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨rs,hr,he⟩ := Option.bind_eq_some_iff.mp he
    cases he
    rw [List.map_append] at hi
    rcases List.mem_append.mp hi with h₁ | h₂
    · rw [List.map_map] at h₁
      obtain ⟨_,_,ht⟩ := List.mem_map.mp h₁
      exact target h (hg _ List.mem_cons_self) ht
    · exact ih (fun g hm => hg g (List.mem_cons_of_mem _ hm)) hr h₂

theorem labels (h : Circuit v n) (I : Inputs) (O : Direct.Structured.Output)
    (he : Direct.compileGates v.cs v.cs.gates.toList = some rows)
    (hs : l.sortedSimple = sortedNats (schedule v a cs).selectors) :
    Fold.labelsOK ((Vm.Execution.nativeRows I rows O).map Prod.fst) l.sortedSimple
      v.fixedCommitments.size := by
  rw [hs]
  apply labels_ok
  · exact List.pairwise_lt_range.filter _
  · intro i hi
    rw [h.domain.wf.fixedCommitmentsMatch]
    exact List.mem_range.mp (List.mem_filter.mp hi).1
  · intro i hi
    rw [Vm.Execution.nativeRows,List.map_append,List.map_map,List.map_map] at hi
    rcases List.mem_append.mp hi with h₁ | h₂
    · exact gates h (fun _ hg => hg) he h₁
    · obtain ⟨_,_,hk⟩ := List.mem_map.mp h₂
      cases hk

#assert_axioms labels [propext, Classical.choice, Quot.sound] native []

end Selectors

end Midfall.CheckedGenerator.Coverage.Flow
