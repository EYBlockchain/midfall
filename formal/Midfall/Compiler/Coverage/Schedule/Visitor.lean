import Midfall.Compiler.Coverage.Vm.Fusion
import Midfall.Compiler.Coverage.Vm.Link

/-! Totality of stateful gate generation, including every expression and diagnostic name. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Qvm Qvm.Callback

namespace Schedule

variable {v : Key} {f : Vm.Frame} {rows : Gates}
  {δ : FrR} {a : ConstraintSystemMeta} {d : Data} {m : VerifierMemoryLayout}
  {x : Halo2VerifyingKey} {c : ConstraintSystem FrR}
  {k j n b : Nat} {cs : Array Nat}
  {g : Gate FrR} {e : Expression FrR} {parts : QuotientIdentityParts}


theorem nodes (h : Nodes c) : Nodes (Diagnostics.cs c) := by
  intro e he
  rw [Diagnostics.same_expressions] at he
  exact term_labels.mpr (h _ he)

theorem index_bound {α : Type} {l : List α} {x : α}
    (h : (x,j) ∈ l.zipIdx) : j < l.length :=
  (List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp h)).choose

theorem underlying {α : Type} {l : List α} {x : α}
    (h : (x,j) ∈ l.zipIdx) : x ∈ l :=
  List.mem_iff_getElem?.mpr ⟨j,List.mem_zipIdx_iff_getElem?.mp h⟩

theorem gate_total (hr : Reads c a d) (he : Nodes c) (hl : Diagnostics.lawful c) :
    Total (Context c a d δ) gateComputationsTagged := by
  rw [gateComputationsTagged]
  apply Total.observe
  intro ev hv
  rw [hv.cs]
  apply Total.bind
  · apply Total.map
    rintro ⟨g,i⟩ hg
    have hg' := underlying hg
    apply Total.map
    rintro ⟨e,j⟩ hj
    have hj' := index_bound hj
    have hjn : j < g.constraintNames.size := by
      simp only [Gate.polynomials,Array.length_toList] at hj'
      exact hj'.trans_le (hl _ hg')
    refine (evaluateReset_ok hr (he.gate hg' (underlying hj))).bind ?_
    rintro ⟨lines,u⟩
    have hname : Gate.constraintName g j = .ok g.constraintNames[j] := by
      rw [Gate.constraintName,Array.getElem?_eq_getElem hjn]
    apply Total.bind
    · exact Total.lift hname
    · intro; exact .pure _
  · intro; exact .pure _

theorem visit (h : Initial v n b cs) (x : Halo2VerifyingKey) (m : VerifierMemoryLayout)
    (δ : FrR) (k : Nat) :
    let f := input (schedule v b cs) x m k
    ∃ items ev, evRunOn gateComputationsTagged
      (Evaluator.new (frFieldCtx δ) (Diagnostics.cs v.cs) f.meta_ f.data) = .ok (items,ev) := by
  have hl : Diagnostics.lawful (Diagnostics.cs v.cs) := Diagnostics.applied _
  obtain ⟨items,ev,hv,_⟩ := gate_total (reads h x m k).labels (nodes h.key.terms) hl
    _ (initial _ _ _ δ)
  exact ⟨items,ev,hv⟩

end Schedule


#assert_axioms Schedule.nodes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.index_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.underlying [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.gate_total [propext, Classical.choice, Quot.sound] native []
#assert_axioms Schedule.visit [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
