import Midfall.Compiler.Coverage.Arena.Blocks
import Midfall.Compiler.Coverage.Arena.Ceiling

/-! Separate the fixed theta windows and the overflow suffix for the three dynamically sized PCS arrays. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew
namespace Arena

namespace Spec

variable {z : Spec} {i j : Nat}

def middle (z : Spec) := [z.rotations false, z.powers false, z.qCom, z.evalTable false]
def extras (z : Spec) := [z.rotations true, z.powers true, z.evalTable true]

theorem middle_ok (h : z.OK) (hm : Spill.needed z.pcs = false) :
    Slice (z.theta+1664) (z.theta+6432) z.middle := by
  have ha : z.theta%32 = 0 := aligned _
  have hc := h.pcs.com
  have hb : z.pcs.rotPointsWords ≤ 28 ∧ z.pcs.x1PowersWords ≤ 65 ∧
      z.pcs.qEvalSetWords ≤ 56 := by
    change decide (28 < z.pcs.rotPointsWords ∨ 65 < z.pcs.x1PowersWords ∨
      56 < z.pcs.qEvalSetWords) = false at hm
    have hn := of_decide_eq_false hm
    omega
  unfold middle
  constructor
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      Aligned,MemoryRegion.end,rotations,powers,qCom,evalTable,and_true,Bool.false_eq_true,ite_false]
    repeat' apply And.intro
    all_goals omega
  · simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,
      List.Pairwise.nil,false_implies,implies_true,and_true]
    repeat' apply And.intro
    all_goals left; simp only [MemoryRegion.end,rotations,powers,qCom,evalTable,
      Bool.false_eq_true,ite_false]; omega

theorem empty_ok (h : z.OK) :
    Slice (z.theta+1664) (z.theta+6432) [z.qCom] := by
  have ha : z.theta%32 = 0 := aligned _
  have hc := h.pcs.com
  apply Slice.single
  · exact ⟨by simp only [qCom]; omega, by simp [qCom]⟩
  · simp only [qCom]; omega
  · simp only [qCom,MemoryRegion.end]; omega

theorem extras_ok (z : Spec) : Slice (z.trace+32) z.lastEnd z.extras := by
  have ht : z.trace%32 = 0 := aligned _
  unfold extras lastEnd nextEnd firstEnd
  constructor
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      Aligned,MemoryRegion.end,rotations,powers,evalTable,and_true,ite_true,
      nextEnd,firstEnd]
    repeat' apply And.intro
    all_goals omega
  · simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,
      List.Pairwise.nil,false_implies,implies_true,and_true]
    repeat' apply And.intro
    all_goals left; simp only [MemoryRegion.end,rotations,powers,nextEnd,firstEnd,evalTable,ite_true]; omega

end Spec

end Arena


#assert_axioms Arena.Spec.middle_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.empty_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.extras_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
