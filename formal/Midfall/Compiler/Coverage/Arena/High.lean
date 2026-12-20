import Midfall.Compiler.Coverage.Arena.Blocks
import Midfall.Compiler.Coverage.Arena.Ceiling

/-! Region lifetimes above the decompressed commitments, including overlapping disjoint phases. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew
namespace Arena

namespace Spec

variable {z : Spec} {i j : Nat}

def high (z : Spec) : List MemoryRegion :=
  [z.smokeWindow, z.selectorsBuffer, z.inverter, z.denominators, z.quotientState,
   z.quotientStack, z.sourceTable, z.traceMsm, z.finalMsm, z.accMsm]

set_option maxHeartbeats 800000 in
theorem high_ok (h : z.OK) : Slice z.sel z.trace z.high := by
  obtain ⟨hq,hf,hst,hsm⟩ := multiples h
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9⟩ := ceiling_hi z
  obtain ⟨hu,hv,hd,hb⟩ := range z
  have hs : z.sel%32 = 0 := aligned _
  have ht : z.tmp%32 = 0 := aligned _
  have hx : z.stackStart%32 = 0 := aligned _
  have hy : z.den%32 = 0 := aligned _
  have ha : z.accBase%32 = 0 := aligned _
  have hi : z.invBytes%32 = 0 := by unfold invBytes; omega
  unfold high
  constructor
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      Aligned,MemoryRegion.end,smokeWindow,selectorsBuffer,inverter,denominators,
      quotientState,quotientStack,sourceTable,traceMsm,finalMsm,accMsm,and_true]
    repeat' apply And.intro
    all_goals omega
  simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,
    List.Pairwise.nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  all_goals try exact .inr (.inr (.inr (.inr rfl)))
  all_goals left; simp only [MemoryRegion.end,selectorsBuffer,finalMsm,inverter,
    denominators,quotientState,quotientStack]; omega

end Spec

end Arena


#assert_axioms Arena.Spec.high_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
