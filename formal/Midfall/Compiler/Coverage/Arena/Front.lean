import Midfall.Compiler.Coverage.Arena.Blocks
import Midfall.Compiler.Coverage.Arena.Ceiling

/-! Reserved prefix, VK and theta block, G1 identity, decoded openings and commitments. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.PlanNew
namespace Arena

namespace Spec

variable {z : Spec} {i j : Nat}

def front (z : Spec) : List MemoryRegion :=
  [z.pairInput, z.transWindow, z.pcsFrame, z.retWord, z.qRet, z.batchFrame, z.scalarBuffer, z.accBatch]

theorem front_ok (h : z.OK) : Slice 4096 z.offset z.front := by
  have h0 := h.aligned
  have h1 := h.low
  have h2 := h.transcript
  have h3 := h.output
  unfold front
  constructor
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      Aligned,MemoryRegion.end,pairInput,transWindow,pcsFrame,retWord,qRet,batchFrame,scalarBuffer,accBatch,and_true]
    repeat' apply And.intro
    all_goals first | exact True.intro | omega
  simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,
    List.Pairwise.nil,false_implies,implies_true,and_true]
  repeat' apply And.intro
  all_goals exact .inr (.inr (.inr (.inr rfl)))

def core (z : Spec) : List MemoryRegion :=
  [z.vkPayload, z.challenges, z.thetaBlock]

theorem core_ok (h : z.OK) : Slice z.offset (z.theta+1664) z.core := by
  obtain ⟨hs,ht,_,_⟩ := space z
  have hv := h.aligned
  have hk := h.key
  have ha : z.challenge%32 = 0 := aligned _
  have hb : z.theta%32 = 0 := aligned _
  unfold core
  constructor
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      Aligned,MemoryRegion.end,vkPayload,challenges,thetaBlock,and_true]
    repeat' apply And.intro
    all_goals omega
  · simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,
      List.Pairwise.nil,false_implies,implies_true,and_true]
    repeat' apply And.intro
    all_goals left; simp only [vkPayload,challenges,thetaBlock,MemoryRegion.end]; omega

def endBlock (z : Spec) : List MemoryRegion :=
  [z.cptr, z.identityPoint, z.evalSlots, z.decompressed]

theorem end_ok (z : Spec) : Slice (z.theta+6432) z.sel z.endBlock := by
  obtain ⟨_,_,ha,hc⟩ := space z
  have ht : z.theta%32 = 0 := aligned _
  have hb : z.advice%32 = 0 := aligned _
  unfold endBlock
  constructor
  · simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      Aligned,MemoryRegion.end,cptr,identityPoint,evalSlots,decompressed,and_true]
    repeat' apply And.intro
    all_goals omega
  · simp only [List.pairwise_cons,List.forall_mem_cons,List.not_mem_nil,
      List.Pairwise.nil,false_implies,implies_true,and_true]
    repeat' apply And.intro
    all_goals left; simp only [cptr,identityPoint,evalSlots,decompressed,MemoryRegion.end]; omega

end Spec

end Arena


#assert_axioms Arena.Spec.front_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.core_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arena.Spec.end_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
