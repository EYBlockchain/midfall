import Midfall.Compiler.Coverage.Flow.PcsSimPointImage

/-! Words, point bases and markers occupy disjoint bands in the concrete low, key and advice layouts. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances
open YulSemantics.EVM
open Scope (S E)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open PlanNew (pn)
open Permissions (boundary)
open Opening (Context wordAt unitPoint Point Row)
open Pcs.Render (rotations powerCount)
open PcsProof (atPlan Specs Frame)
open Vm.Execution (selectorSlot resultSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000

noncomputable section

variable {l : Vm.Plan} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {cs : Source.Table} {ctx : Context} {s t u : State}
    {v : Key} {n a k i j p q m : Nat} {chunks : Array Nat}
    {cfg : VerifierMemoryLayoutConfig} {z : Site} {o : CertOut}
    {δ : Fr r} {pro : Opening.Program}
    {α β γ : Opening.Heap} {P Q : Point} {rows : List Row}
    {es : List CommitmentEntry} {c : CommitmentEntry} {wd : Generator.Word}
    {rs : List Int} {r' : Int}


open PcsProof (model evalAddr scalar)
open Opening (slots)
open PairInputs (pi generator)
open Layout (atOffset)
def ScalarSite (z : Site) (p : Nat) :=
  (z.v+128 ≤ p ∧ p+32 ≤ z.v+192) ∨ (z.t+160 ≤ p ∧ p+32 ≤ z.t+320) ∨
  (z.t+1024 ≤ p ∧ p+32 ≤ z.t+1120) ∨ (z.t+7040 ≤ p ∧ p+32 ≤ z.a) ∨
  (z.edge ≤ p ∧ p+32 ≤ temp z)

def PointBand (z : Site) (p : Nat) :=
  p = z.v+352 ∨ (z.v+992 ≤ p ∧ p+128 ≤ z.t) ∨
  (z.t+320 ≤ p ∧ p+128 ≤ z.t+576) ∨ (z.a ≤ p ∧ p+128 ≤ z.edge)

theorem scalar_band (h : Frame v n a chunks k cfg o.out.plan)
    (hp : p ∈ Opening.scalarInputs v o) :
    ScalarSite (atPlan v n a chunks k o.out.plan) p := by
  let z := atPlan v n a chunks k o.out.plan
  have hd : Addresses z.s o.out.plan.memory z.v z.t z.a := h.addrs
  rw [Opening.scalarInputs,List.mem_append,List.mem_append] at hp
  rcases hp with (hp|hp)|hp
  · simp only [Opening.header,Opening.splitSlot,resultSlot,Source.quotientSlot,VkHeaderSlot.word,
      hd.vk,hd.x,hd.x1,hd.x2,hd.x3,hd.x4,hd.quotient,hd.quotientEval,pn_offset,
      show ∀ t, LoweringV3.cAddr (Layout.atOffset t) = t from pn_offset,
      List.mem_cons,List.not_mem_nil,or_false] at hp
    change ScalarSite z p
    unfold ScalarSite
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have hu := PcsProof.selector_ptr h.toAssembler hi
    have he : z.edge ≤ selBase z.s z.a := selector_bound _ _
    have ho : Origin z o.out.plan cfg := h.origin
    rw [ho.scratch.selector,ho.scratch.temp] at hu
    exact .inr (.inr (.inr (.inr ⟨he.trans hu.1,hu.2⟩)))
  · exact .inr (.inr (.inr (.inl (PcsProof.spill_ptr h.origin h.evals hp))))

theorem point_band (h : Frame v n a chunks k cfg l)
    (hp : PointSite (atPlan v n a chunks k l) l p) :
    PointBand (atPlan v n a chunks k l) p := by
  let z := atPlan v n a chunks k l
  have hd : Addresses z.s l.memory z.v z.t z.a := h.addrs
  change PointBand z p
  rcases hp with rfl|rfl|rfl|hp|hp
  · left; rw [generator,Opening.header,hd.vk,pn_offset]; rfl
  · right; right; left; rw [hd.fCom,pn_offset]; omega
  · right; right; left; rw [pi,hd.pi,pn_offset]; omega
  · have hh := slot_location hp
    have hf : Opening.fixedBase l = z.v+32*l.vk.constants.length := by
      rw [Opening.fixedBase,hd.vk,pn_offset]
    have hm : Opening.fixedBase l+128*(z.s.fixed + z.s.columns.length) ≤ z.t := h.keyEnd.2
    have := h.header
    right; left
    exact ⟨by omega,hh.2.trans hm⟩
  · exact .inr (.inr (.inr (slot_location hp)))

#assert_axioms scalar_band [propext, Classical.choice, Quot.sound] native []
#assert_axioms point_band [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

