import Midfall.Compiler.Coverage.Flow.PcsSimSeed

/-! The key and both accumulator slots survive initialization and every certified PCS write. -/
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

variable {tail : Opening.Heap} {cell : Opening.Cell} {xs : List Nat} {f : Nat → Opening.Cell}
def Marker (z : Site) (p : Nat) := p = z.v ∨ p = z.t+576 ∨ p = z.t+704

theorem Marker.special (h : Marker z p) : Special z p := by
  unfold Marker at h
  unfold Special
  omega

theorem marker_miss (h : Geometry z l out bs) (hp : Marker z p) :
    (startCells l).lookup p = none := by
  have he : Opening.header l .g2Base = z.v+480 := by
    rw [Opening.header,h.addrs.vk,pn_offset]; rfl
  have hf : Opening.header l .negSG2Base = z.v+736 := by
    rw [Opening.header,h.addrs.vk,pn_offset]; rfl
  apply List.lookup_eq_none_iff.mpr
  intro y hy
  simp only [startCells,Interpolation.ptr,he,hf,h.addrs.qEvalCptr,pn_offset,
    List.mem_cons,List.not_mem_nil,or_false] at hy
  have := h.theta
  unfold Marker at hp
  rcases hy with rfl|rfl|rfl <;> simp only [bne_iff_ne] <;> omega

theorem marker_tail (h : Frame v n a chunks k cfg o.out.plan)
    (hg : Geometry (atPlan v n a chunks k o.out.plan) o.out.plan out bs)
    (hp : Marker (atPlan v n a chunks k o.out.plan) p) :
    (startHeap v o a chunks δ tail).lookup p = tail.lookup p := by
  have hs : p ∉ Opening.scalarInputs v o := fun hm =>
    (scalar_band h hm).normal hg hp.special
  have hq : p ∉ Opening.pointInputs v o.out.plan (model v (schedule v a chunks) o.out.plan δ) :=
    fun hm => (point_band h ((point_image h).mp hm)).normal hg hp.special
  rw [startHeap_eq,List.lookup_append,List.lookup_append,List.lookup_append,
    marker_miss hg hp,entry_miss hs,entry_miss hq]
  rfl

theorem retain (h : Frame v n a chunks k cfg o.out.plan)
    (hg : Geometry (atPlan v n a chunks k o.out.plan) o.out.plan out bs)
    (hw : Keeps (atPlan v n a chunks k o.out.plan)
      (startHeap v o a chunks δ (Accumulator.markers o.out.plan)) α) :
    Accumulator.retained o.out.plan α = true := by
  let z := atPlan v n a chunks k o.out.plan
  let l := o.out.plan
  have h₀ : pn l.memory.vkMptr = z.v := by rw [hg.addrs.vk,pn_offset]
  have h₁ : Accumulator.lhs l = z.t+576 := by rw [Accumulator.lhs,hg.addrs.accLhs,pn_offset]
  have h₂ : Accumulator.rhs l = z.t+704 := by rw [Accumulator.rhs,hg.addrs.accRhs,pn_offset]
  have hx : z.v+992 ≤ z.t := hg.theta
  have hm {p n : Nat} (hp : Marker z p) (hl : Live z p n) (hn : 0 < n)
      (hh : (Accumulator.markers l).lookup p = some (.keep n)) :
      Accumulator.markedCell α p n = true := by
    have hu := hw hl hn (.keep n) rfl ((marker_tail h hg hp).trans hh)
    rw [Accumulator.markedCell,hu]
    simp
  have ha : Accumulator.lhs l ≠ pn l.memory.vkMptr := by omega
  have hb : Accumulator.rhs l ≠ pn l.memory.vkMptr := by omega
  have hc : Accumulator.rhs l ≠ Accumulator.lhs l := by omega
  have hkey := hm (.inl h₀) hg.key (by decide) (by simp [Accumulator.markers])
  have hleft := hm (.inr (.inl h₁)) hg.acc.1 (by decide) (by simp [Accumulator.markers,List.lookup_cons,beq_eq_false_iff_ne.mpr ha])
  have hright := hm (.inr (.inr h₂)) hg.acc.2 (by decide) (by simp [Accumulator.markers,List.lookup_cons,beq_eq_false_iff_ne.mpr hb,beq_eq_false_iff_ne.mpr hc])
  rw [Accumulator.retained,hkey,hleft,hright]
  rfl

#assert_axioms marker_miss [propext, Classical.choice, Quot.sound] native []
#assert_axioms marker_tail [propext, Classical.choice, Quot.sound] native []
#assert_axioms retain [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
