import Midfall.Compiler.Coverage.Flow.PcsSimLocations

/-! Prove allocation, sizes and separation of the three PCS arrays for either in-place or relocated storage. -/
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

theorem windows (h : Origin z l cfg) (hs : Small z) (hc : Reserve cfg)
    (hw : l.memory.pcs = Pcs.requirements l.meta_ l.data out bs) :
    Windows z l out bs := by
  have hr : width out = l.memory.pcs.rotPointsWords * 32 := by rw [hw]; rfl
  have hp : powersSize bs = l.memory.pcs.x1PowersWords * 32 := by rw [hw]; rfl
  have he : evalSize out = l.memory.pcs.qEvalSetWords * 32 := by rw [hw]; rfl
  have hlim := Limits.trace_bound h hs hc
  have hbound := first_early z
  obtain ⟨hl,hu⟩ := spill_bound h hw
  have hz : (Spill.needed l.memory.pcs = false ∧
      Walkers.baseAddr l = z.t+1664 ∧ Powers.addr l = z.t+2560 ∧
      Evaluations.addr l = z.t+4640) ∨
    (Walkers.baseAddr l = Spill.start l.memory ∧
     Powers.addr l = Spill.powers l.memory ∧ Evaluations.addr l = Spill.evals l.memory) :=
    locations h
  rcases hz with ⟨hn,ha,hb,hd⟩|⟨ha,hb,hd⟩
  · have hh : l.memory.pcs.rotPointsWords ≤ 28 ∧ l.memory.pcs.x1PowersWords ≤ 65 ∧
        l.memory.pcs.qEvalSetWords ≤ 56 := by
      simp only [Spill.needed,decide_eq_false_iff_not,not_or,not_lt] at hn
      exact hn
    unfold Spill.start at hl
    refine ⟨by omega,by omega,by omega,by omega,.inl (by omega)⟩
  · refine ⟨?_,?_,?_,?_,.inr (by rw [ha]; exact ⟨hl,hu⟩)⟩
    · omega
    · rw [ha,hb,hr,Spill.powers]
    · rw [hb,hd,hp,Spill.evals]
    · rw [hd,he,Spill.evals,Spill.powers,Spill.start,h.spill]
      have := hc.rot
      have := hc.x1
      have := hc.qeval
      omega

theorem geometry (h : Frame v n a chunks k cfg l)
    (hp : Pcs.Planned l.meta_ l.data out bs) (hc : Reserve cfg)
    (hw : memoryRequirements l.meta_ l.data = .ok l.memory.pcs)
    (hl : l.vk.len < 2^96) :
    Geometry (atPlan v n a chunks k l) l out bs := by
  let z := atPlan v n a chunks k l
  have ho : Origin z l cfg := h.origin
  have hs : Small z := small h.initial h.points hl
  have ht := Limits.trace_bound ho hs hc
  refine ⟨ho.addresses,?_,?_,?_,ho.scratch.pcsSource,ho.scratch.pcsFinal,h.pairScratch,
    ?_,hp.memory.2,windows ho hs hc (requirements hp hw)⟩
  · have hb := z.whole_bound
    unfold buf at hb
    change 4384 ≤ z.v
    omega
  · have hb := z.v_le
    rw [ho.bytes] at hb
    have hu := h.header
    unfold Halo2VerifyingKey.len at hb
    change z.v + 992 ≤ z.t
    omega
  · have hh := (beyond ho).1
    change temp z < _
    omega
  · rw [Opening.scratch,ho.memory]
    change pn (Layout.atOffset z.v) - 256 = z.v - 256
    rw [pn_offset]

#assert_axioms windows [propext, Classical.choice, Quot.sound] native []
#assert_axioms geometry [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
