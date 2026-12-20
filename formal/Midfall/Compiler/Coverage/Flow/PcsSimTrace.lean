import Midfall.Compiler.Coverage.Flow.PcsSimRegions

/-! Both the evaluation table and the fused MSM scratch end below a relocated array, by the allocator's actual maximum. -/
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

theorem aligned_max {ns : List Nat} (hx : i ∈ ns) :
    i ≤ alignUp (natMaximumNonempty n ns) 32 := by
  apply le_trans (show i ≤ natMaximumNonempty n ns from Evaluations.max_mem hx)
  unfold alignUp; omega

theorem beyond (h : Origin z l cfg) :
    temp z + cfg.pcs.qEvalSourceTableWords*32 ≤ l.memory.traceU256Mptr ∧
    temp z + cfg.pcs.finalMsm.inputBytes ≤ l.memory.traceU256Mptr := by
  rw [Limits.trace h]
  constructor
  · rw [temp,←h.scratch.pcsSource]
    apply aligned_max
    exact List.mem_of_getElem? (i := 16) rfl
  · rw [temp,←h.scratch.pcsFinal]
    apply aligned_max
    exact List.mem_of_getElem? (i := 18) rfl

theorem requirements (h : Pcs.Planned l.meta_ l.data out bs)
    (hw : memoryRequirements l.meta_ l.data = .ok l.memory.pcs) :
    l.memory.pcs = Pcs.requirements l.meta_ l.data out bs :=
  Except.ok.inj (hw.symm.trans h.memory.1)

theorem spill_bound (h : Origin z l cfg)
    (hw : l.memory.pcs = Pcs.requirements l.meta_ l.data out bs) :
    temp z + Evaluations.capacity out bs ≤ Spill.start l.memory ∧
    temp z + msmSize l bs ≤ Spill.start l.memory := by
  obtain ⟨hs,hf⟩ := beyond h
  rw [← h.spill,hw] at hs hf
  exact ⟨le_trans hs (Nat.le_add_right _ _),le_trans hf (Nat.le_add_right _ _)⟩

#assert_axioms aligned_max [propext, Classical.choice, Quot.sound] native []
#assert_axioms beyond [propext, Classical.choice, Quot.sound] native []
#assert_axioms requirements [propext, Classical.choice, Quot.sound] native []
#assert_axioms spill_bound [propext, Classical.choice, Quot.sound] native []
end
end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow

