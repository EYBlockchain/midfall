import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.ReferenceCheck

/-! The original template and operand model are total on the prepared arithmetic image once the shared memory layout is available. Every recorded property here is proved against the actual template output. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

namespace Check

open Midfall.Generator.QuotientValidator

variable {v : Key} {f : Vm.Frame} {rows : Gates}
  {parts : QuotientIdentityParts} {q : QuotientProgramPlan} {z : PlannedQuotient}
  {x y : Halo2VerifyingKey} {p : Ptr} {m memory : VerifierMemoryLayout} {dat : Data}
  {model : QuotientOperandModel} {a : ConstraintSystemMeta}
  {n j k b : Nat} {cs : Array Nat} {δ : FrR}
variable {i : Vk.Inputs} {a' : QuotientProgramBuild} {w : Arithmetic.Candidate}

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold
variable {proof : ProofCalldataLayout} {pcs : PcsMemoryRequirements}
  {l : Vm.Plan} {prog : QuotientProgram} {ptr : Nat} {slots : QuotientStateSlots}


structure Template (m : VerifierMemoryLayout) (q : QuotientProgramPlan)
    (b : QuotientProgramBuild) (model : QuotientOperandModel)
    (prog : QuotientProgram) (ptr : Nat) (slots : QuotientStateSlots) : Prop where
  length : prog.len = b.bytes.size
  stack : prog.stackMptr = ptr
  stackBase : ptr = m.quotientStackMptr
  eval : prog.evalNumerMptr = slots.evalNumerMptr
  trace : prog.traceIdMptr = slots.traceIdMptr
  powers : prog.selectorPowerMptr = slots.selectorPowerMptr
  state : slots = QuotientStateSlots.new m.quotientTmpMptr
  guards : quotientVmGuards model m = .ok prog.guards
  power : prog.selectorMaxPower = q.selectorFold.maxPower
  tails : prog.selectorTailUpdates = selectorTailUpdates q.selectorFold
  ops : prog.opUsage = quotientOpcodeUsage b.usedOps
  tokens : prog.memUsage = quotientMemUsage b.usedMemTokens

theorem template {build : QuotientProgramBuild}
    (h : quotientTemplateProgram build x p m q.selectorFold model = .ok (prog,ptr,slots)) :
    Template m q build model prog ptr slots := by
  cases hk : x.quotientConstOffsetWords <;> cases hp : x.quotientProgramOffsetWords <;>
    simp only [quotientTemplateProgram,hk,hp,bind,Except.bind,pure,Except.pure] at h <;>
    try contradiction
  split_ifs at h
  cases hg : quotientVmGuards model m <;> rw [hg] at h <;> cases h
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,hg,rfl,rfl,rfl,rfl⟩

structure Lowered (w : Arithmetic.Candidate) (a : ConstraintSystemMeta) (dat : Data)
    (p : Ptr) (m : VerifierMemoryLayout) (model : QuotientOperandModel) (z : PlannedQuotient) :
    Prop where
  plan : z.plan = w.plan
  build : z.build = w.build
  operands : quotientOperandModel a dat w.key p m w.build w.plan.selectorFold = .ok model
  program : quotientTemplateProgram w.build w.key p m w.plan.selectorFold model =
    .ok (z.program,z.stackMptr,z.stateSlots)
  const : z.program.constMptr = pn (p.add 31)
  code : z.program.programMptr = pn (p.add (31+w.build.consts.length))
  accepted : validateQuotientProgramOperands (bytesToList z.build.bytes) model = .ok ()
  certified : QuotientCertify.certifyQuotientProgram z.plan z.build w.key = .ok ()

theorem lower (hi : Initial i.vk i.numInstances b cs)
    (h : Prepared i δ (schedule i.vk b cs) parts w)
    (ha : a = (schedule i.vk b cs).metadata.setNumPointSets k)
    (hd : Concrete dat p m) (hr : StackRoom m w.build) :
    ∃ model z, Lowered w a dat p m model z := by
  obtain ⟨op,hm⟩ := hd.construct a w.key w.build w.plan.selectorFold
  have hs := ((fields hm).capacity hr).1
  obtain ⟨prog,ht,_,hc,hp⟩ :=
    Vk.template i (a := w.build) (enough w.build) p m w.plan.selectorFold op hs
  rw [← h.key] at ht
  let z : PlannedQuotient :=
    ⟨w.plan,w.build,prog,m.quotientStackMptr,QuotientStateSlots.new m.quotientTmpMptr⟩
  exact ⟨op,z,rfl,rfl,hm,ht,hc,hp,
    accepted (z := z) hi h hd ha hm hr rfl rfl,
    Ref.prepared (z := z) h rfl rfl w.key⟩

def completed (w : Arithmetic.Candidate) (a : ConstraintSystemMeta) (dat : Data)
    (p : Ptr) (m : VerifierMemoryLayout) (z : PlannedQuotient)
    (proof : ProofCalldataLayout) (pcs : PcsMemoryRequirements) : Vm.Plan :=
  LoweringPlan.mk w.key p a dat proof QuotientLowering.vm w.plan.sortedSimple (some z) none pcs m

theorem Lowered.selected (h : Lowered w a dat p m model z)
    (proof : ProofCalldataLayout) (pcs : PcsMemoryRequirements) :
    Selected w (completed w a dat p m z proof pcs) z := by
  have ht := template h.program
  exact ⟨rfl,rfl,rfl,h.plan,h.build,ht.length,ht.power,ht.tails⟩

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.template [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.lower [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Lowered.selected [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

