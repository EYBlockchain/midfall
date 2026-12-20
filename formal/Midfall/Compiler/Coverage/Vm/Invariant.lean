import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Lowered

/-! The generator’s full invariant check, split at the shared protocol, memory and commitment coverage checks. All VM-specific fields, runtime guards, validator and interpreter certification come from construction of the actual plan. -/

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


structure Shared (l : Vm.Plan) : Prop where
  metadata : l.meta_.validateAgainstProtocol = .ok ()
  memory : l.memory.validate = .ok ()
  coverage : validateAbsorbedG1PrecompileCoverage l.meta_ l.data l.memory l.proofLayout =
    .ok (.ok ())
  pcs : memoryRequirements l.meta_ l.data = .ok l.pcsMemoryRequirements

theorem pcs_test (r : PcsMemoryRequirements) : pcsMemoryRequirementsBeq r r = true := by
  simp [pcsMemoryRequirementsBeq]

theorem guards_test (g : QuotientVmGuards) : (g == g) = true := by
  cases g with
  | mk n b s =>
    change (n == n && (b == b && s == s)) = true
    simp

theorem invariants (h : Shared l)
    (hd : l.direct = none) (hq : l.quotient = some z)
    (ht : Template l.memory z.plan z.build model z.program z.stackMptr z.stateSlots)
    (hc : z.build.consts.length = l.vk.quotientConstWords)
    (hp : PackedProgramCodec.wordLenForBytes z.build.bytes.size ≤ l.vk.quotientProgramWords)
    (hm : quotientOperandModel l.meta_ l.data l.vk l.vkMptr l.memory z.build z.plan.selectorFold =
      .ok model)
    (hv : validateQuotientProgramOperands (bytesToList z.build.bytes) model = .ok ())
    (hs : QuotientCertify.certifyQuotientProgram z.plan z.build l.vk = .ok ()) :
    l.validateGeneratorInvariants = .ok (.ok ()) := by
  have hn : z.program.len = z.build.bytes.data.size := ht.length
  have hp' : ¬ l.vk.quotientProgramWords <
      PackedProgramCodec.wordLenForBytes z.build.bytes.data.size := Nat.not_lt_of_ge hp
  simp only [LoweringPlan.validateGeneratorInvariants,h.metadata,h.memory,h.coverage,
    h.pcs,pcs_test,hd,LoweringPlan.vmQuotient,hq,invThen,Except.mapError,
    hn,hc,hp',ht.stack,ht.eval,bne_self_eq_false,Bool.false_eq_true,ite_false,
    gt_iff_lt,lt_self_iff_false,ite_true,hm,hv,ht.guards,guards_test,hs,bind,Except.bind]

theorem Lowered.invariants {s : Streams} (h : Lowered w a dat p m model z)
    (hw : Prepared i δ s parts w) (h₀ : Shared (completed w a dat p m z proof pcs)) :
    (completed w a dat p m z proof pcs).validateGeneratorInvariants = .ok (.ok ()) := by
  refine Check.invariants (z := z) (model := model) h₀ rfl rfl ?_ ?_ ?_ ?_
    h.accepted h.certified
  · rw [h.plan,h.build]; exact template h.program
  · change z.build.consts.length = w.key.quotientConstWords
    rw [h.build,hw.key]; rfl
  · change PackedProgramCodec.wordLenForBytes z.build.bytes.size ≤ w.key.quotientProgramWords
    rw [h.build,hw.key]; exact Nat.le_succ _
  · change quotientOperandModel a dat w.key p m z.build z.plan.selectorFold = _
    rw [h.build,h.plan]
    exact h.operands

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.pcs_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.guards_test [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.invariants [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Lowered.invariants [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
