import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Callback
import Midfall.Compiler.Spill
import Midfall.Compiler.VmCompile

/-!
Relocatable QVM planner. The planning frame uses offsets from theta and the
output contains the physical data of the fully populated VK. No superinstruction
optimization is performed, so there is just one instruction stream to certify.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Arithmetic

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute Midfall.Generator.PlanNew
open Midfall.Generator.QuotientEvaluator

structure Candidate where
  input : Vm.Frame
  plan : QuotientProgramPlan
  build : QuotientProgramBuild
  key : Halo2VerifyingKey

/-- The final MLOAD can start on the very last opcode byte. Reserve a
zero word beyond the packed program, even for keys with no trailing G1
commitments. The interpreter's instruction count and the executable byte
sequence are unchanged. -/
def payload (v : Halo2VerifyingKey) (q : QuotientProgramBuild) : Halo2VerifyingKey :=
  let ws := PackedProgramCodec.encodeWords q.bytes
  { v with
    constants := v.constants ++ q.consts.map (Prod.mk "quotient_const") ++
      (ws.map (Prod.mk "quotient_program") ++ [("quotient_program",0)])
    quotientConstOffsetWords := some v.constants.length
    quotientConstWords := q.consts.length
    quotientProgramOffsetWords := some (v.constants.length + q.consts.length)
    quotientProgramWords := ws.length + 1 }

def frame (raw : ConstraintSystemMeta) (v : Halo2VerifyingKey) : Except Fault Vm.Frame := do
  let m := VerifierMemoryLayout.new raw v (ptrMemory (valueFromNat 0))
    verifierMemoryLayoutConfigDefault
  let d ← Arithmetic.data raw v m
  return ⟨raw,d⟩

def candidate {F : Type} [BEq F] (field : FieldCtx F) (cs : ConstraintSystem F)
    (raw : ConstraintSystemMeta) (v : Halo2VerifyingKey) : Except Fault Candidate := do
  let f ← frame raw v
  let (p,a) ← compile field cs f.meta_ f.data
  let k := payload v a
  match k.validatePayloadLayout with
  | .ok () => return ⟨f,p,a,k⟩
  | .error msg => throw (.panic ("Arithmetic VK layout failed " ++ msg))

def newRel (rel : Candidate) {F : Type} [BEq F] (feat : Features) (field : FieldCtx F)
    (cs : ConstraintSystem F) (rawMeta : ConstraintSystemMeta) (numInstances : Nat)
    (accEncoding : Option Midfall.Generator.AccumulatorEncoding)
    (vk : Halo2VerifyingKey) : Except Fault (LoweringPlan Unit Unit) := do
  let env := envOf field cs
  let (vkMptr, meta_, dat, _) <- metaDataForStableStaticLayout feat env rawMeta numInstances vk
  let proofLayout <- ProofCalldataLayout.fromProtocol meta_.protocol abiVerifyProofProofCptr
    meta_.numEvals meta_.numPointSets
  let qplan := rel.plan
  let sortedSimple := qplan.sortedSimple
  let build := rel.build
  let nativeWords <- nativeCallbackScratchWords field cs meta_ dat qplan
  let stackWords := quotientStackWordsForBuild build nativeWords
  let stateWords := quotientStateWords qplan.selectorFold
  let pcsReq <- memoryRequirements meta_ dat
  let accTerms <- accMsmTerms accEncoding numInstances
  let rawMemory <- memoryLayoutFor env meta_ numInstances vk vkMptr
    { verifierMemoryLayoutConfigDefault with
      quotientStateWords := stateWords
      quotientStackWords := stackWords
      accMsmTerms := accTerms
      pcs := pcsReq }
  let memory := Spill.adjust rawMemory
  let opModel <- quotientOperandModel meta_ dat vk vkMptr memory build qplan.selectorFold
  let (program, stackMptr, stateSlots) <-
    quotientTemplateProgram build vk vkMptr memory qplan.selectorFold opModel
  let plan : LoweringPlan Unit Unit :=
    LoweringPlan.mk vk vkMptr meta_ dat proofLayout QuotientLowering.vm sortedSimple
      (some { plan := qplan, build := build, program := program, stackMptr := stackMptr,
              stateSlots := stateSlots }) none pcsReq memory
  match plan.validateGeneratorInvariants with
  | .ok (.ok ()) => pure ()
  | .ok (.error err) =>
      throw (Fault.panic (sitePlan 310 ("generator invariant violation: " ++ err)))
  | .error f => throw f
  unless vkCarriesBuild vk build do
    throw (Fault.panic (siteVk 457 "quotient bytecode changed after VK payload materialization"))
  let physical ← Descriptor.parts field (labels cs) meta_ dat
  unless sortedSimple = physical.sortedSimple do
    throw (.panic "Arithmetic selector relocation")
  pure plan

/-- Reconstruct the packet allocation from the final metadata. No physical
pointer, plan field, or byte of the generated model is changed. -/
def relative (l : Vm.Plan) : Vm.Plan :=
  { l with «data» := (Arithmetic.data l.meta_ l.vk l.memory).toOption.getD l.data }

/-- Prefer the relative coordinate system exactly when its complete packet
checker succeeds. Legacy packets retain a physical coordinate system. -/
def packetPlan {G : Type} (vk : VerifyingKey (Fr r) G) (l : Vm.Plan) : Vm.Plan :=
  { l with «data» := if Vm.validate vk (relative l) then (relative l).data else l.data }

theorem relative_plan {G : Type} {vk : VerifyingKey (Fr r) G} {l : Vm.Plan}
    (h : Vm.validate vk (relative l) = true) : packetPlan vk l = relative l := by
  unfold packetPlan
  rw [h]
  rfl

theorem physical_ok {G : Type} {vk : VerifyingKey (Fr r) G} {l : Vm.Plan}
    (h : Vm.validate vk l = true) : Vm.validate vk (packetPlan vk l) = true := by
  by_cases he : Vm.validate vk (relative l) = true
  · rwa [relative_plan he]
  · have hx : packetPlan vk l = l := by unfold packetPlan; rw [ite_eq_right he]
    rwa [hx]

abbrev BaseBuilder := ConstraintSystemMeta → Except Fault Halo2VerifyingKey
abbrev StampBuilder := ConstraintSystemMeta → Except Fault H256

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {o : CertOut}

def buildVM (gi : GenInput r G₁ G₂ Gₜ) (base : BaseBuilder) (stamp : StampBuilder) :
    Except Fault CertOut := do
  let field := frFieldCtx gi.E.delta
  let m ← ConstraintSystemMeta.new Features.solidity gi.vk.cs gi.cfg.numCommittedInstances
  let v ← base m
  let rel ← candidate field gi.vk.cs m v
  let fp ← stamp m
  let l ← newRel rel Features.solidity field gi.vk.cs m gi.cfg.numInstances gi.cfg.accumulator rel.key
  let qs ← Callback.qvm gi.vk gi.E.delta l
  let model ← generateVerifierFromPlan (fun _ _ => qs) (artifactInputsOf gi fp) gi.flags l
  match Halo2Verifier.validateLayout model with
  | .ok () => return ⟨fp,⟨l,qs,model⟩⟩
  | .error msg => throw (.panic ("Arithmetic verifier layout failed " ++ msg))

def generate (gi : GenInput r G₁ G₂ Gₜ) : Except Fault CertOut :=
  buildVM gi (fun m => generateBaseVk gi.codecs (buildInputsOf gi m))
    (fun m => srsFingerprint gi.codecs (buildInputsOf gi m))

#assert_axioms relative_plan [propext, Classical.choice, Quot.sound] native []
#assert_axioms physical_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Arithmetic
