import Midfall.Compiler.Parameters

/-!
Projection of every model field copied by the verifier assembler. It
applies to any payload and both compact and direct lowering plans.
-/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

structure Arms (r : QuotientRendering) (m : Model) : Prop where
  pow5 : m.quotientPow5Helper = r.helperFlags.pow5
  limb7 : m.quotientLimb7Helper = r.helperFlags.limb7
  wide : m.quotientWideLimb7Helper = r.helperFlags.wideLimb7
  external : m.quotientExternal = r.intoTemplateParts.1
  direct : m.quotientDirect = r.intoTemplateParts.2.2.2
  program : m.quotientProgram = r.intoTemplateParts.2.2.1
  init : m.quotientInlineComputations = r.intoTemplateParts.2.1.inlineComputations
  eval : m.quotientEvalNumerComputations = r.intoTemplateParts.2.1.evalNumerComputations
  post : m.quotientPostVmComputations = r.intoTemplateParts.2.1.postVmComputations
  perm : m.quotientNativePermutationComputation = r.intoTemplateParts.2.1.nativePermutationComputation
  lookup : m.quotientNativeLookupComputation = r.intoTemplateParts.2.1.nativeLookupComputation
  identity : m.quotientNativeIdentityComputations = r.intoTemplateParts.2.1.nativeIdentityComputations

variable {P D : Type}
abbrev Blocks (P D : Type) := LoweringPlan P D → Bool → QuotientComputationBlocks

structure Assembly (blocks : Blocks P D) (i : ArtifactBuildInputs) (f : RenderFlags)
    (l : LoweringPlan P D) (m : Model) : Prop where
  pin : f.expectedQuotient.isSome = f.externalQuotient
  rendering : ∃ r, LoweringPlan.quotientRendering blocks l f.trace f.externalQuotient =
    .ok r ∧ Arms r m
  template : m.templateConstants = templateConstantsDefault
  trace : m.trace = f.trace
  gasCheckpoints : m.gasCheckpoints = f.gasCheckpoints
  probe : m.quotientProbe = false
  smokeBytes : m.constructorG1msmSmokeInputBytes = l.memory.constructorG1msmSmokeInputBytes
  smoke : constructorG1msmSmokeGasOf l.memory.constructorG1msmSmokeInputBytes =
    .ok m.constructorG1msmSmokeGas
  rhs : accRhsMsmGasOf m.expectedHasAccumulator m.accFixedBases = .ok m.accRhsMsmGas
  limb7 : m.limb7YulCoeffs = limb7YulCoeffsTable
  wide : m.wideLimb7YulCoeffs = wideLimb7YulCoeffsTable
  delta : m.frDelta = i.frDelta
  embedded : m.embeddedVk = if f.separate then none else some l.vk
  codehash : m.expectedVkCodehash = if f.separate then some (expectedVkCodehashOf l.vk) else none
  identity : ∃ digest, vkDigestOf l.vk = .ok digest ∧
    m.buildId = buildIdOf i digest m.expectedVkCodehash f.provenance
  vkLen : m.vkLen = l.vk.len
  instances : m.numInstances = i.numInstances
  k : m.k = i.k
  proofLen : m.proofLen = l.proofLayout.proofLen
  layout : m.codegenLayout.proof = l.proofLayout
  memory : m.memory = l.memory
  header : m.vkHeader = vkHeaderTemplateSlotsDefault
  vkMptr : m.vkMptr = l.vkMptr
  lagrange : m.numNegLagranges = numNegLagrangesOf l.meta_
  phases : userPhasesOf l.meta_ l.proofLayout = .ok m.userPhases
  challenges : m.numUserChallenges = numUserChallengesOf l.meta_
  lookups : m.numLookups = l.meta_.numLookups
  sets : m.numPermutationZs = l.meta_.numPermutationZs
  helpers : m.lookupHPlusAcc = lookupHPlusAccOf l.meta_
  trash : m.numTrashcans = l.meta_.numTrashcans
  quotients : m.numQuotients = l.meta_.numQuotients
  evals : m.numEvals = l.meta_.numEvals
  comms : m.commsMptrBase = l.data.commsMptrBase
  reversed : m.reversedEvalsMptr = l.data.reversedEvalsMptr
  selector : m.selectorAccMptr = l.memory.selectorAccMptr
  expectedLen : m.expectedQuotientLen = f.expectedQuotient.map Prod.fst
  expectedCodehash : m.expectedQuotientCodehash = f.expectedQuotient.map Prod.snd
  proof : m.proofCptr = ptrCalldata (valueFromNat l.proofLayout.proofCptr)
  abiSelector : m.abiSelectorBytes = 4
  abiProof : m.abiProofHeadOffset = 64
  abiHead : m.abiInstancesHeadCptr = 36
  numInstanceCptr : m.numInstanceCptr = l.proofLayout.proofEnd
  instanceCptr : m.instanceCptr = l.proofLayout.proofEnd+32
  quotientCommCptr : m.quotientCommCptr = ptrCalldata (valueFromNat l.proofLayout.quotientCommCptr)
  challengeMptr : m.challengeMptr = l.data.challengeMptr
  thetaMptr : m.thetaMptr = l.data.thetaMptr
  pcs : computations l.meta_ l.data l.memory i.truncatedChallenges f.trace = .ok m.pcsComputations
  simple : m.simpleSelectorCols = l.sortedSimple
  commitTrace : m.proofCommitTraceBase = Trace.proofCommitBase
  evalTrace : m.proofEvalTraceBase = Trace.proofEvalBase
  quotientTrace : m.quotientIdentityTraceBase = Trace.quotientIdentityBase
  selectorTrace : m.selectorTraceBase = Trace.selectorFoldBase
  fixed : m.fixedCommMptr = fixedCommMptrOf l.vkMptr l.vk
  truncated : m.truncatedChallenges = i.truncatedChallenges
  acc : m.expectedHasAccumulator = (accExpectationsOf i).1
  accWord : m.expectedHasAccumulatorWord = if m.expectedHasAccumulator then 1 else 0
  offset : m.expectedAccOffset = (accExpectationsOf i).2.1
  limbs : m.expectedNumAccLimbs = (accExpectationsOf i).2.2.1
  bits : m.expectedNumAccLimbBits = (accExpectationsOf i).2.2.2.1
  carried : m.expectedAccHasCarriedScalars = (accExpectationsOf i).2.2.2.2
  bases : accFixedBasesOf i l.vkMptr l.vk = .ok m.accFixedBases

variable {blocks : Blocks P D} {i : ArtifactBuildInputs} {f : RenderFlags}
    {l : LoweringPlan P D} {m : Model}

theorem assembly (h : generateVerifierFromPlan blocks i f l = .ok m) : Assembly blocks i f l m := by
  unfold generateVerifierFromPlan at h
  have pin : f.expectedQuotient.isSome = f.externalQuotient := by
    cases u : f.expectedQuotient <;> cases v : f.externalQuotient <;> first
      | rfl
      | simp only [u,v,Bind.bind,Except.bind] at h; contradiction
  dsimp only at h
  split at h
  · cases h
  · cases h
  obtain ⟨d,hd,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨r,hr,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,hc,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,hu,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,ha,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,hs,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,hg,h⟩ := Certified.cert_except_bind_ok h
  cases h
  constructor
  · exact pin
  · exact ⟨r,hr,by constructor <;> rfl⟩
  all_goals first | rfl | exact hs | exact hg | exact ⟨d,hd,rfl⟩ | exact hu | exact hc | exact ha

namespace Assembly

variable (a : Assembly blocks i f l m)
include a

theorem external (hf : f.externalQuotient = true) :
    ∃ q, l.quotientExternalFrame = .ok q ∧ Arms (.external q) m := by
  obtain ⟨r,hq,hr⟩ := a.rendering
  rw [LoweringPlan.quotientRendering,hf,ite_eq_left rfl] at hq
  obtain ⟨q,w,hq⟩ := Certified.cert_except_bind_ok hq
  cases hq
  exact ⟨q,w,hr⟩

theorem compact (hf : f.externalQuotient = false) (hd : l.direct = none) :
    ∃ q, l.vmQuotient = .ok q ∧ Arms (.compact (blocks l f.trace) q.program) m := by
  obtain ⟨r,hq,hr⟩ := a.rendering
  simp only [LoweringPlan.quotientRendering,hf,hd,Bool.false_eq_true,ite_false] at hq
  obtain ⟨q,w,hq⟩ := Certified.cert_except_bind_ok hq
  cases hq
  exact ⟨q,w,hr⟩

theorem direct (hf : f.externalQuotient = false) {d : DirectQuotientPlanned P D}
    (hd : l.direct = some d) :
    Arms (.direct (if f.trace then d.traceRendering else d.rendering)) m := by
  obtain ⟨r,hq,hr⟩ := a.rendering
  simp only [LoweringPlan.quotientRendering,hf,hd,Bool.false_eq_true,ite_false] at hq
  cases hq
  exact hr

theorem placement : m.quotientExternal.isSome = f.externalQuotient := by
  cases he : f.externalQuotient with
  | true =>
    obtain ⟨_,_,hr⟩ := a.external he
    rw [hr.external]; rfl
  | false =>
    cases hd : l.direct with
    | some d => rw [(a.direct he hd).external]; rfl
    | none =>
      obtain ⟨_,_,hr⟩ := a.compact he hd
      rw [hr.external]; rfl

theorem key (hf : f.separate = true) :
    m.expectedVkCodehash = some (expectedVkCodehashOf l.vk) ∧ m.embeddedVk = none := by
  rw [a.codehash,a.embedded,hf]
  exact ⟨rfl,rfl⟩

end Assembly

#assert_axioms Assembly.external [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.compact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.placement [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.key [propext, Classical.choice, Quot.sound] native []
#assert_axioms assembly [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
