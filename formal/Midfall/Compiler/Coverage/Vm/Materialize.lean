import Midfall.Compiler.Coverage.Vm.Range

/-! Successful materialization and exact projections of the generated verifier model. The direct, compact, and external alternatives are those returned by the real lowering renderer. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Artifact

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {gi : DeciderRequest.Model} {fp : H256}
  {r₀ : Release.Pinned.Request} {target : Codegen.Target}
  {r₁ : DeciderRequest.Input} {mode : Decider.Target}
  {n k b u t : Nat} {cs : Array Nat} {s : Streams} {l : Vm.Plan}
  {cfg : VerifierMemoryLayoutConfig} {x : Halo2VerifyingKey} {p : Ptr}
  {i : Vk.Inputs} {m : VerifierMemoryLayout} {a : ConstraintSystemMeta} {d : Data}
  {qs : QuotientComputationBlocks} {flags : RenderFlags} {arg : ArtifactBuildInputs}
  {ev : QuotientExternal}

abbrev Model := Halo2Verifier VerifierMemoryLayout ProofCalldataLayout
abbrev EvaluatorModel := Halo2QuotientEvaluator VerifierMemoryLayout
abbrev Blocks := Vm.Plan → Bool → QuotientComputationBlocks

variable {r : QuotientRendering} {o : Model} {pcs : List (List String)}
  {builder : Blocks} {phase : List UserPhase} {bases : List (Nat × Bool)}
  {gas₁ gas₂ : Nat} {dig : Word256}

def Consistent (l : Vm.Plan) : QuotientRendering → Prop
  | .external x => x = wrapper l
  | .direct _ | .compact _ _ => True

theorem Ready.render (h : Ready s n k cfg l)
    (hq : (l.direct.isSome || l.quotient.isSome) = true)
    (builder : Blocks) (trace external : Bool) :
    ∃ r, LoweringPlan.quotientRendering builder l trace external = .ok r ∧ Consistent l r := by
  rw [LoweringPlan.quotientRendering]
  split
  · rw [h.wrapper]; exact ⟨_,rfl,rfl⟩
  cases hd : l.direct with
  | some d => exact ⟨_,rfl,True.intro⟩
  | none =>
    cases he : l.quotient with
    | none => rw [hd,he] at hq; contradiction
    | some q =>
      have hq' : l.vmQuotient = .ok q := by rw [LoweringPlan.vmQuotient,he]
      dsimp only
      rw [hq']
      exact ⟨_,rfl,True.intro⟩

structure Built (l : Vm.Plan) (r : QuotientRendering) (pcs : List (List String)) (o : Model) :
    Prop where
  memory : o.memory = l.memory
  proof : o.codegenLayout.proof = l.proofLayout
  proofCptr : o.proofCptr = ptrCalldata (valueFromNat l.proofLayout.proofCptr)
  proofLen : o.proofLen = l.proofLayout.proofLen
  numInstance : o.numInstanceCptr = l.proofLayout.proofEnd
  instance_ : o.instanceCptr = l.proofLayout.proofEnd + Generator.wordBytes
  quotient : o.quotientCommCptr = ptrCalldata (valueFromNat l.proofLayout.quotientCommCptr)
  key : o.vkMptr = l.vkMptr
  size : o.vkLen = l.vk.len
  challenge : o.challengeMptr = l.data.challengeMptr
  theta : o.thetaMptr = l.data.thetaMptr
  reversed : o.reversedEvalsMptr = l.data.reversedEvalsMptr
  commitments : o.commsMptrBase = l.data.commsMptrBase
  selector : o.selectorAccMptr = l.memory.selectorAccMptr
  columns : o.simpleSelectorCols = l.sortedSimple
  user : o.numUserChallenges = numUserChallengesOf l.meta_
  evals : o.numEvals = l.meta_.numEvals
  external : o.quotientExternal = r.intoTemplateParts.1
  program : o.quotientProgram = r.intoTemplateParts.2.2.1
  direct : o.quotientDirect = r.intoTemplateParts.2.2.2
  pcs : o.pcsComputations = pcs
  power : o.quotientPow5Helper = r.helperFlags.pow5
  limb : o.quotientLimb7Helper = r.helperFlags.limb7
  wide : o.quotientWideLimb7Helper = r.helperFlags.wideLimb7

set_option maxHeartbeats 600000 in
theorem materialize (hpin : flags.expectedQuotient.isSome = flags.externalQuotient)
    (hd : vkDigestOf l.vk = .ok dig)
    (hr : LoweringPlan.quotientRendering builder l flags.trace flags.externalQuotient = .ok r)
    (hp : computations l.meta_ l.data l.memory arg.truncatedChallenges flags.trace = .ok pcs)
    (hu : userPhasesOf l.meta_ l.proofLayout = .ok phase)
    (hb : accFixedBasesOf arg l.vkMptr l.vk = .ok bases)
    (hs : constructorG1msmSmokeGasOf l.memory.constructorG1msmSmokeInputBytes = .ok gas₁)
    (hg : accRhsMsmGasOf (accExpectationsOf arg).1 bases = .ok gas₂) :
    ∃ model, generateVerifierFromPlan builder arg flags l = .ok model ∧ Built l r pcs model := by
  rw [← hpin] at hr
  cases he : flags.expectedQuotient <;>
    simp only [he,Option.isSome] at hr <;>
    simp only [generateVerifierFromPlan,← hpin,he,Option.isSome,hd,hr,hp,hu,hb,hs,hg,
      bind,Except.bind]
  all_goals
    refine ⟨_,rfl,?_⟩
    constructor <;> rfl

end Artifact

end Qvm

#assert_axioms Qvm.Artifact.Ready.render [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.materialize [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

