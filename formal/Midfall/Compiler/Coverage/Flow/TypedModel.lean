import Midfall.Compiler.Coverage.Flow.TypedReady

/-! The actual inline renderer retains the checked Direct build and omits the QVM and external wrapper. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 350000

noncomputable section

namespace Flow.TypedPlan

open Generator.QuotientBlocks Generator.QuotientFold Generator.PlanNew
open Generator.QuotientEvaluator
open Qvm.Emit.Check
open Pcs (needed)
open Direct (Gates Families Build)
open Release

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
  {c : Codegen.Target} {x : Pinned.Request}
  {b n k u : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig}
  {v : Key} {i : Vk.Inputs} {s : Streams} {δ : FrR} {f : FieldCtx FrR}
  {m : VerifierMemoryLayout} {a : ConstraintSystemMeta} {vk : Halo2VerifyingKey}
  {gs : Gates} {d : Direct.Layout} {db : Build} {l : Vm.Plan} {o : Direct.Product}
  {parts : QuotientIdentityParts} {fs : Families} {recd : FoldRecord}
  {pcs : PcsMemoryRequirements} {gc : GeneratorConfig} {fp : H256}
  {jobs : List (List String)} {enc : Option Generator.AccumulatorEncoding}

open Qvm.Artifact (Settings)

def builder : Qvm.Artifact.Blocks := fun _ _ => quotientComputationBlocksDefault

theorem model (h : Qvm.Artifact.Ready s n k cfg l) (hs : Settings gi) (hk : Vk.Shape i l.vk)
    (ht : gi.flags.trace = false) (he : gi.flags.externalQuotient = false)
    (hd : l.direct = some db.erase)
    (hp : computations l.meta_ l.data l.memory Features.solidity.truncatedChallenges
      gi.flags.trace = .ok jobs) (fp : H256) :
    ∃ out, generateVerifierFromPlan builder (artifactInputsOf gi fp) gi.flags l = .ok out ∧
      Qvm.Artifact.Built l (.direct db.render) jobs out ∧ Halo2Verifier.validateLayout out = .ok () := by
  have hr : LoweringPlan.quotientRendering builder l gi.flags.trace gi.flags.externalQuotient =
      .ok (.direct db.render) := by
    rw [LoweringPlan.quotientRendering,ht,he]
    simp only [Bool.false_eq_true,ite_false,hd]
    rfl
  obtain ⟨ph,hu⟩ := Qvm.Artifact.phases h
  obtain ⟨gas₁,hg⟩ := h.smoke
  obtain ⟨gas₂,hb⟩ := Qvm.Artifact.gas_rhs (accExpectationsOf (artifactInputsOf gi fp)).1 []
  obtain ⟨o,hg,ho⟩ := Qvm.Artifact.materialize (arg := artifactInputsOf gi fp) hs.pin
    (Qvm.Artifact.digest hk) hr hp hu (hs.bases l.vkMptr l.vk fp) hg hb
  exact ⟨o,hg,ho,ho.validate h True.intro⟩

#assert_axioms model [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
