import Midfall.Compiler.Coverage.Flow.TypedModel

/-! Execute Direct generation through the successful concrete key, plan, renderer and layout check. -/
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

def product (l : Vm.Plan) (db : Build) (fp : H256) (m : Qvm.Artifact.Model) : Direct.Product :=
  ⟨⟨fp,⟨l,quotientComputationBlocksDefault,m⟩⟩,db⟩

theorem generate {m₀ : Qvm.Artifact.Model}
    (ht : gi.flags.trace = false) (he : gi.flags.externalQuotient = false)
    (hg : Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList = some gs)
    (ha : ConstraintSystemMeta.new Features.solidity gi.vk.cs gi.cfg.numCommittedInstances =
      .ok a)
    (hk : generateVkDirect (P := pairingC) gi.codecs (buildInputsOf gi a) (Direct.table gs) =
      .ok vk)
    (hf : srsFingerprint gi.codecs (buildInputsOf gi a) = .ok fp)
    (hp : Direct.plan gi.E.delta gi.vk.cs gi.cfg a vk gs true = .ok (l,db))
    (hm : generateVerifierFromPlan builder (artifactInputsOf gi fp) gi.flags l = .ok m₀)
    (hv : Halo2Verifier.validateLayout m₀ = .ok ()) :
    Direct.generate (P := pairingC) gi true = .ok (product l db fp m₀) := by
  unfold builder at hm
  simp only [Direct.generate,ht,he,Bool.or_self,Bool.false_eq_true,ite_false,hg]
  erw [after ha,after hk,after hf,after hp]
  dsimp only
  erw [after hm,hv]
  rfl

#assert_axioms generate [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
