import Midfall.Compiler.Coverage.Flow.TypedStorage
import Midfall.Compiler.Coverage.Flow.TypedLayout

/-! Discharge shared generator and frame requirements for the Direct layout. -/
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

variable {build : Option Build}

theorem shared (hi : Initial i.vk i.numInstances b cs) (hk : Sized i b cs vk)
    (hp : memoryRequirements (metadata (schedule i.vk b cs))
      (actual (schedule i.vk b cs) i.numInstances vk) = .ok cfg.pcs)
    (hl : Pcs.Limited cfg.pcs) (build : Option Build) :
    Qvm.Emit.Check.Shared (plan (schedule i.vk b cs) i.numInstances vk cfg build) := by
  refine ⟨hi.validated, ?_, ?_, hp⟩
  · exact Arena.vm (cfg := cfg) hl
  · exact Pcs.checks hi hk.fixed hk.permutation _ _ _ _

theorem ready (hi : Initial i.vk i.numInstances b cs) (hl : Pcs.Limited cfg.pcs)
    (build : Option Build) :
    let s := schedule i.vk b cs
    Qvm.Artifact.Ready s i.numInstances (needed s) cfg
      (plan s i.numInstances vk cfg build) := by
  let s := schedule i.vk b cs
  refine ⟨origin ..,rfl,assigned ..,?_,Arena.vm (cfg := cfg) hl,hl⟩
  change (sortedNats s.selectors).length = s.simple
  rw [sortedNats,List.length_mergeSort]
  exact hi.key.queries.selectors.symm

theorem frameOf (hi : Initial i.vk i.numInstances b cs) (hk : Sized i b cs vk)
    (hn : NativeSchedule.check i.vk (proofAt (schedule i.vk b cs)) = true)
    (cfg : VerifierMemoryLayoutConfig) (build : Option Build) :
    let s := schedule i.vk b cs
    Flow.PcsProof.Frame i.vk i.numInstances b cs (needed s) cfg
      (plan s i.numInstances vk cfg build) :=
  ⟨⟨hi,(reserve hi hk 1).2,hk.bound,origin ..,assigned ..,rfl,hn,hk.header⟩,
    hk.fixed,hk.permutation⟩

#assert_axioms shared [propext, Classical.choice, Quot.sound] native []
#assert_axioms ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms frameOf [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
