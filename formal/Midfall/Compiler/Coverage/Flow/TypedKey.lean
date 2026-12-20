import Midfall.Compiler.Coverage.Relative.Plan
import Midfall.Compiler.Coverage.VkAdvertised
import Midfall.Compiler.Coverage.VkBounds

/-! Geometry of the Direct table and verification key before planning. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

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

/-- Only geometric facts about the key are needed for the plan. -/
structure Sized (i : Vk.Inputs) (b : Nat) (cs : Array Nat) (vk : Halo2VerifyingKey) : Prop where
  key : Vk.Shape i vk
  fixed : vk.fixedComms.length = (schedule i.vk b cs).fixed
  permutation : vk.permutationComms.length = (schedule i.vk b cs).columns.length
  short : vk.len < 2^96
  header : 31 ≤ vk.constants.length
  offset : vk.quotientConstOffsetWords = some 31

theorem measured (hi : Initial i.vk i.numInstances b cs)
    (hg : Direct.compileGates i.vk.cs i.vk.cs.gates.toList = some gs) :
    Sized i b cs (Vk.direct i (Direct.table gs)) := by
  have hk := Vk.direct_shape i (Direct.table gs)
  have he := Vk.direct_sections i (Direct.table gs)
  refine ⟨hk, ?_, ?_, ?_, ?_, rfl⟩
  · rw [hk.fixed_length,hi.key.domain.wf.fixedCommitmentsMatch]
    rfl
  · rw [hk.perm_length,hi.key.domain.wf.permutationCommitmentsMatch]
    exact Array.length_toList.symm
  · have hb := (hk.length_bounds he hi.key).2
    have ht := Vk.table_bound (i := i) hi.key hg
    omega
  · rw [he.count]
    omega

#assert_axioms measured [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
