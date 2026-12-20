import Midfall.Compiler.Coverage.Flow.TypedKey

/-! Bind transcript, PCS allocation and emitted opening jobs to the Direct key. -/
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

theorem Sized.bound (hk : Sized i b cs vk) : vk.len < 2^200 :=
  hk.short.trans (by decide)

theorem reserve (hi : Initial i.vk i.numInstances b cs) (hk : Sized i b cs vk) (δ : FrR) :
    let s := schedule i.vk b cs
    metaDataForStableStaticLayout Features.solidity (envOf (frFieldCtx δ) i.vk.cs)
      s.metadata i.numInstances vk = .ok (Layout.finished s i.numInstances (needed s) vk) ∧
        needed s ≤ 2000 :=
  Pcs.reservation hi rfl hk.fixed hk.permutation

theorem size (hi : Initial i.vk i.numInstances b cs) (hk : Sized i b cs vk) :
    let s := schedule i.vk b cs
    ∃ pcs, memoryRequirements (metadata s) (actual s i.numInstances vk) = .ok pcs ∧
      Pcs.Limited pcs := by
  let s := schedule i.vk b cs
  have ha : Pcs.Available s (actual s i.numInstances vk) :=
    (Pcs.form hi).available hk.fixed hk.permutation i.numInstances 0 (offset s i.numInstances)
      verifierMemoryLayoutConfigDefault
  obtain ⟨z,bs,hz⟩ := Pcs.sizing hi ha rfl
  exact ⟨_,hz.memory⟩

theorem jobsOf (hi : Initial i.vk i.numInstances b cs) (hk : Sized i b cs vk)
    (m : VerifierMemoryLayout) (trace : Bool) (ht : trace = false) :
    let s := schedule i.vk b cs
    ∃ jobs, computations (metadata s) (actual s i.numInstances vk) m
      Features.solidity.truncatedChallenges trace = .ok jobs := by
  rw [ht]
  obtain ⟨_,_,_,hx⟩ := Pcs.emitted hi hk.fixed hk.permutation (offset (schedule i.vk b cs)
    i.numInstances) m Features.solidity.truncatedChallenges
  exact ⟨_,hx⟩

#assert_axioms Sized.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms reserve [propext, Classical.choice, Quot.sound] native []
#assert_axioms size [propext, Classical.choice, Quot.sound] native []
#assert_axioms jobsOf [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
