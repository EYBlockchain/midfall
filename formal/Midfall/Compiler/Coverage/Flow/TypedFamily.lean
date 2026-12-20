import Midfall.Compiler.Coverage.Flow.TypedReady

/-! Direct family callbacks succeed against the reserved frame before gate records exist. -/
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

open Direct.Structured (bindings)

/-- The temporary pre-record frame suffices to obtain the weighted family callback. -/
theorem family (hi : Initial i.vk i.numInstances b cs) (hk : Sized i b cs vk)
    (δ : FrR) (cfg : VerifierMemoryLayoutConfig) :
    let s := schedule i.vk b cs
    ∃ fs, Callback.family i.vk.cs δ (plan s i.numInstances vk cfg none)
      (layout s i.numInstances vk cfg) = .ok fs ∧
        fs.sites = Callback.sites (Callback.labels (metadata s)) := by
  let s := schedule i.vk b cs
  let l := plan s i.numInstances vk cfg none
  let d := layout s i.numInstances vk cfg
  have ho := origin s i.numInstances vk cfg none
  have hf := Flow.fits_of hi (reserve hi hk δ).2 hk.bound
  have hd : Flow.Bind.Seated i.vk i.numInstances b cs (needed s) l :=
    ⟨hi,Flow.Bind.located ho,ho.metadata,assigned ..⟩
  have hb := hd.binds δ (Pcs.native_scalars hi) ho hf
  obtain ⟨O,hc,_⟩ := hd.compile δ (Pcs.native_scalars hi) ho hf
  obtain ⟨I,hI,hu⟩ := Option.bind_eq_some_iff.mp (Direct.Structured.bindings_ok hb).1
  obtain ⟨ps,_,hu⟩ := Option.bind_eq_some_iff.mp hu
  have he : I = _ := congrArg Direct.Structured.Bindings.input (Option.some.inj hu)
  rw [he] at hI
  exact ⟨_,Callback.family_ok (v := i.vk) d hi.key.domain.wf.csDegreeMatches hI hc,rfl⟩

#assert_axioms family [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
