import Midfall.Compiler.Coverage.Flow.TypedReady
import Midfall.Compiler.Coverage.Literal.Validate

/-! The planner's local diagnostic labels leave the gate stream and checked fold record intact. -/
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

theorem record (hi : Initial v n b cs)
    (hg : Direct.compileGates v.cs v.cs.gates.toList = some gs)
    (cfg : VerifierMemoryLayoutConfig) (δ : FrR) (vk : Halo2VerifyingKey)
    (hf : fs.sites = Callback.sites (Callback.labels (metadata (schedule v b cs)))) :
    let s := schedule v b cs
    ∃ parts recd, Descriptor.parts (frFieldCtx δ) (Arithmetic.labels v.cs)
        (metadata s) (actual s n vk) = .ok parts ∧
      Direct.record (layout s n vk cfg) gs parts fs = .ok recd ∧
      (metadata s).protocol.quotient.gates = gs.length := by
  let s := schedule v b cs
  let d := layout s n vk cfg
  obtain ⟨parts,hp⟩ := physical_parts hi δ vk
  change Descriptor.parts (frFieldCtx δ) (Diagnostics.cs v.cs)
    (metadata s) (actual s n vk) = .ok parts at hp
  have hc := Qvm.Trace.counts hp
  have hn := (Qvm.Trace.bounded hi (needed s)).unique
  have hl : Record.LayoutData d parts := by
    refine ⟨hc.columns.symm,?_,rfl,rfl⟩
    change (sortedNats (metadata s).simpleSelectorCols).Nodup
    rw [sortedNats,List.nodup_mergeSort]
    exact hn
  rw [←Diagnostics.compile v.cs] at hg
  obtain ⟨recd,hr⟩ := Record.finish hl hp hg hf
  have hlen : parts.gates.length = gs.length := by
    simpa only [Qvm.Selector.names,List.length_map] using
      congrArg List.length (Record.selectors hp hg)
  exact ⟨parts,recd,hp,hr,hc.gates.symm.trans hlen⟩

#assert_axioms record [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
