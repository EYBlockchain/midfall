import Midfall.Compiler.Coverage.Flow.TypedSource
import Midfall.Compiler.Coverage.Flow.TypedPlanned

/-! The candidate realizes the allocated key and geometry used by the final verifier model. -/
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

theorem Planned.realized (hp : Planned gi b cs gs cfg db)
    (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (hg : Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList = some gs)
    (he : o.result.out.plan = candidate gi b cs gs cfg db) :
    Payload.Realized gi b cs cfg o.result := by
  have hk := measured (i := buildOf gi b cs) hi hg
  refine ⟨?_,hp.capacity,?_,?_⟩
  · unfold Payload.Shaped
    rw [he]
    exact origin ..
  · rw [he]; exact hk.key
  · rw [he]; exact hk.short

theorem Planned.frame (hp : Planned gi b cs gs cfg db)
    (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (hs : Payload.Sites gi.vk b cs)
    (hg : Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList = some gs)
    (he : o.result.out.plan = candidate gi b cs gs cfg db) :
    Relative.Frame gi b cs cfg o.result := by
  have hn := (hp.realized hi hg he).native hi hs
  have hk := measured (i := buildOf gi b cs) hi hg
  unfold Relative.Frame
  rw [he] at hn ⊢
  exact frameOf hi hk hn cfg (some db)

theorem Planned.verifier (hp : Planned gi b cs gs cfg db)
    (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (hs : Qvm.Artifact.Settings gi) (h : Payload.Ground gi)
    (he : gi.flags.externalQuotient = false)
    (hg : Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList = some gs)
    (fp : H256) :
    let l := candidate gi b cs gs cfg db
    ∃ out jobs, generateVerifierFromPlan builder (artifactInputsOf gi fp) gi.flags l = .ok out ∧
      Qvm.Artifact.Built l (.direct db.render) jobs out ∧
        Halo2Verifier.validateLayout out = .ok () := by
  have hk := measured (i := buildOf gi b cs) hi hg
  have hr := ready (vk := key gi b cs gs) (i := buildOf gi b cs) hi
    (cfg := cfg) hp.capacity.limited (some db)
  let l := candidate gi b cs gs cfg db
  obtain ⟨jobs,hj⟩ := jobsOf hi hk l.memory _ h.quiet
  obtain ⟨out,hg,hb,hv⟩ := model (db := db) hr hs hk.key h.quiet he rfl hj fp
  exact ⟨out,jobs,hg,hb,hv⟩

#assert_axioms Planned.realized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Planned.frame [propext, Classical.choice, Quot.sound] native []
#assert_axioms Planned.verifier [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
