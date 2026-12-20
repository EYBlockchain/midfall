import Midfall.Compiler.Coverage.Flow.TypedSpecific
import Midfall.Compiler.Coverage.Flow.TypedBuilt

/-! Successful Direct generation is a consequence of the inputs, shared sites and inline settings. -/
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

theorem complete (hi : Initial gi.vk gi.cfg.numInstances b cs) (hs : Payload.Sites gi.vk b cs)
    (h : Payload.Ground gi) (ht : Qvm.Artifact.Settings gi)
    (he : gi.flags.externalQuotient = false)
    (hk : ∀ ts, generateVkDirect (P := pairingC) gi.codecs (buildOf gi b cs) ts =
      .ok (Vk.direct (buildOf gi b cs) ts))
    (hf : srsFingerprint gi.codecs (buildOf gi b cs) = .ok fp) :
    ∃ o cfg, Direct.generate (P := pairingC) gi true = .ok o ∧
      Payload.Realized gi b cs cfg o.result ∧ Relative.Frame gi b cs cfg o.result ∧
      Direct.Specific o := by
  let s := schedule gi.vk b cs
  have ha : ConstraintSystemMeta.new Features.solidity gi.vk.cs gi.cfg.numCommittedInstances =
      .ok s.metadata := by rw [h.single]; exact hi.meta
  obtain ⟨gs,hg,_⟩ := gate_coverage hi.key.terms
  obtain ⟨cfg,db,hp⟩ := planned hi ht hg
  obtain ⟨out,jobs,hm,hb,hv⟩ := hp.verifier hi ht h he hg fp
  let l := candidate gi b cs gs cfg db
  let o := product l db fp out
  have ho : Direct.generate (P := pairingC) gi true = .ok o :=
    generate h.quiet he hg ha (hk (Direct.table gs)) hf hp.success hm hv
  have hr := hp.realized (o := o) hi hg rfl
  have hw := hp.frame (o := o) hi hs hg rfl
  refine ⟨o,cfg,ho,hr,hw,specific (Direct.generated ho) hw hr rfl ?_ ?_ hp.state ?_ hb⟩
  · change key gi b cs gs = Vk.direct _ (Direct.table db.gs)
    rw [hp.gates]
  · exact hp.layout.trans (layoutEq ..)
  · exact hp.expected.trans (congrArg List.length hp.gates.symm)

#assert_axioms complete [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
