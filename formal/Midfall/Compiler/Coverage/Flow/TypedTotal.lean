import Midfall.Compiler.Coverage.Flow.TypedComplete

/-! End-to-end existence for typed Direct planning on both input adapters, shared by literal and optimized output. -/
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

theorem generated_wide (h : Advertised t q) (hd : q.Denotes t gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (hs : Payload.Sites gi.vk b cs)
    (he : gi.flags.externalQuotient = false) :
    ∃ o cfg, Direct.generate (P := pairingC) gi true = .ok o ∧
      Payload.Realized gi b cs cfg o.result ∧ Relative.Frame gi b cs cfg o.result ∧
      Direct.Specific o :=
  complete hi hs (Payload.widened h hd) (Qvm.Artifact.wide h hd) he (h.vkDirect hd _)
    (h.fingerprint hd _)

theorem generated (h : BaseAdvertised c x)
    (hi : Initial x.key x.instances b cs) (hs : Payload.Sites x.key b cs) :
    ∃ o cfg, Direct.generate (P := pairingC) x.input true = .ok o ∧
      Payload.Realized x.input b cs cfg o.result ∧ Relative.Frame x.input b cs cfg o.result ∧
      Direct.Specific o :=
  complete (gi := x.input) hi hs (Payload.pinned x) (Qvm.Artifact.base x) rfl (h.vkDirect _)
    (h.fingerprint _)

#assert_axioms generated_wide [propext, Classical.choice, Quot.sound] native []
#assert_axioms generated [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
