import Midfall.Compiler.Coverage.Vm.WideTrace

/-! The actual source reaches the recorded batched query and both calls consume their generated evaluator reply. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

open Backend.F1 (Guard)
open Midfall.LoweringW (accFinalCheck)
open Invocation.Arrival (Packet Path)
open WidenedWitness (Replay context)
variable {b : Bool} {t : Decider.Target} {d : Guard} {job : Decider.Build}
  {fuel : Nat} {ver : Source.Verifier} {V : Parser.Concrete} {s u v : EvmState}
open Backend (product gas)
open Solidity (top mainBlock fresh)
open Midfall.Yul.Bridge (Obs)
open YulSemantics (FunEnv VEnv ExecStmts)

abbrev Route (t : Decider.Target) (job : Decider.Build) (b : Bool)
    (ver : Source.Verifier) (d : Guard) (V : Parser.Concrete) (s u v : EvmState) :=
  Path (model t) job (context t job) (calldata b) ver ((instances b).map frWord) d V s u v

def response (t : Decider.Target) (job : Decider.Build) (b : Bool) (v : EvmState) :=
  Solidity.finish (Final.observed (fresh (context t job).world (calldata b))
    (Final.layout job.out.out.plan) v b)

theorem Outer.request (e : Outer t b d) (p : Route t job b ver d V s u v) :
    Final.input (Final.layout job.out.out.plan) v = (reference b).batched :=
  Wide.Trace.request e p

theorem Outer.path (e : Outer t b d)
    (h : Decider.Built fuel (model t) t job ver)
    (r : Replay fuel (model t) t job (sample true) (sample false)) :
    ∃ V s u v, Route t job b ver d V s u v ∧
      ∀ o, Decider.Run product gas job.files (context t job) (calldata b) o ↔
        o = response t job b v :=
  Wide.Trace.path e h r

theorem PinnedRun.both {a : Decider.Build} {r : Delivery.Receipt} {src : Bytes}
    (h : PinnedRun a r src) (b : Bool) :
    Invocation.Outsourced (model WidenedWitness.pinned) a WidenedWitness.testPin
      (context WidenedWitness.pinned a) WidenedWitness.evaluatorAddress (calldata b) src := by
  obtain ⟨_,hb⟩ := h.delivered.evidence.certified.built
  obtain ⟨_,e⟩ := outer WidenedWitness.pinned b
  obtain ⟨_,p⟩ := e.packet hb h.replay
  exact p.outsourced hb h.replay.backend h.replay.installed rfl rfl h.rendered

#assert_axioms Outer.request [propext, Classical.choice, Quot.sound] native []
#assert_axioms Outer.path [propext, Classical.choice, Quot.sound] native []
#assert_axioms PinnedRun.both [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
