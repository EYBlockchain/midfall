import Midfall.Compiler.Coverage.SyntaxStageReachArrivalDecoded

/-! The carried point decoder succeeds on the actual instance words before reading the proof. -/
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

open YulSemantics (hoist)
open Syntax.Access Permissions
open Syntax.Envelope

variable {key : Option (List UInt8)} {fs : Funs} {whole : Source.Body} {xs : Vars} {heap : Heap}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}
    {v : Decider.Variant} {fuel : Nat} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

open Vm.Execution (vkBase)
open Decider (routineCheck functions preload carryCode parsing afterRows afterKey)

namespace Invocation
open Decider
open Source (Body Verifier)
open Midfall.Yul.Bridge (Dialect)
open YulSemantics (FunEnv VEnv ExecStmts)
open Midfall.Lowering.Stage (Decoded SnapXcript)
open Solidity (top fresh)
open Weights (memory outVars)
open Direct (word)
open Backend (product gas)

variable {pin : Evaluator.Pin} {job : Decider.Build} {ver : Verifier} {C : Decider.Context}
    {addr : U256} {qe : Option U256} {cd src : Bytes}
    {s u s₀ : EvmState} {z : Decider.Variant}
    {V : Parser.Concrete} {alg : Solidity.LinearRead G₁z} {es : Direct.Terms r}

open DeciderRequest.Bootstrap (Rendered)
open Midfall.Yul.Bridge (Obs)
open Solidity (At mainBlock front)
variable {ext : Generator.QuotientExternal} {plan : Generator.PlannedQuotient}
    {resp : CallResponse} {o : Obs}

namespace Arrival
open Backend.F1 (Guard)
variable {iw : Array Word256} {ms : List (Msg (Fr r) G₁z)}
    {inst : Array (Fr r)} {d : Guard} {i : Nat} {s₁ s₂ : EvmState}
    {x : SnapXcript r G₁z} {t₁ t₂ t₃ : Transcript} {c : ExternalCalls}

theorem Packet.read (h : Packet gi B cd i ms iw inst d)
    (st : Stages fuel gi B)
    (hf : Routines gi B (top (callsOf product) gas whole)) (laws : Works gi)
    (load : Loaded (renderOf gi B.base.output) cd s₀ s) (hh : Batch.useHash s₀)
    (addr : U256) (qe : Option U256) :
    let R := renderOf gi B.base.output
    ∃ t, Step whole (live addr qe) s (carryCode R) (entered R addr qe) t ∧
      t.env = s₀.env ∧ Parser.Env cd t ∧ Parser.Key R.plan t ∧ Held gi B iw t := by
  let R := renderOf gi B.base.output
  have ha := h.carried
  have hs : Batch.useHash s := by rw [Batch.useHash,load.env]; exact hh
  have hw : iw = words gi B cd := Accumulator.decoded h.decoded.1
  have hin : Accumulator.Raw R.plan i s iw := by
    rw [hw]
    exact Accumulator.raw load.calldata ha.length.symm R.plan
  have hx := Accumulator.execute ha.decode (hf.carried i ha) hf.parser.fail
    laws.codec.toG1CodecLaws laws.precompiles (live_r addr qe) (live_success addr qe) hin
  have hp : R.cfg.accumulator.isSome = true := by
    change gi.cfg.accumulator.isSome = true
    rw [ha.encoding]; rfl
  have hguard : carryCode R = Accumulator.guardCode := by unfold Decider.carryCode; rw [hp,ite_eq_left rfl]
  rw [ha.decode.body] at hx
  rcases hx with ⟨off,_⟩|⟨acc,u,read,run,F,stored⟩
  · obtain ⟨_,hon⟩ := h.point
    cases off.symm.trans hon
  · have kept : Held gi B iw u := by
      intro _ _
      refine ⟨acc,⟨_,ha.encoding,read⟩,?_,stored.left,stored.right⟩
      exact (F.digest ha.decode.layout st.middle.layout.keySize).trans load.digest
    have ht : Batch.useHash u := by rw [Batch.useHash,F.env]; exact hs
    have key : Parser.Key R.plan u := (F.key ha.decode.layout).trans load.key
    have hstart : entered R addr qe =
        Accumulator.after (c := callsOf product) (gas := gas) (live addr qe) := by
      unfold Decider.entered; rw [hp]; rfl
    refine ⟨u,?_,F.env.trans load.env,⟨by rw [F.env,load.calldata],ht⟩,key,kept⟩
    rw [hstart,hguard]
    exact run
end Arrival
end Invocation

#assert_axioms Invocation.Arrival.Packet.read [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
