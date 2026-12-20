import Midfall.Compiler.Coverage.SyntaxStageReachArrivalThrough
import Midfall.Compiler.Coverage.Vm.LastCall

/-! Exact PCS completion fixes both MSM outputs and reaches the live two-pair call. -/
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

variable {qs : Array (VerifierQuery (Fr r) G₁z)}

theorem Packet.noOpeningError
    (p : Packet gi B cd i ms iw inst d)
    (reads : Parser.Reads (renderOf gi B.base.output) inst ms x t₁ t₂ t₃)
    (hl : Middle.linearize gi x = .ok qs)
    (e : Fault) (he : Opening.native gi qs t₂ = .error e) : False := by
  have equal := (prep_result reads).symm.trans p.native
  have hv := (congrArg (fun q => Decider.finish (Compare.resume gi t₂ q)) hl).symm.trans equal
  have bad : (Except.error (Compare.openingError e) : Except Fault Guard) = .ok d :=
    (congrArg (fun q => Decider.finish (Except.mapError Compare.openingError q)) he).symm.trans hv
  cases bad

theorem Rows.toPcs
    (a : Rows gi B ms iw inst V s u x es)
    (p : Packet gi B cd i ms iw inst d)
    (h : Engine fuel gi t B z) (st : Stages fuel gi B)
    (hf : Routines gi B (top (callsOf product) gas whole)) (laws : Works gi)
    (hl : Middle.linearize gi x = Middle.collect gi B x es)
    (output : Middle.Delivered gi B x es s u s₁)
    (held : Held gi B iw s₁) (hh : Batch.useHash s₁) :
    let R := renderOf gi B.base.output
    ∃ t v, Step whole V s₁ (R.slice .pcs) V t ∧
      LastCall R iw d (top (callsOf product) gas whole) V s₁ t v := by
  obtain ⟨_,_,_,reads⟩ := a.reads
  have hc := laws.codec.toG1CodecLaws
  have he := laws.precompiles
  have hr := a.prime
  have hon := a.live
  obtain ⟨qs,hqs,success|failure⟩ := Opening.execute_pcs st.opening hc he st.parser.bits
    a.bound reads output.live hf.inverse hr hon
  · obtain ⟨d',t,hp,run,pair⟩ := success
    have hprep := prepared reads (hl.trans hqs) hp
    have eq := Except.ok.inj (hprep.symm.trans p.native)
    subst d'
    have keep : Held gi B iw t := held.after fun _ car =>
      Accumulator.Carry.pcs car.pcs st.opening hc he laws.functional a.bound reads output.live
        hf.inverse hr hon run
    have hh' : Batch.useHash t := by rw [Batch.useHash,pair.env]; exact hh
    obtain ⟨v,hv⟩ := LastCall.reach h.toFits p.carried hf.final hc he p.native keep
      pair output.key hh' hr hon
    exact ⟨t,v,run,hv⟩
  · obtain ⟨e,_,_,_,off,_⟩ := failure
    exact (p.noOpeningError reads (hl.trans hqs) e off).elim
end Arrival
end Invocation

#assert_axioms Invocation.Arrival.Packet.noOpeningError [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.Arrival.Rows.toPcs [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
