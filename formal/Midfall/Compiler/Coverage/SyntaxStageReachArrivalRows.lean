import Midfall.Compiler.Coverage.SyntaxStageReachArrivalCarry

/-! Carry the decoded transcript and accumulator across the parser and weights stages. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage
open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 300000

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

structure Rows (gi : DeciderRequest.Model) (B : Bundle)
    (ms : List (Msg (Fr r) G₁z)) (iw : Array Word256) (inst : Array (Fr r))
    (V : Parser.Concrete) (before u : EvmState) (x : SnapXcript r G₁z)
    (es : Direct.Terms r) : Prop where
  reads : ∃ t₁ t₂ t₃, Parser.Reads (renderOf gi B.base.output) inst ms x t₁ t₂ t₃
  bound : inst.size < 2^31
  mem : Weights.TranscriptMemory gi.vk B.base.output.out.plan x.trace x.alg before
  parser : Middle.ParserLive gi.E.g1 B.base.output.out.plan x before
  held : Held gi B iw before
  hash : Batch.useHash before
  prime : VEnv.get (D := localDialect) V "r" = some (word r)
  live : VEnv.get (D := localDialect) V "success" = some 1
  ready : Middle.Ready gi B x before u
  values : Weights.identities gi.E.delta gi.vk x.trace x.alg = .ok es

theorem Packet.noError
    (p : Packet gi B cd i ms iw inst d)
    (reads : Parser.Reads (renderOf gi B.base.output) inst ms x t₁ t₂ t₃)
    (e : Fault) (he : Middle.linearize gi x = .error e) : False := by
  have equal := (prep_result reads).symm.trans p.native
  have bad : (Except.error e : Except Fault Guard) = .ok d :=
    (congrArg (fun q => Decider.finish (Compare.resume gi t₂ q)) he).symm.trans equal
  cases bad

theorem Packet.rows
    (p : Packet gi B cd i ms iw inst d)
    (h : Engine fuel gi t B z) (st : Stages fuel gi B)
    (hf : Routines gi B (top (callsOf product) gas whole))
    (ok : readCheck fuel (renderOf gi B.base.output) = true)
    (laws : Works gi)
    (env : Parser.Env cd s) (key : Parser.Key B.base.output.out.plan s)
    (eligible : Solidity.Eligible (renderOf gi B.base.output) cd)
    (held : Held gi B iw s) (addr : U256) (qe : Option U256) :
    ∃ V u before x es,
      Step whole (entered (renderOf gi B.base.output) addr qe) s (readPart gi B) V u ∧
      u.env = s.env ∧ VEnv.get (D:=localDialect) V "quotientEvaluator" =
        VEnv.get (D:=localDialect) (locals addr qe) "quotientEvaluator" ∧
      Rows gi B ms iw inst V before u x es := by
  let R := renderOf gi B.base.output
  have decoded := p.decoded
  have fields := (Parser.fields_iff h.wire eligible laws.precompiles
    laws.codec.toG1CodecLaws).mpr ⟨ms,iw,inst,decoded⟩
  rcases read_run ok hf.parser h.positions.2.1 eligible laws.precompiles laws.codec.toG1CodecLaws
      env addr qe with ⟨_,V,t,run,hs,hr,hon,hv⟩|⟨bad,_⟩
  · obtain ⟨x,w⟩ := Parser.recover_from h.readFacts laws.codec.headline decoded
    have hn : R.pv.numInstances = R.cfg.numInstances := h.positions.2.1
    have hk := st.parser.key key hs
    have saved := st.parser.saved h.key hn key st.middle.layout.1 laws.codec.toG1CodecLaws w hs
    have h3 := w.truncation
    rw [st.parser.bits] at h3
    obtain ⟨hm,hp⟩ := Middle.saved saved hk (env.next hs).calldata h3 st.parser.fits.1
    have hi := Parser.inst_read decoded (env.next hs).calldata
    obtain ⟨a,b,c,reads⟩ := w.native
    have hn : inst.size = (Solidity.viewOf gi B.base).numInstances :=
      (LoweringV3.TranscriptRows.decoded_inst_size decoded).trans h.positions.2.1.symm
    obtain ⟨u,hw,ready⟩ := Middle.prepare_from h.resolved h.suitable st.middle hf.weights V
      hr hon reads hn hi hm hp
    cases heq : Weights.identities gi.E.delta gi.vk x.trace x.alg with
    | error e =>
      exact (p.noError reads e (Middle.linearize_error heq)).elim
    | ok es =>
      have hk := held.after fun _ car => Accumulator.Carry.parser car.parser hs
      exact ⟨outVars V,u,t,x,es,Sequence.append run hw,ready.frame.env.trans hs.env,hv,
        ⟨⟨_,_,_,reads⟩,hn.trans_lt st.middle.weights.fits.size,hm,hp,hk,(env.next hs).hash,
          hr,hon,ready,heq⟩⟩
  · exact (bad fields).elim
end Arrival
end Invocation

#assert_axioms Invocation.Arrival.Packet.noError [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.Arrival.Packet.rows [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
