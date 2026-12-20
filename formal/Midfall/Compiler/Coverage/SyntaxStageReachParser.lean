import Midfall.Compiler.Coverage.SyntaxStageDelivery
import Midfall.Compiler.DeciderRequest.Deploy

/-! Recover the live quotient input from the actual successful parser and weight execution. -/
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


abbrev localDialect := Dialect (callsOf product) gas

abbrev Step (whole : Body) (V : Parser.Concrete) (s : EvmState) (p : Body)
    (W : Parser.Concrete) (u : EvmState) :=
  ExecStmts localDialect (top (callsOf product) gas whole) V s p W u .normal

abbrev Works (gi : DeciderRequest.Model) :=
  Release.BackendLaws gi product gas

def readPart (gi : DeciderRequest.Model) (B : Bundle) :=
  let R := renderOf gi B.base.output
  R.slice .transcriptParser ++ Weights.closed R.consts R.pv

theorem reachOperands
    (h : Engine fuel gi t B z) (st : Stages fuel gi B)
    (hf : Routines gi B (top (callsOf product) gas whole))
    (ok : readCheck fuel (renderOf gi B.base.output) = true)
    (laws : Works gi)
    (env : Parser.Env cd s) (key : Parser.Key B.base.output.out.plan s)
    (eligible : Solidity.Eligible (renderOf gi B.base.output) cd)
    (raw : Raw gi B.base.output cd) (addr : U256) (qe : Option U256) :
    ∃ V u alg es,
      Step whole (entered (renderOf gi B.base.output) addr qe) s (readPart gi B) V u ∧
      u.env = s.env ∧ VEnv.get (D:=localDialect) V "quotientEvaluator" =
        VEnv.get (D:=localDialect) (locals addr qe) "quotientEvaluator" ∧
      Operands gi B (memory u) u alg ∧ B.native gi (memory u) = .ok es := by
  let R := renderOf gi B.base.output
  have ⟨ms,iw,inst,hd,hi,_⟩ := raw
  have decoded : Decoded R cd ms iw inst := ⟨hd,hi⟩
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
    obtain ⟨_,_,_,reads⟩ := w.native
    have hn : inst.size = (viewOf gi B.base).numInstances :=
      (LoweringV3.TranscriptRows.decoded_inst_size decoded).trans h.positions.2.1.symm
    obtain ⟨u,hw,ready⟩ := Middle.prepare_from h.resolved h.suitable st.middle hf.weights V
      hr hon reads hn hi hm hp
    cases heq : Weights.identities gi.E.delta gi.vk x.trace x.alg with
    | error e => exact (linear_error decoded reads (Middle.linearize_error heq) raw).elim
    | ok es =>
      exact ⟨outVars V,u,x.alg,es,Sequence.append run hw,ready.frame.env.trans hs.env,hv,
        ⟨ready.live,ready.weights,ready.source,ready.xval⟩,ready.native.trans heq⟩
  · exact (bad fields).elim

end Invocation

#assert_axioms Invocation.reachOperands [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
