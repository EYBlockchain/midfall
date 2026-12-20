import Midfall.Compiler.Coverage.SyntaxStageReachParser

/-! Trace both supported accumulator layouts through the actual preamble, guard, parser and weights. -/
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


theorem reachRead (st : Stages fuel gi B)
    (hf : Routines gi B (top (callsOf product) gas whole)) (laws : Works gi)
    (load : Loaded (renderOf gi B.base.output) cd s₀ s) (hh : Batch.useHash s₀)
    (raw : Raw gi B.base.output cd) (addr : U256) (qe : Option U256) :
    let R := renderOf gi B.base.output
    ∃ t, Step whole (live addr qe) s (carryCode R) (entered R addr qe) t ∧
      t.env = s₀.env ∧ Parser.Env cd t ∧ Parser.Key R.plan t := by
  let R := renderOf gi B.base.output
  have hs : Batch.useHash s := by rw [Batch.useHash,load.env]; exact hh
  rcases st.last with ⟨plain,_⟩|⟨i,ha⟩
  · have hn : R.cfg.accumulator = none := plain
    have hstart : entered R addr qe = live addr qe := by unfold Decider.entered; rw [hn]; rfl
    have hnil : carryCode R = [] := by unfold Decider.carryCode; rw [hn]; rfl
    refine ⟨s,?_,load.env,⟨load.calldata,hs⟩,load.key⟩
    rw [hstart,hnil]
    exact YulSemantics.Step.seqNil
  · have hin : Accumulator.Raw R.plan i s (words gi B cd) :=
      Accumulator.raw load.calldata ha.length.symm R.plan
    have hx := Accumulator.execute ha.decode (hf.carried i ha) hf.parser.fail
      laws.codec.toG1CodecLaws laws.precompiles (live_r addr qe) (live_success addr qe) hin
    have hp : R.cfg.accumulator.isSome = true := by
      change gi.cfg.accumulator.isSome = true
      rw [ha.encoding]; rfl
    have hguard : carryCode R = Accumulator.guardCode := by unfold Decider.carryCode; rw [hp,ite_eq_left rfl]
    rw [ha.decode.body] at hx
    rcases hx with ⟨off,_⟩|⟨_,u,_,run,F,_⟩
    · exact (bad_accumulator ha off raw).elim
    · have ht : Batch.useHash u := by rw [Batch.useHash,F.env]; exact hs
      have key : Parser.Key R.plan u := (F.key ha.decode.layout).trans load.key
      have hstart : entered R addr qe =
          Accumulator.after (c := callsOf product) (gas := gas) (live addr qe) := by
        unfold Decider.entered; rw [hp]; rfl
      refine ⟨u,?_,F.env.trans load.env,⟨by rw [F.env,load.calldata],ht⟩,key⟩
      rw [hstart,hguard]
      exact run

def through (gi : DeciderRequest.Model) (B : Bundle) :=
  let R := renderOf gi B.base.output
  preload R (functions R) ++ (carryCode R ++ readPart gi B)

theorem reachMiddle
    (h : Built fuel gi t job ver) (laws : Works gi)
    (hi : Installed job.out t.pin C)
    (raw : Raw gi job.out cd) :
    let R := job.render gi
    let s := fresh C.world cd
    let main := program gi job.bundle job.variant
    Step (abi R) [] s (abi R) [] s ∧
    ∃ V u alg es, Step main (locals C.authorized C.evaluator) s (through gi job.bundle) V u ∧
      u.env = s.env ∧ VEnv.get (D:=localDialect) V "quotientEvaluator" =
        VEnv.get (D:=localDialect) (locals C.authorized C.evaluator) "quotientEvaluator" ∧
      Operands gi job.bundle (memory u) u alg ∧ job.bundle.native gi (memory u) = .ok es := by
  let R := job.render gi
  let s := fresh C.world cd
  let main := program gi job.bundle job.variant
  have pre : Solidity.Call R C.authorized cd s := by
    refine ⟨raw_method h.engine.toFits raw, rfl, ⟨hi.key,rfl⟩,?_⟩
    rw [Solidity.fresh_fmp ⟨C.world,C.authorized⟩ cd]
    exact h.engine.constants.2.2.2.2.2.2.1
  have hr := routines_ok (c := callsOf product) (gas := gas) h.source.routines
  rw [h.source.second] at hr
  rcases Decider.prefix (top (callsOf product) gas (abi R)) (top (callsOf product) gas main)
      h.source.decls hr.parser.fail h.engine.toFits.keyFacts h.source.points
      laws.codec.toG1CodecLaws laws.precompiles pre.method pre.calldata pre.key pre.memory C.evaluator with
    ⟨_,off⟩|⟨first,rest⟩
  · exact (off raw).elim
  rcases rest with ⟨_,off⟩|⟨t,run,load⟩
  · exact (off raw).elim
  obtain ⟨p,hc,hp,env,key⟩ := reachRead h.stages hr laws load rfl raw C.authorized C.evaluator
  obtain ⟨V,u,alg,es,hrd,henv,hq,hop,hn⟩ := reachOperands h.engine h.stages hr h.parser
    laws env key load.eligible raw C.authorized C.evaluator
  exact ⟨first,V,u,alg,es,Sequence.append run (Sequence.append hc hrd),henv.trans hp,hq,hop,hn⟩

end Invocation

#assert_axioms Invocation.reachRead [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.reachMiddle [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
