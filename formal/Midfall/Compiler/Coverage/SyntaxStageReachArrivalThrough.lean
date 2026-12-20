import Midfall.Compiler.Coverage.SyntaxStageReachArrivalRows

/-! Reach the actual generated numerator with its parsed operands even when the final pairing will fail. -/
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

theorem Rows.operands (h : Rows gi B ms iw inst V s u x es) :
    Operands gi B (memory u) u x.alg :=
  ⟨h.ready.live,h.ready.weights,h.ready.source,h.ready.xval⟩

theorem Rows.terms (h : Rows gi B ms iw inst V s u x es) :
    B.native gi (memory u) = .ok es := h.ready.native.trans h.values

theorem Packet.throughRows
    (p : Packet gi job.bundle cd i ms iw inst d)
    (h : Built fuel gi t job ver) (laws : Works gi)
    (hi : Installed job.out t.pin C) :
    let R := job.render gi
    let s := fresh C.world cd
    let main := program gi job.bundle job.variant
    Step (abi R) [] s (abi R) [] s ∧
    ∃ V u before x es, Step main (locals C.authorized C.evaluator) s (through gi job.bundle) V u ∧
      u.env = s.env ∧ VEnv.get (D:=localDialect) V "quotientEvaluator" =
        VEnv.get (D:=localDialect) (locals C.authorized C.evaluator) "quotientEvaluator" ∧
      Rows gi job.bundle ms iw inst V before u x es := by
  obtain ⟨first,t,run,load⟩ := p.preload h laws hi
  have hr := routines_ok (c := callsOf product) (gas := gas) h.source.routines
  rw [h.source.second] at hr
  obtain ⟨w,hc,hp,env,key,hk⟩ := p.read h.stages hr laws load rfl C.authorized C.evaluator
  obtain ⟨V,u,before,x,es,hrd,henv,hq,rows⟩ := p.rows h.engine h.stages hr h.parser
    laws env key load.eligible hk C.authorized C.evaluator
  exact ⟨first,V,u,before,x,es,Sequence.append run (Sequence.append hc hrd),henv.trans hp,hq,rows⟩

theorem Packet.door
    (p : Packet gi job.bundle cd i ms iw inst d)
    (h : Built fuel gi (.external pin) job ver) (laws : Works gi)
    (hi : Installed job.out (some pin) C) (hq : C.evaluator = some addr)
    (rendered : Rendered gi job pin src) :
    ∃ V u alg es, Door gi job pin C addr cd ver V u alg es := by
  obtain ⟨first,V,s,_,x,es,body,hs,hv,rows⟩ := p.throughRows h laws hi
  obtain ⟨ext,plan,_,cert,_⟩ := rendered.checked
  obtain ⟨u,run,hu,hoper,hnat⟩ := reachGuard h cert rows.operands rows.terms
    (program gi job.bundle job.variant) V
  have net := h.network laws hi
  refine ⟨V,u,x.alg,es,?_,?_,hoper,hnat,hu.trans hs,?_,?_⟩
  · rw [h.source.first]
    exact net.run first
  · rw [h.source.second]
    exact net.run (Sequence.append body run)
  · have hp := hi.atCall cd
    rw [hq] at hp
    rw [hu,hs]
    exact hp
  · rw [hq] at hv
    exact hv
end Arrival
end Invocation

#assert_axioms Invocation.Arrival.Rows.operands [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.Arrival.Rows.terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.Arrival.Packet.throughRows [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.Arrival.Packet.door [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
