import Midfall.Compiler.Coverage.SyntaxStageReachAnswer

/-! Bind the third-file observation and unpacked reply to every full verifier run on the accepted calldata. -/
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


/-- What the same parsed verifier does after consuming its evaluator answer. -/
def Continues (gi : DeciderRequest.Model) (job : Decider.Build) (C : Decider.Context)
    (cd : Bytes) (ver : Verifier) (V : Parser.Concrete) (u : EvmState) (o : Obs) :=
  ∃ x, At (top (sourceCalls product job.files C) gas (mainBlock ver))
    (fresh C.world cd) V u (Evaluator.linear job.out ++ Decider.suffix (job.render gi)) x ∧
    o = Solidity.finish x

theorem Door.continues
    (h : Built fuel gi (.external pin) job ver)
    (laws : Works gi) (hi : Installed job.out (some pin) C) (hw : C.world.callvalue = 0)
    (raw : Raw gi job.out cd)
    (rend : Rendered gi job pin src)
    (hd : Door gi job pin C addr cd ver V s alg es)
    (ev : PinnedCall.Evidence gi job pin C addr src s es ext plan resp o)
    (hr : Open job C (mainBlock ver) V s (callerBody job ext pin) V u)
    (obs : Obs) :
    Decider.Run product gas job.files C cd obs ↔ Continues gi job C cd ver V u obs := by
  let c := sourceCalls product job.files C
  have hn := h.network laws hi
  rw [acceptedAssembly h hw raw]
  unfold Continues
  apply exists_congr
  intro x
  apply and_congr_left'
  rw [sequence_iff h.source,← h.source.first,← h.source.second]
  rw [seq_normal hn.calls hn.gasFn hd.first]
  have pre := Sequence.append hd.second hr
  have eq := Door.split h rend ev
  conv_lhs => arg 5; rw [eq]
  exact At.step _ hn.calls hn.gasFn pre

structure Consumed (gi : DeciderRequest.Model) (job : Decider.Build) (pin : Evaluator.Pin)
    (C : Decider.Context) (addr : U256) (cd src : Bytes) (ver : Verifier)
    (V : Parser.Concrete) (s u : EvmState) (alg : Solidity.LinearRead G₁z) (es : Direct.Terms r)
    (ext : Generator.QuotientExternal) (plan : Generator.PlannedQuotient)
    (resp : CallResponse) (o : Obs) : Prop where
  reached : Door gi job pin C addr cd ver V s alg es
  external : PinnedCall.Evidence gi job pin C addr src s es ext plan resp o
  caller : Open job C (mainBlock ver) V s (callerBody job ext pin) V u
  unpacked : Evaluator.Unpacked (Evaluator.ports job.out.out.plan ext) s u resp
  continuation : ∀ obs, Decider.Run product gas job.files C cd obs ↔
    Continues gi job C cd ver V u obs

def Outsourced (gi : DeciderRequest.Model) (job : Decider.Build) (pin : Evaluator.Pin)
    (C : Decider.Context) (addr : U256) (cd src : Bytes) : Prop :=
  ∃ ver V s u alg es ext plan resp o,
    Consumed gi job pin C addr cd src ver V s u alg es ext plan resp o

theorem outsourced (h : Built fuel gi (.external pin) job ver) (laws : Works gi)
    (hi : Installed job.out (some pin) C) (hq : C.evaluator = some addr)
    (hw : C.world.callvalue = 0)
    (rend : Rendered gi job pin src)
    (raw : Raw gi job.out cd) :
    Outsourced gi job pin C addr cd src := by
  have he : job.files.evaluator = some src := by rw [rend.files]; rfl
  obtain ⟨V,s,alg,es,hd⟩ := reachDoor h laws hi hq rend raw
  obtain ⟨ext,plan,resp,o,ev⟩ := PinnedCall.reach h he hd.operand hd.native hd.pinned hq
    (hi.separate _ hq)
  obtain ⟨u,run,unpacked⟩ := hd.response ev
  exact ⟨ver,V,s,u,alg,es,ext,plan,resp,o,hd,ev,run,unpacked,
    Door.continues h laws hi hw raw rend hd ev run⟩

end Invocation

#assert_axioms Invocation.Door.continues [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.outsourced [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
