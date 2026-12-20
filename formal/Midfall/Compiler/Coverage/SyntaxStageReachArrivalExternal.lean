import Midfall.Compiler.Coverage.SyntaxStageReachArrivalThrough

/-! The caller obtains and consumes a unique evaluator reply for either carried call. -/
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

theorem Packet.continues
    (p : Packet gi job.bundle cd i ms iw inst d)
    (h : Built fuel gi (.external pin) job ver)
    (laws : Works gi) (hi : Installed job.out (some pin) C) (hw : C.world.callvalue = 0)
    (rend : Rendered gi job pin src)
    (hd : Door gi job pin C addr cd ver V s alg es)
    (ev : PinnedCall.Evidence gi job pin C addr src s es ext plan resp o)
    (hr : Open job C (mainBlock ver) V s (callerBody job ext pin) V u)
    (obs : Obs) :
    Decider.Run product gas job.files C cd obs ↔ Continues gi job C cd ver V u obs := by
  have hn := h.network laws hi
  rw [p.assembly h hw]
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

theorem Packet.outsourced
    (p : Packet gi job.bundle cd i ms iw inst d)
    (h : Built fuel gi (.external pin) job ver) (laws : Works gi)
    (hi : Installed job.out (some pin) C) (hq : C.evaluator = some addr)
    (hw : C.world.callvalue = 0)
    (rend : Rendered gi job pin src) :
    Outsourced gi job pin C addr cd src := by
  have he : job.files.evaluator = some src := by rw [rend.files]; rfl
  obtain ⟨V,s,alg,es,hd⟩ := p.door h laws hi hq rend
  obtain ⟨ext,plan,resp,o,ev⟩ := PinnedCall.reach h he hd.operand hd.native hd.pinned hq
    (hi.separate _ hq)
  obtain ⟨u,run,unpacked⟩ := hd.response ev
  exact ⟨ver,V,s,u,alg,es,ext,plan,resp,o,hd,ev,run,unpacked,
    p.continues h laws hi hw rend hd ev run⟩
end Arrival
end Invocation

#assert_axioms Invocation.Arrival.Packet.continues [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.Arrival.Packet.outsourced [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
