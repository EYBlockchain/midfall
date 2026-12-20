import Midfall.Compiler.Coverage.SyntaxStageReachArrivalPath

/-! The unique observed result is that of this same pairing invocation and its generated return code. -/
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

open Midfall.LoweringW (accFinalCheck)
variable {v w : EvmState}

theorem Path.terminal
    (a : Path gi job C cd ver iw d V w u v)
    (net : Network product (sourceCalls product job.files C) gas) :
    let R := job.render gi
    let D := Dialect (sourceCalls product job.files C) gas
    ExecStmts D (top (sourceCalls product job.files C) gas (mainBlock ver))
      (locals C.authorized C.evaluator) (fresh C.world cd) (mainBlock ver) V
      (Final.terminal (Final.layout R.plan) v (accFinalCheck R keccak256 iw d)) .halt := by
  dsimp only
  conv => arg 5; rw [a.split]
  exact Sequence.append a.prior (net.run a.final.run)

theorem Path.verdict
    (a : Path gi job C cd ver iw d V w u v)
    (p : Packet gi job.bundle cd i ms iw inst d)
    (h : Built fuel gi t job ver) (laws : Works gi)
    (hi : Installed job.out t.pin C) (hw : C.world.callvalue = 0)
    (obs : Obs) :
    let R := job.render gi
    Decider.Run product gas job.files C cd obs ↔ obs =
      Solidity.finish (Final.observed (fresh C.world cd) (Final.layout R.plan) v
        (accFinalCheck R keccak256 iw d)) := by
  let net := h.network laws hi
  have hm := a.terminal net
  have eq (x : Obs) : Decider.assembly (sourceCalls product job.files C) gas ver
      C.authorized C.evaluator (fresh C.world cd) x ↔
      x = Final.observed (fresh C.world cd) (Final.layout (job.render gi).plan) v
        (accFinalCheck (job.render gi) keccak256 iw d) := by
    rw [sequence_iff h.source,← h.source.first,← h.source.second]
    rw [seq_normal net.calls net.gasFn a.entry]
    have step := At.done (q := []) (obs := x) (s₀ := fresh C.world cd) (fresh C.world cd)
      net.calls net.gasFn hm
    rw [List.append_nil] at step
    exact step
  rw [p.assembly h hw]
  simp only [eq]
  constructor
  · rintro ⟨_,rfl,hx⟩
    exact hx
  · exact fun hx => ⟨_,rfl,hx⟩
end Arrival
end Invocation

#assert_axioms Invocation.Arrival.Path.terminal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.Arrival.Path.verdict [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
