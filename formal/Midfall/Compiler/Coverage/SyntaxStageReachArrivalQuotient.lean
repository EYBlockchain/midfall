import Midfall.Compiler.Coverage.SyntaxStageReachArrivalPcs

/-! Run the selected numerator in its actual source network, then reach PCS and the batched pairing. -/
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

theorem Rows.toFinal
    (a : Rows gi B ms iw inst V s u x es)
    (p : Packet gi B cd i ms iw inst d)
    (h : Engine fuel gi t B z) (st : Stages fuel gi B)
    (hf : Routines gi B (top (callsOf product) gas whole)) (laws : Works gi)
    (avail : Available B z (top c gas whole) V u) :
    let R := renderOf gi B.base.output
    ∃ w t v,
      ExecStmts (Dialect c gas) (top c gas whole) V u (z.code gi B) V w .normal ∧
      Step whole V w (R.slice .pcs) V t ∧
      LastCall R iw d (top (callsOf product) gas whole) V w t v := by
  have run := h.run (c := c) (gas := gas) (f := top c gas whole) (V := V) a.operands a.prime avail
  rw [a.terms] at run
  obtain ⟨w,exec,effect⟩ := run
  obtain ⟨_,_,_,reads⟩ := a.reads
  have dims := reads.dimensions h.input.shape.wf h.input.shape.instShape.1 h.suitable.2.1 a.bound
  have H := Middle.preserves_of_words a.ready.frame effect.toFrame effect.keep
  have values := effect.values
  rw [a.ready.y] at values
  have output := Middle.deliver_values h.key st.middle reads dims a.mem a.parser H effect.toFrame values
  have kept : Held gi B iw w := a.held.after fun _ car => Accumulator.Carry.middle car.middle H
  have hh : Batch.useHash w := by rw [Batch.useHash,H.env]; exact a.hash
  have hl := Middle.linearize_ok a.values (h.query a.ready.weights a.terms x.alg x.trace.y)
  obtain ⟨t,v,r,f⟩ := a.toPcs p h st hf laws hl output kept hh
  exact ⟨w,t,v,exec,r,f⟩
end Arrival
end Invocation

#assert_axioms Invocation.Arrival.Rows.toFinal [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
