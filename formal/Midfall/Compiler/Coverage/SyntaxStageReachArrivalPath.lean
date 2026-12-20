import Midfall.Compiler.Coverage.SyntaxStageReachArrivalQuotient
import Midfall.Compiler.Coverage.Vm.LastReject

/-! Execution from the parsed first block through every normal stage to the final invocation. -/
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

def beforePair (gi : DeciderRequest.Model) (job : Decider.Build) :=
  through gi job.bundle ++ (job.variant.code gi job.bundle ++ (job.render gi).slice .pcs)

theorem splitMain (h : Built fuel gi t job ver) :
    mainBlock ver = beforePair gi job ++ ending (job.render gi) := by
  rw [h.source.second]
  unfold beforePair program afterKey parsing afterRows Decider.suffix through readPart
  simp only [List.append_assoc]

/-- The state recording the last call is reached after normal execution
of the entire preceding fragment of the parsed verifier. -/
structure Path (gi : DeciderRequest.Model) (job : Decider.Build)
    (C : Decider.Context) (cd : Bytes) (ver : Verifier) (iw : Array Word256)
    (d : Guard) (V : Parser.Concrete) (w u v : EvmState) : Prop where
  entry : Open job C (front ver) [] (fresh C.world cd) (front ver) [] (fresh C.world cd)
  split : mainBlock ver = beforePair gi job ++ ending (job.render gi)
  prior : Open job C (mainBlock ver) (locals C.authorized C.evaluator) (fresh C.world cd)
    (beforePair gi job) V u
  final : LastCall (job.render gi) iw d (top (callsOf product) gas (mainBlock ver)) V w u v

theorem Packet.path
    (p : Packet gi job.bundle cd i ms iw inst d)
    (h : Built fuel gi t job ver) (laws : Works gi)
    (hi : Installed job.out t.pin C) :
    ∃ V w u v, Path gi job C cd ver iw d V w u v := by
  obtain ⟨first,V,s,before,x,es,body,hs,hv,a⟩ := p.throughRows h laws hi
  have hr := routines_ok (c := callsOf product) (gas := gas) h.source.routines
  have he : job.files.evaluator = job.variant.evaluator := by
    rw [h.emitted]
    exact (file_roles ..).1
  have hp := h.engine.selected.pin
  have hi' : Installed job.out job.variant.pin C := hp.symm ▸ hi
  have avail := availability (gas := gas) h.source he hi' (can_sample job.variant.pin _) product cd
  rw [h.source.second] at hr avail
  have av := avail.next (W := V) hs hv
  obtain ⟨w,u,v,exe,pcs,call⟩ := a.toFinal p h.engine h.stages hr laws av
  have net := h.network laws hi
  refine ⟨V,w,u,v,?_,splitMain h,?_,?_⟩
  · rw [h.source.first]
    exact net.run first
  · rw [h.source.second]
    exact Sequence.append (net.run body) (Sequence.append exe (net.run pcs))
  · rw [h.source.second]
    exact call
end Arrival
end Invocation

#assert_axioms Invocation.Arrival.splitMain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.Arrival.Packet.path [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
