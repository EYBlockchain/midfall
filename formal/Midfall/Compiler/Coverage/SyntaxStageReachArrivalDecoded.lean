import Midfall.Compiler.Coverage.SyntaxStageReachConsumed
import Midfall.Compiler.Backend.Poseidon.Verdict

/-! Recover the executed ABI and memory prefix directly from a decoded carried call. -/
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

/-- Exactly the conditions before the batched pairing. This criterion does
not assume any final result. -/
structure Packet (gi : DeciderRequest.Model) (B : Bundle) (cd : Bytes)
    (i : Nat) (ms : List (Msg (Fr r) G₁z)) (iw : Array Word256) (inst : Array (Fr r))
    (d : Guard) : Prop where
  method : Runtime.Method cd
  decoded : Decoded (renderOf gi B.base.output) cd ms iw inst
  native : Prepared (renderOf gi B.base.output) inst ms = .ok d
  carried : Carried gi B i
  point : ∃ acc, Accumulator.decoder (G₂ := G2fold) (Gₜ := G₁z) i gi.E.g1 iw = some acc

theorem Packet.bounds (h : Packet gi B cd i ms iw inst d) : Solidity.Bounds cd := by
  apply Solidity.bounds_of_envelope (l := (renderOf gi B.base.output).plan.proofLayout)
    (n := (renderOf gi B.base.output).cfg.numInstances) _ h.method.2
  by_contra hf
  have hd := h.decoded.1
  rw [Stage.decodeCalldata_eq_raw,Stage.rawDecode,ite_eq_right hf] at hd
  cases hd

theorem Packet.assembly (h : Packet gi job.bundle cd i ms iw inst d)
    (hb : Built fuel gi t job ver) (hw : C.world.callvalue = 0) :
    Decider.Run product gas job.files C cd o ↔
      ∃ x, Decider.assembly (sourceCalls product job.files C) gas ver C.authorized C.evaluator
        (fresh C.world cd) x ∧ o = Solidity.finish x := by
  have hd := (dispatch_iff (p := t.pin)).mpr ⟨hw,h.method.1,h.bounds⟩
  rw [hb.invoke_iff,invoke,hd]

theorem Packet.preload (h : Packet gi job.bundle cd i ms iw inst d)
    (hb : Built fuel gi t job ver) (laws : Works gi)
    (hi : Installed job.out t.pin C) :
    let R := job.render gi
    let s := fresh C.world cd
    let main := program gi job.bundle job.variant
    Step (abi R) [] s (abi R) [] s ∧
    ∃ t, Step main (locals C.authorized C.evaluator) s (Decider.preload R (functions R))
      (live C.authorized C.evaluator) t ∧ Loaded R cd s t := by
  let R := job.render gi
  let s := fresh C.world cd
  let main := program gi job.bundle job.variant
  let f := top (callsOf product) gas main
  have pre : Solidity.Call R C.authorized cd s := by
    refine ⟨h.method,rfl,⟨hi.key,rfl⟩,?_⟩
    rw [Solidity.fresh_fmp ⟨C.world,C.authorized⟩ cd]
    exact hb.engine.constants.2.2.2.2.2.2.1
  have k := hb.engine.toFits.keyFacts
  have hm := pre.method
  have hs : cd.size < 2^256 := lt_trans hm.2 (by decide)
  have he : Solidity.Eligible R cd :=
    Solidity.decoded_eligible laws.precompiles laws.codec.toG1CodecLaws.eipRoundtrip h.decoded
  obtain ⟨ha,hsize⟩ := (Accumulator.shape_iff k cd hm.1 hs).mpr he.1
  refine ⟨abi_open _ ha,?_⟩
  rcases before_key f hb.source.decls k hb.source.points hs pre.calldata pre.memory
      C.authorized C.evaluator with ⟨_,bad⟩ | ⟨u,run,fr,_⟩
  · exact (bad he.2).elim
  have hu : u.env.calldata = cd.data.toList := by rw [fr.env]; exact pre.calldata
  have hp := Accumulator.key_open f u k (live_vk C.authorized C.evaluator)
    (live_success C.authorized C.evaluator) (fr.deployed pre.key) (by rw [hu]; exact hsize)
  exact ⟨_,Sequence.append run hp,loaded k pre.calldata he fr⟩
end Arrival
end Invocation

#assert_axioms Invocation.Arrival.Packet.bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.Arrival.Packet.assembly [propext, Classical.choice, Quot.sound] native []
#assert_axioms Invocation.Arrival.Packet.preload [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
