import Midfall.Compiler.Decider.Network
import Midfall.Compiler.Middle.Ready

/-! Compose the weights and the selected arithmetic implementation with the common suffix. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {R : Render r G₁ G₂ Gₜ}
  {π cd : Bytes} {u : Array (Fr r)} {d : DualMSM (Fr r) G₁ G₂ Gₜ}

open Solidity (Bundle Mode Artifact Parameters KeyLayout Slots Suitable viewOf)
open Direct.Structured (bindings guardValid Output Bindings)
variable [DecidableEq G₂]
variable {m : Mode} {a : Artifact} {b : Bundle} {fuel : Nat}
open YulSemantics (FunEnv VEnv ExecStmts)
open Midfall.Yul.Bridge (Dialect)
open Direct (heap word)
open Vm.Execution (Live ySlot native_result nativeRows specialize)
open Direct.Structured (guardBody guard_pass guard_fail Setup)
variable {c : ExternalCalls} {gas : ExternalGas} {s t : EvmState}
  {f : FunEnv (Dialect c gas)} {V : VEnv (Dialect c gas)} {M : Vm.Memory}
  {alg : Solidity.LinearRead G₁} {es : Direct.Terms r}
open Source (Body)
variable {target : Target} {z : Variant} {p : Evaluator.Pin}
  {ext : Midfall.Generator.QuotientExternal} {src : Bytes}
open Midfall.Lowering.Stage (Decoded SnapXcript)
variable {iw : Array Word256} {ms : List (Msg (Fr r) G₁)} {inst : Array (Fr r)}
  {t₁ t₂ t₃ : Transcript} {x : SnapXcript r G₁}
  {qs : Array (VerifierQuery (Fr r) G₁)} {e : Fault} {i : Nat}
open Solidity (At Exact top)
open Midfall.Yul.Bridge (WorldEq Obs)
variable {s₀ w before : EvmState} {product : PairingProduct} {whole body : Body}
open Weights (memory outVars)
variable {middleState : EvmState}

def afterRows (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (z : Variant) : Body :=
  let R := renderOf gi b.base.output
  Weights.closed R.consts R.pv ++ (z.code gi b ++ suffix R)

/-- Join a literal, optimized or outsourced numerator to the common PCS
continuation. Only the quotient code needs an extended call environment. -/
theorem after_weights (h : Engine fuel gi target b z) (st : Stages fuel gi b)
    (net : Network product c gas) (hf : Routines gi b (top (callsOf product) gas whole))
    (hc : G1CodecLaws gi.E.g1)
    (he : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hd : Decoded (renderOf gi b.base.output) cd ms iw inst)
    (reads : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hn : inst.size < 2^31)
    (hm : Weights.TranscriptMemory gi.vk b.base.output.out.plan x.trace x.alg s)
    (hp : Middle.ParserLive gi.E.g1 b.base.output.out.plan x s)
    (hk : Held gi b iw s) (hh : Batch.useHash s)
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (avail : Available b z (top c gas whole) V middleState)
    (world : WorldEq s₀ s)
    (ready : Middle.Ready gi b x s middleState) :
    let R := renderOf gi b.base.output
    Exact s₀ (At (top c gas whole) s₀ V middleState (z.code gi b ++ suffix R))
      (Raw gi b.base.output cd) := by
  have operands : Operands gi b (memory middleState) middleState x.alg :=
    ⟨ready.live,ready.weights,ready.source,ready.xval⟩
  have run := h.run operands hr avail
  rw [ready.native] at run
  cases heq : Weights.identities gi.E.delta gi.vk x.trace x.alg with
  | error e =>
    rw [heq] at run
    obtain ⟨_,t,exec,halt⟩ := run
    exact (At.reject _ net.calls net.gasFn exec halt _).exact _
      (linear_error hd reads (Middle.linearize_error heq))
  | ok es =>
    rw [heq] at run
    obtain ⟨t,exec,effect⟩ := run
    have dims := reads.dimensions h.input.shape.wf h.input.shape.instShape.1 h.suitable.2.1 hn
    have H := Middle.preserves_of_words ready.frame effect.toFrame effect.keep
    have values := effect.values
    rw [ready.y] at values
    have output := Middle.deliver_values h.key st.middle reads dims hm hp H effect.toFrame values
    have kept : Held gi b iw t := hk.after fun _ car => Accumulator.Carry.middle car.middle H
    have hh' : Batch.useHash t := by rw [Batch.useHash,H.env]; exact hh
    have hl := Middle.linearize_ok heq
      (h.query ready.weights (ready.native.trans heq) x.alg x.trace.y)
    refine Exact.step _ net.calls net.gasFn exec (net.exact_at ?_)
    exact after_linear (V := V) h.toFits st hf.final hf.inverse hc he hd reads hn hl output
      kept hh' hr hon (world.trans H.world) net.gasFn

theorem after_rows (h : Engine fuel gi target b z) (st : Stages fuel gi b)
    (net : Network product c gas) (hf : Routines gi b (top (callsOf product) gas whole))
    (hc : G1CodecLaws gi.E.g1)
    (he : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hd : Decoded (renderOf gi b.base.output) cd ms iw inst)
    (reads : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hi : Weights.Instances s ((viewOf gi b.base).proofLayout.proofEnd+32) inst.toList)
    (hm : Weights.TranscriptMemory gi.vk b.base.output.out.plan x.trace x.alg s)
    (hp : Middle.ParserLive gi.E.g1 b.base.output.out.plan x s)
    (hk : Held gi b iw s) (hh : Batch.useHash s)
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (avail : Available b z (top c gas whole) V s) (world : WorldEq s₀ s) :
    Exact s₀ (At (top c gas whole) s₀ V s (afterRows gi b z)) (Raw gi b.base.output cd) := by
  have hn : inst.size = (viewOf gi b.base).numInstances :=
    (LoweringV3.TranscriptRows.decoded_inst_size hd).trans h.positions.2.1.symm
  have hs : inst.size < 2^31 := hn.trans_lt st.middle.weights.fits.size
  obtain ⟨u,hw,ready⟩ := Middle.prepare_from h.resolved h.suitable st.middle hf.weights V
    hr hon reads hn hi hm hp
  refine Exact.step _ net.calls net.gasFn (net.run (V := V) hw) ?_
  exact after_weights (V := outVars V) h st net hf hc he hd reads hs hm hp hk hh hr hon
    (avail.next ready.frame.env rfl) world ready

#assert_axioms after_weights [propext, Classical.choice, Quot.sound] native []
#assert_axioms after_rows [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
