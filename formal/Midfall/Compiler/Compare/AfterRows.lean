import Midfall.Compiler.Compare.Combine
import Midfall.Compiler.Compare.Inverse
import Midfall.Compiler.Middle.Saved
import Midfall.Compiler.Release

/-! Transfer the parser's live rows through the checked middle and
the entire opening and pairing suffix. The PCS correctness lemma is
passed explicitly to separate the opening proof from this composition. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compare

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Solidity (Bundle Stamped Protected viewOf Mode At Exact Rejects scope)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
    {b : Bundle} {x : SnapXcript r G₁} {cd : Bytes} {ms : List (Msg FrR G₁)} {inst : Array FrR}
    {t₁ t₂ t₃ : Transcript}


variable {iw : Array Word256} {d : DualMSM FrR G₁ G₂ Gₜ} {qs : Array (VerifierQuery FrR G₁)}
    {e : Fault} {es : Direct.Terms r}

open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect WorldEq)
open YulSemantics (ExecStmts FunEnv VEnv)
open Direct (word)
open Weights (TranscriptMemory outVars)

variable [DecidableEq G₂] {s₀ s u t : EvmState} {gas : ExternalGas} {product : PairingProduct}
  {f : FunEnv (Dialect (callsOf product) gas)} {V : VEnv (Dialect (callsOf product) gas)}
  {addr : U256}
open Solidity (Released)
open Midfall.Generator.PlanNew (pn)
variable {fuel : Nat}


def PcsStep (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) (product : PairingProduct)
    (gas : ExternalGas) : Prop :=
  ∀ {inst ms x t₁ t₂ t₃ es u t} {f : FunEnv (Dialect (callsOf product) gas)}
    {V : VEnv (Dialect (callsOf product) gas)},
    Opening.check gi.vk b.base.output b.reads ((renderOf gi b.base.output).slice .pcs) = true →
    G1CodecLaws gi.E.g1 → Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product →
    gi.E.field.numBits = 255 → inst.size < 2^31 →
    Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃ →
    Opening.Live gi.E.g1 P.g₁ gi.vk b.base.output x.trace x.alg es (Opening.tailOf x.r) u t →
    Opening.HasInverse f (Opening.scratch b.base.output.out.plan) →
    V.get "r" = some (word r) → V.get "success" = some 1 →
    Opening.ResultOf product gas gi b x es t₂ t₃ f V t

theorem after_rows (h : Released fuel gi m b)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hc : G1CodecLaws gi.E.g1) (hg : gas.Functional)
    (V : VEnv (Dialect (callsOf product) gas))
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (addr : U256) (world : WorldEq s₀ s)
    (w : Parser.Witness (renderOf gi b.base.output) cd ms iw inst x)
    (calldata : s.env.calldata = cd.data.toList)
    (key : bytesAt s (pn b.base.output.out.plan.memory.vkMptr)
      b.base.output.out.plan.vk.len = b.base.output.out.plan.vk.bytes)
    (saved : Parser.Saved gi.E.g1 cd s.memory (Middle.rows gi.vk b.base.output.out.plan x))
    (step : PcsStep gi b product gas) :
    let R := renderOf gi b.base.output
    Exact s₀ (At (scope (callsOf product) gas gi b.base addr) s₀ V s
      (Middle.body gi b ++ (R.slice .pcs ++ (R.slice .finalPairing ++ R.slice .traceReturn)))) (LeanAccepts R keccak256 cd) := by
  obtain ⟨t₁,t₂,t₃,reads⟩ := w.native
  have h3 := w.truncation
  rw [h.parser.bits] at h3
  obtain ⟨hm,hp⟩ := Middle.saved saved key calldata h3 h.parser.fits.1
  have hi := Parser.inst_read w.decoded calldata
  have hn : inst.size < 2^31 := (instance_size h.toStamped w.decoded).trans_lt
    h.middle.weights.fits.size
  have hv := Middle.kept_locals hr hon
  refine exact_of_pcs h.toStamped h.final holds world hg h.middle addr V hr hon w.decoded
    reads hi hm hp ?_
  intro es u t live
  exact step h.opening hc holds h.parser.bits hn reads live
    (has_inverse h.toStamped addr h.scratch) hv.1 hv.2

#assert_axioms after_rows [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compare

