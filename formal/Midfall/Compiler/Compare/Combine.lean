import Midfall.Compiler.Compare.Suffix

/-! Compose the middle execution and the native comparison with the
opening result. The only extra continuation needed at this cut is the
opening result for the specific query reached by the parser. -/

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

theorem instance_size (cert : Stamped gi m b) (hd : Decoded (renderOf gi b.base.output) cd ms iw inst) :
    inst.size = (viewOf gi b.base).numInstances :=
  (LoweringV3.TranscriptRows.decoded_inst_size hd).trans cert.source.positions.2.1.symm

theorem exact_of_pcs (cert : Stamped gi m b)
    (last : Final.check b.base.output = true)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (world : WorldEq s₀ s) (hg : gas.Functional)
    (hc : Middle.Checked gi b)
    (addr : U256) (V : VEnv (Dialect (callsOf product) gas))
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (hd : Decoded (renderOf gi b.base.output) cd ms iw inst)
    (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hi : Weights.Instances s ((viewOf gi b.base).proofLayout.proofEnd+32) inst.toList)
    (hm : TranscriptMemory gi.vk b.base.output.out.plan x.trace x.alg s)
    (hp : Middle.ParserLive gi.E.g1 b.base.output.out.plan x s)
    (openings : ∀ es before t,
      Opening.Live gi.E.g1 P.g₁ gi.vk b.base.output x.trace x.alg es (Opening.tailOf x.r) before t →
      Opening.ResultOf product gas gi b x es t₂ t₃
        (scope (callsOf product) gas gi b.base addr) (outVars V) t) :
    let R := renderOf gi b.base.output
    Exact s₀ (At (scope (callsOf product) gas gi b.base addr) s₀ V s
      (Middle.body gi b ++ (R.slice .pcs ++ (R.slice .finalPairing ++ R.slice .traceReturn)))) (LeanAccepts R keccak256 cd) := by
  let R := renderOf gi b.base.output
  have hn := instance_size cert hd
  have hsize : inst.size < 2^31 := hn.trans_lt hc.weights.fits.size
  have shape := cert.source.common.shape
  have dims := h.dimensions shape.wf shape.instShape.1 cert.suitable.2.1 hsize
  have he := Middle.cut cert hc addr V hr hon h dims hn hi hm hp hg s₀
    (R.slice .pcs ++ (R.slice .finalPairing ++ R.slice .traceReturn))
  cases hi' : Weights.identities gi.E.delta gi.vk x.trace x.alg with
  | error err =>
    rw [hi'] at he
    obtain ⟨_,hl,hrevert⟩ := he
    exact hrevert.exact _ (linear_error hd h hl)
  | ok es =>
    rw [hi'] at he
    obtain ⟨_,hl,u,t,hout,rest⟩ := he
    have hs := suffix_exact cert last holds world hg (Middle.kept_locals hr hon).2 hd h hl hout
      (openings es u t hout.live)
    exact hs.congr _ rest Iff.rfl

#assert_axioms instance_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms exact_of_pcs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compare

