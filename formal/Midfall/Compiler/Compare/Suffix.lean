import Midfall.Compiler.Compare.Classification
import Midfall.Compiler.Middle.Cut
import Midfall.Compiler.Final.Exact

/-! Compare native PCS rejection or final acceptance to every target
observation. The suffix executes in the real hoisted scope with the
same rollback state that the Solidity wrapper used. -/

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

theorem suffix_exact (cert : Stamped gi m b)
    (last : Final.check b.base.output = true)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (world : WorldEq s₀ s) (hg : gas.Functional)
    (hon : V.get "success" = some 1)
    (hd : Decoded (renderOf gi b.base.output) cd ms iw inst)
    (h : Parser.Reads (renderOf gi b.base.output) inst ms x t₁ t₂ t₃)
    (hl : Middle.linearize gi x = Middle.collect gi b x es)
    (output : Middle.Delivered gi b x es s u t)
    (pcs : Opening.ResultOf product gas gi b x es t₂ t₃
      (scope (callsOf product) gas gi b.base addr) V t) :
    let R := renderOf gi b.base.output
    Exact s₀ (At (scope (callsOf product) gas gi b.base addr) s₀ V t
      (R.slice .pcs ++ (R.slice .finalPairing ++ R.slice .traceReturn))) (LeanAccepts R keccak256 cd) := by
  obtain ⟨qs,hqs,success|failure⟩ := pcs
  · obtain ⟨d,w,hp,he,hpair⟩ := success
    have hu := Final.exact (d := d) cert.source last holds hpair output.key
      (world.trans output.world) addr V hon hg
    exact Exact.step t (LoweringV3.callsOf_functional product) hg he
      (hu.congr _ (fun _ => Iff.rfl) (accepts_iff hd h (hl.trans hqs) hp))
  · obtain ⟨e,W,w,bs,hoff,he,hw⟩ := failure
    exact (At.reject t (LoweringV3.callsOf_functional product) hg he hw _).exact _
      (pcs_error hd h (hl.trans hqs) hoff)

#assert_axioms suffix_exact [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compare

