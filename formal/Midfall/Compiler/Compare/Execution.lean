import Midfall.Compiler.Compare.AfterRows
import Midfall.Compiler.Opening.Execute

/-! The complete suffix from the parser's concrete rows.
The opening computation and its failure cases are proved for the
emitted PCS slice and require no extra simulation hypothesis. -/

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


theorem complete (h : Released fuel gi m b)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (hc : G1CodecLaws gi.E.g1) (hg : gas.Functional)
    (V : VEnv (Dialect (callsOf product) gas))
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (addr : U256) (world : WorldEq s₀ s)
    (w : Parser.Witness (renderOf gi b.base.output) cd ms iw inst x)
    (calldata : s.env.calldata = cd.data.toList)
    (key : bytesAt s (pn b.base.output.out.plan.memory.vkMptr)
      b.base.output.out.plan.vk.len = b.base.output.out.plan.vk.bytes)
    (saved : Parser.Saved gi.E.g1 cd s.memory (Middle.rows gi.vk b.base.output.out.plan x)) :
    let R := renderOf gi b.base.output
    Exact s₀ (At (scope (callsOf product) gas gi b.base addr) s₀ V s
      (Middle.body gi b ++ (R.slice .pcs ++ (R.slice .finalPairing ++ R.slice .traceReturn)))) (LeanAccepts R keccak256 cd) := by
  refine after_rows h holds hc hg V hr hon addr world w calldata key saved ?_
  intro inst ms x t₁ t₂ t₃ es u t f W ok codec holds' hf hn reads live hi hr' hon'
  exact Opening.execute_pcs ok codec holds' hf hn reads live hi hr' hon'

#assert_axioms complete [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compare

