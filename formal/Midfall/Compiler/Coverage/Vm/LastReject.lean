import Midfall.Compiler.Coverage.Vm.LastCall

/-! A false pairing word reaches the verifier’s four-byte proof-error branch after a successful call. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 8192

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open YulSemantics (FunEnv VEnv ExecStmt ExecStmts Step hoist)
open Midfall.Yul.Bridge (Dialect WorldEq)
open Direct (word)

variable {product : PairingProduct} {gas : ExternalGas}
  {f : FunEnv (Dialect (callsOf product) gas)}
  {V : VEnv (Dialect (callsOf product) gas)}
  {l : Final.Layout} {s t u : EvmState} {bit : Bool}

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ}
  {d : DualMSM (Fr r) G₁ G₂ Gₜ} {acc : KzgAcc (Fr r) G₁ G₂ Gₜ}
  {iw : Array Word256} {i : Nat} {b : Solidity.Bundle}
  {ms : List (Msg (Fr r) G₁)} {inst : Array (Fr r)}

theorem LastCall.proof_error (w : EvmState) :
    (Solidity.reject w Final.proofError).halted = some (.revert,[0xc3,0xb0,0xd8,0xcd]) := by
  rfl

theorem LastCall.unique (h : LastCall R iw d f V s t u) (hg : gas.Functional)
    (s₀ : EvmState) (obs : Bridge.Obs) :
    Solidity.At f s₀ V t (Decider.ending R) obs ↔
      obs = Final.observed s₀ (Final.layout R.plan) u (accFinalCheck R keccak256 iw d) := by
  have step := Solidity.At.done (q := []) (obs := obs) (s₀ := s₀) t
    (LoweringV3.callsOf_functional product) hg h.run
  rw [List.append_nil] at step
  exact step

/-- The pairing precompile has returned a normal result word.
The proof error comes from the check of that word. -/
structure LastCall.Failed (R : Render r G₁ G₂ Gₜ) (iw : Array Word256)
    (d : DualMSM (Fr r) G₁ G₂ Gₜ) (f : FunEnv (Dialect (callsOf product) gas))
    (V : VEnv (Dialect (callsOf product) gas)) (s t u : EvmState) : Prop
    extends LastCall R iw d f V s t u where
  check : accFinalCheck R keccak256 iw d = false
  decision : product (Final.input (Final.layout R.plan) u) = false
  reply : pairingOutput product (Final.input (Final.layout R.plan) u) = some (bytesNatBE 0 32)
  reached : LastCall.Invocation (Final.layout R.plan) f V u false
  read : loadWord (Final.answered (Final.layout R.plan)
    (Final.prepared (Final.layout R.plan) u) false).memory (Final.layout R.plan).scratch = 0
  stop : ExecStmts (Dialect (callsOf product) gas) f V t (Decider.ending R) V
    (Solidity.reject (Final.readBack (Final.layout R.plan) u false) Final.proofError) .halt
  revert_bytes : (Final.terminal (Final.layout R.plan) u false).halted = some (.revert,[0xc3,0xb0,0xd8,0xcd])
  reject : ∀ s₀, Solidity.No s₀ (Final.observed s₀ (Final.layout R.plan) u false)
  only : gas.Functional → ∀ s₀ obs, Solidity.At f s₀ V t (Decider.ending R) obs ↔
    obs = Final.observed s₀ (Final.layout R.plan) u false

theorem LastCall.failed (h : LastCall R iw d f V s t u)
    (he : accFinalCheck R keccak256 iw d = false) :
    LastCall.Failed R iw d f V s t u := by
  have inv := h.invocation
  have res := h.response
  have run := h.run
  rw [he] at inv res run
  refine ⟨h,he,h.answer.trans he,res,inv,inv.result,run,LastCall.proof_error _,
    fun s₀ => Final.rejects s₀ u _,?_⟩
  intro hg s₀ obs
  have hu := h.unique hg s₀ obs
  rw [he] at hu
  exact hu

#assert_axioms LastCall.proof_error [propext, Classical.choice, Quot.sound] native []
#assert_axioms LastCall.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms LastCall.failed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
