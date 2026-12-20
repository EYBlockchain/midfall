import Midfall.Compiler.Accumulator.Execute
import Midfall.Compiler.Quotient

/-! A compositional cut at the end of accumulator validation.
Rejection includes committed-state rollback and a unique observable
outcome. On success execution continues with both points stored. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Accumulator

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.LoweringV2 (callsOf)
open Midfall.Lowering.GenAst
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  ExecLoop lookupFun hoist)
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul (PairingProduct)
open Direct (word number_eval)
open Source (Table Body)

variable {G G₂ Gₜ : Type}
  [Group G] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G G₂ Gₜ]
variable {codec : G1Codec G} {c₂ : G2Enc G₂} {product : PairingProduct} {gas : ExternalGas}
  {f : FunEnv (Dialect (callsOf product) gas)} {V : VEnv (Dialect (callsOf product) gas)}
  {s t u : EvmState} {dst sp : Nat} {q : Point} {w : U256}


open Solidity (At Rejects)

variable {l : Vm.Plan} {offset : Nat} {iw : Array Word256} {cs : Table}

theorem cut (h : Checked l offset cs) (hf : HasHelpers f l offset)
    (hfail : Solidity.HasFail f) (hc : G1CodecLaws codec)
    (he : Eip2537.Holds (P := P) codec c₂ product)
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (hi : Raw l offset s iw) (hg : gas.Functional) (s₀ : EvmState) (rest : Body) :
    match decoder (G₂ := G₂) (Gₜ := Gₜ) offset codec iw with
    | none => Rejects s₀ (At f s₀ V s (Inline.inlineContractConstants cs rawGuard ++ rest))
    | some a => ∃ t, Frame l s t ∧ Stored l codec a t ∧ ∀ obs,
        At f s₀ V s (Inline.inlineContractConstants cs rawGuard ++ rest) obs ↔
        At f s₀ (after V) t rest obs := by
  have hd := PointCheck.calls_functional product
  rcases execute h hf hfail hc he hr hon hi with ⟨he,W,t,bs,ht,hh⟩ | ⟨a,t,he,ht,hf,hs⟩
  · rw [he]
    exact ⟨_,Solidity.revert_no t s₀ hh,fun _ => At.done s hd hg ht⟩
  · rw [he]
    exact ⟨t,hf,hs,fun _ => At.step s hd hg ht⟩

#assert_axioms cut [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

