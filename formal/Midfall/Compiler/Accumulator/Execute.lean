import Midfall.Compiler.Accumulator.Guard

/-! Execution of the emitted accumulator preamble against arbitrary
public instance words. Only the calldata layout is assumed. Both rejection
selectors are computed by the decoder, and both successful point outputs are
the native accumulator's actual fully collapsed points. -/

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


variable {l : Vm.Plan} {offset : Nat} {iw : Array Word256} {cs : Table}

theorem failed_mark {z : Mark} (h : z.ok = false) : z = ⟨false,z.failed⟩ := by
  cases z
  simp_all

theorem execute_exact (h : Checked l offset cs) (hf : HasHelpers f l offset)
    (hfail : Solidity.HasFail f) (hc : G1CodecLaws codec)
    (he : Eip2537.Holds (P := P) codec c₂ product)
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (hi : Raw l offset s iw) :
    (decoder (G₂ := G₂) (Gₜ := Gₜ) offset codec iw = none ∧
      ∃ t, Frame l s t ∧ ExecStmts (Dialect (callsOf product) gas) f V s
        (Inline.inlineContractConstants cs rawGuard) (flagged V (rightResult codec iw offset))
        (Solidity.reject t (selector (rightResult codec iw offset).failed)) .halt)
    ∨ ∃ (a : KzgAcc FrR G G₂ Gₜ) (t : EvmState), decoder offset codec iw = some a ∧
      ExecStmts (Dialect (callsOf product) gas) f V s (Inline.inlineContractConstants cs rawGuard)
        (after V) t .normal ∧ Frame l s t ∧ Stored l codec a t := by
  rw [h.body, ← List.take_append_drop 2 guardCode]
  obtain ⟨t,hcall,hval⟩ := call_validator hc he h.layout hf hi hr hon
  have hs := hval.status
  cases hd : decoder (G₂ := G₂) (Gₜ := Gₜ) offset codec iw with
  | none =>
    rw [hd] at hs
    have hz := failed_mark hs
    refine .inl ⟨rfl,t,hval.frame,?_⟩
    rw [hz] at hcall ⊢
    exact Sequence.append hcall (failed hfail hon t _)
  | some a =>
    rw [hd] at hs
    have hz : rightResult codec iw offset = initial := result_true hs
    rw [hz] at hcall
    exact .inr ⟨a,t,rfl,Sequence.append hcall (accepted hon _ t),hval.frame,hval.points a hd⟩

theorem execute (h : Checked l offset cs) (hf : HasHelpers f l offset)
    (hfail : Solidity.HasFail f) (hc : G1CodecLaws codec)
    (he : Eip2537.Holds (P := P) codec c₂ product)
    (hr : V.get "r" = some (word r)) (hon : V.get "success" = some 1)
    (hi : Raw l offset s iw) :
    (decoder (G₂ := G₂) (Gₜ := Gₜ) offset codec iw = none ∧
      ∃ W t bs, ExecStmts (Dialect (callsOf product) gas) f V s
        (Inline.inlineContractConstants cs rawGuard) W t .halt ∧ t.halted = some (.revert,bs))
    ∨ ∃ (a : KzgAcc FrR G G₂ Gₜ) (t : EvmState), decoder offset codec iw = some a ∧
      ExecStmts (Dialect (callsOf product) gas) f V s (Inline.inlineContractConstants cs rawGuard)
        (after V) t .normal ∧ Frame l s t ∧ Stored l codec a t := by
  rcases execute_exact h hf hfail hc he hr hon hi with ⟨hd,t,_,halt⟩ | normal
  · exact .inl ⟨hd,_,_,_,halt,rfl⟩
  · exact .inr normal

#assert_axioms execute_exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms execute [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

