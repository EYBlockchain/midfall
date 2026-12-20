import Midfall.Compiler.Opening.Calls
import Midfall.Compiler.Opening.ScalarExec

/-! Correctness of symbolic execution of a closed `scalar_inv` let-binding. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Dialect)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (Value Locals bindings modulus restore get update)
open Midfall.CheckedGenerator.Vm.Execution (Opcode Expr Stmt Block Code arguments)
open Midfall.LoweringV2 (callsOf)
open Midfall.Yul.Bridge (hits honestOf ofOutcome toYulReq)


variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {ι : Inputs G} {s t : EvmState} {ctx : Context}
  {product : PairingProduct} {gas : ExternalGas}
  {V : VEnv (Dialect (callsOf product) gas)}
  {funs : FunEnv (Dialect (callsOf product) gas)} {σ : Machine} {ρ : Result}

theorem inverse_sound {n : Nat} {x : String} {e : Expr}
    (hc : ctx.Holds ι s) (hmod : VEnv.get V "r" = some modulus)
    (hi : HasInverse funs ctx.scratch) (hr : Ready ι s t σ.heap)
    (he : inverse ctx σ n x e = some ρ) :
    Executed ι s t funs V σ ρ (.stmt (.letDecl [x] (some (.call "scalar_inv" [e])))) := by
  obtain ⟨v,hv,rest⟩ := Option.bind_eq_some_iff.mp he
  obtain ⟨a,ha,rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨b,hb,hout⟩ := Option.bind_eq_some_iff.mp rest
  cases hout
  obtain ⟨u,hev,hready⟩ := expression_sound (funs := funs) hc hmod σ n hr hv
  rw [← Value.canonical_eval ha] at hev
  have hargs : EvalArgs (Dialect (callsOf product) gas) funs (bindings ι.scalar V σ.vars)
      t [e] (.vals [frWord (a.eval ι.scalar)] u) :=
    Step.argsCons Step.argsNil hev
  by_cases hz : a.eval ι.scalar = 0
  · rw [hz] at hargs
    obtain ⟨u',bs,hcall,hhalt⟩ := inverse_call_zero hi hargs
    exact .inr ⟨by simp [Clean,hz],_,u',bs,Step.letHalt hcall,hhalt⟩
  · have hcall := inverse_call hi hargs hz
    rw [← hc.inverses _ _ (lookup_pair hb)] at hcall
    exact .inl ⟨by simp [Clean,hz],_,Step.letVal hcall rfl,
      hready.forget (inverseEnd_frame ..) (inverseEnd_outside _ _ _)⟩

#assert_axioms inverse_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
