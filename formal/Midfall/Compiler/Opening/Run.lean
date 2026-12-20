import Midfall.Compiler.Opening.Control

/-!
Soundness of the closed execution checker. Every accepted execution
certificate yields a concrete big-step derivation on the actual input.
-/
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
  {funs : FunEnv (Dialect (callsOf product) gas)} {σ τ : Machine} {ρ : Result}

variable {go : Engine} {fuel : Nat} {init post body : Block} {e : Expr}


theorem declare_sound {x : String} (pre : Preconditions ctx ι s funs V)
    (hr : Ready ι s t σ.heap) (he : declare ctx σ fuel x e = some ρ) :
    Executed ι s t funs V σ ρ (.stmt (.letDecl [x] (some e))) := by
  unfold declare at he
  split at he
  · exact inverse_sound pre.inputs pre.mod pre.inverse hr he
  · obtain ⟨τ,hτ,rfl⟩ := Option.map_eq_some_iff.mp he
    exact bindLet_sound pre.inputs pre.mod hr hτ

theorem one_sound {a : Stmt} (good : EngineSound ctx ι s V go)
    (pre : Preconditions ctx ι s funs V) (hr : Ready ι s t σ.heap)
    (he : one ctx go σ fuel a = some ρ) :
    Executed ι s t funs V σ ρ (.stmt a) := by
  unfold one at he
  split at he
  · exact block_sound good pre hr he
  · exact declare_sound pre hr he
  · obtain ⟨τ,hτ,rfl⟩ := Option.map_eq_some_iff.mp he
    exact assign_sound pre.inputs pre.mod hr hτ
  · obtain ⟨τ,hτ,rfl⟩ := Option.map_eq_some_iff.mp he
    exact action_sound pre.inputs pre.mod hr hτ
  · obtain ⟨τ,hτ,rfl⟩ := Option.map_eq_some_iff.mp he
    exact call_sound pre.curve pre.success hr hτ
  · exact start_sound good pre hr he
  contradiction

theorem step_sound (good : EngineSound ctx ι s V go) (fuel : Nat) :
    EngineSound ctx ι s V (step ctx go fuel) := by
  intro funs σ ρ t code pre hr he
  unfold step at he
  split at he
  · exact one_sound good pre hr he
  · cases he
    exact plain_run Step.seqNil hr
  · obtain ⟨a,ha,hrest⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨b,hb,hout⟩ := Option.bind_eq_some_iff.mp hrest
    cases hout
    exact sequence_sound good pre hr ha hb
  · exact iteration_sound good pre hr he
  contradiction

theorem execute_sound (fuel : Nat) : EngineSound ctx ι s V (execute ctx fuel) := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; contradiction
  | succ n ih => exact step_sound ih n

variable {h out : Heap} {gs : List Term}

theorem run_sound (pre : Preconditions ctx ι s funs V) (hr : Ready ι s s h)
    (he : run ctx fuel h body = some (out,gs)) :
    (Clean ι.scalar gs ∧ ∃ t,
      ExecStmts (Dialect (callsOf product) gas) funs V s body V t .normal ∧ Ready ι s t out) ∨
    (¬ Clean ι.scalar gs ∧ ∃ W t bs,
      ExecStmts (Dialect (callsOf product) gas) funs V s body W t .halt ∧
      t.halted = some (.revert,bs)) := by
  unfold run at he
  split at he
  · rename_i _ _ hex
    cases he
    exact execute_sound fuel pre hr hex
  contradiction

#assert_axioms execute_sound [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
