import Midfall.Compiler.Final.Certificate
import Midfall.Compiler.Admission

/-!
The unique-observation form used by the source proof. Composition with
the PCS execution restores the exact suffix of the parsed assembly.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Final

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified Midfall.LoweringV2
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM

open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Outcome lookupFun hoist)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Midfall.Yul (PairingProduct pairingFrame pairingValidInput pairingOutputWord)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)
open Midfall.LoweringV2.Blocks

open Midfall.CheckedGenerator.Solidity (scope At Exact Artifact Mode closed)
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {product : Yul.PairingProduct}
variable [DecidableEq G₂] {gi : GenInput r G₁ G₂ Gₜ} {m : Mode} {art : Artifact}
  {s t s₀ : EvmState} {d : DualMSM FrR G₁ G₂ Gₜ} {gas : ExternalGas}

theorem «exact» (cert : Solidity.Certified gi m art) (ok : check art.output = true)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (paired : Opening.Paired gi.E.g1 art.output.out.plan d.left.eval d.right.eval s t)
    (key : Key (renderOf gi art.output).pv s)
    (world : WorldEq s₀ s) (addr : U256) (V : VEnv (Dialect (callsOf product) gas))
    (success : VEnv.get V "success" = some 1) (hg : gas.Functional) :
    let R := renderOf gi art.output
    Exact s₀ (At (scope (callsOf product) gas gi art addr) s₀ V t
      (R.slice .finalPairing ++ R.slice .traceReturn)) (d.check R.params = true) := by
  let R := renderOf gi art.output
  refine ⟨observed s₀ (layout R.plan) t (d.check R.params),
    at_iff cert ok holds paired key addr V success hg s₀, ?_⟩
  have outcomes := observations (world.trans paired.world) (layout R.plan) (d.check R.params)
  by_cases good : d.check R.params = true
  · exact Or.inl ⟨good,outcomes.1.mpr good⟩
  · exact Or.inr ⟨good,outcomes.2.mpr (Bool.eq_false_iff.mpr good)⟩

theorem remainder_exact (cert : Solidity.Certified gi m art) (ok : check art.output = true)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (paired : Opening.Paired gi.E.g1 art.output.out.plan d.left.eval d.right.eval s t)
    (key : Key (renderOf gi art.output).pv s)
    (world : WorldEq s₀ s) (addr : U256) {V W : VEnv (Dialect (callsOf product) gas)}
    (success : VEnv.get W "success" = some 1) (hg : gas.Functional)
    (pcs : ExecStmts (Dialect (callsOf product) gas) (scope (callsOf product) gas gi art addr)
      V s ((renderOf gi art.output).slice .pcs) W t .normal) :
    let R := renderOf gi art.output
    Exact s₀ (At (scope (callsOf product) gas gi art addr) s₀ V s
      (closed art (Solidity.remainder R.pv))) (d.check R.params = true) := by
  obtain ⟨v,hv⟩ := cert.source
  have suffix := Solidity.post_parts hv addr
  dsimp only at suffix ⊢
  rw [suffix,List.append_assoc]
  exact Exact.step _ (LoweringV3.callsOf_functional product) hg pcs
    (Final.exact cert ok holds paired key world addr W success hg)

#assert_axioms Final.exact [propext, Classical.choice, Quot.sound] native []
#assert_axioms remainder_exact [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Final
