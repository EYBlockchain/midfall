import Midfall.Compiler.Final.Return

/-!
The terminal proof for both checked quotient modes. The statement is for
the generated finalPairing and traceReturn slices in the hoisted verifier
environment. It gives a constructive run for either dual-MSM answer and
characterizes every committed observation of those slices.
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

open Midfall.CheckedGenerator.Solidity (scope At Yes No Artifact Mode)
open Midfall.LoweringV3 (PfxFacts)
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {product : Yul.PairingProduct}
variable {R : Render r G₁ G₂ Gₜ} {s t s₀ : EvmState}
  {d : DualMSM FrR G₁ G₂ Gₜ} {gas : ExternalGas}

theorem run_slices (hp : PfxFacts R) (pin : Pinned (layout R.plan) R.consts)
    (fit : (layout R.plan).Fits) (plain : R.cfg.accumulator = none)
    (payload : LoweringV3.PayloadAgrees R) (env : EnvAgrees R.E R.vk R.pv R.params R.sG2gen)
    (holds : Eip2537.Holds (P := P) R.E.g1 ⟨R.encG2⟩ product)
    (paired : Opening.Paired R.E.g1 R.plan d.left.eval d.right.eval s t) (key : Key R.pv s)
    (addr : U256) (rest : Block) (V : VEnv (Dialect (callsOf product) gas))
    (success : VEnv.get V "success" = some 1) :
    ExecStmts (Dialect (callsOf product) gas)
      (Solidity.top (callsOf product) gas (R.preBlock addr ++ rest)) V t
      (R.slice .finalPairing ++ R.slice .traceReturn) V
      (terminal (layout R.plan) t (d.check R.params)) .halt := by
  obtain ⟨valid,answer⟩ := input_correct payload env holds paired key
  rw [pairing_eq pin plain,finish_eq pin]
  exact run_terminal fit (routines hp pin addr rest) success valid answer

variable [DecidableEq G₂] {gi : GenInput r G₁ G₂ Gₜ} {m : Mode} {art : Artifact}

theorem run (cert : Solidity.Certified gi m art) (ok : check art.output = true)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (paired : Opening.Paired gi.E.g1 art.output.out.plan d.left.eval d.right.eval s t)
    (key : Key (renderOf gi art.output).pv s)
    (addr : U256) (V : VEnv (Dialect (callsOf product) gas))
    (success : VEnv.get V "success" = some 1) :
    let R := renderOf gi art.output
    ExecStmts (Dialect (callsOf product) gas) (scope (callsOf product) gas gi art addr) V t
      (R.slice .finalPairing ++ R.slice .traceReturn) V
      (terminal (layout R.plan) t (d.check R.params)) .halt := by
  obtain ⟨fit,pin⟩ := (check_iff _).mp ok
  exact run_slices cert.entry pin fit cert.common.shape.noAcc cert.common.key cert.common.env
    holds paired key addr (Solidity.tail gi art) V success

theorem at_iff (cert : Solidity.Certified gi m art) (ok : check art.output = true)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (paired : Opening.Paired gi.E.g1 art.output.out.plan d.left.eval d.right.eval s t)
    (key : Key (renderOf gi art.output).pv s)
    (addr : U256) (V : VEnv (Dialect (callsOf product) gas))
    (success : VEnv.get V "success" = some 1) (hg : gas.Functional)
    (s₀ : EvmState) (obs : Obs) :
    let R := renderOf gi art.output
    At (scope (callsOf product) gas gi art addr) s₀ V t
      (R.slice .finalPairing ++ R.slice .traceReturn) obs ↔
    obs = observed s₀ (layout R.plan) t (d.check R.params) := by
  have he := run cert ok holds paired key addr V success
  have det := At.done (q := []) (obs := obs) (s₀ := s₀) t (LoweringV3.callsOf_functional product) hg he
  rw [List.append_nil] at det
  exact det

theorem classify (cert : Solidity.Certified gi m art) (ok : check art.output = true)
    (holds : Eip2537.Holds (P := P) gi.E.g1 ⟨gi.encG2⟩ product)
    (paired : Opening.Paired gi.E.g1 art.output.out.plan d.left.eval d.right.eval s t)
    (key : Key (renderOf gi art.output).pv s)
    (world : WorldEq s₀ s) (addr : U256) (V : VEnv (Dialect (callsOf product) gas))
    (success : VEnv.get V "success" = some 1) (hg : gas.Functional) {obs : Obs}
    (exec : At (scope (callsOf product) gas gi art addr) s₀ V t
      ((renderOf gi art.output).slice .finalPairing ++
       (renderOf gi art.output).slice .traceReturn) obs) :
    (Yes s₀ obs ↔ d.check (renderOf gi art.output).params = true) ∧
    (No s₀ obs ↔ d.check (renderOf gi art.output).params = false) := by
  rw [(at_iff cert ok holds paired key addr V success hg s₀ obs).mp exec]
  exact observations (world.trans paired.world) _ _

#assert_axioms run_slices [propext, Classical.choice, Quot.sound] native []
#assert_axioms run [propext, Classical.choice, Quot.sound] native []
#assert_axioms at_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms classify [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Final
