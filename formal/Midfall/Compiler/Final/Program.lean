import Midfall.Compiler.Final.Profile
import Midfall.Compiler.At
import Midfall.Compiler.Opening.External
import Midfall.LoweringV2.Blocks.EcPairing
import Midfall.LoweringV2.Blocks.FinalPairing

/-!
Recover the exact pairing wrapper and terminal statements from the
actual closed program. Lookup is in the caller's hoisted environment.
The first argument pointer is the right member of the dual MSM.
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

open Midfall.Lowering.GenAst
open Midfall.LoweringV3 (PfxFacts preBlock_of_facts)
open Midfall.CheckedGenerator.Solidity (top HasFail)

def helper (l : Layout) : Block :=
  EcPairing.ecPairingBodyLit l.scratch l.base l.neg Yul.pairingTwoPairGasScheduled
    0x0f 768 32 precompileError proofError

def declaration (l : Layout) (c : ExternalCalls) (g : ExternalGas) : FDecl (Dialect c g) :=
  {params := ["success","lhs_mptr","rhs_mptr"], rets := ["ret"], body := helper l}

def requireFlag (flag : String) (err : Nat) : Stmt :=
  .cond (.builtin .iszero [.var flag]) [.exprStmt (.call "fail" [num err])]

def invoke (l : Layout) : Expr :=
  .call "ec_pairing" [.var "success",num l.rhs,num l.lhs]

def pairing (l : Layout) : Block :=
  [requireFlag "success" precompileError,.assign ["success"] (invoke l)]

def finish (l : Layout) : Block :=
  [requireFlag "success" proofError,
   .exprStmt (.builtin .mstore [num l.result,num 1]),
   .exprStmt (.builtin .ret [num l.result,num 32])]

structure Routines (l : Layout) {c : ExternalCalls} {g : ExternalGas}
    (f : FunEnv (Dialect c g)) : Prop where
  fail : HasFail f
  pairing : lookupFun f "ec_pairing" = some (declaration l c g,f)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {product : Yul.PairingProduct}
variable {R : Render r G₁ G₂ Gₜ} {c : ExternalCalls} {g : ExternalGas}

theorem helper_eq (pin : Pinned (layout R.plan) R.consts) :
    EcPairing.ecPairingDecl R c g = declaration (layout R.plan) c g := by
  obtain ⟨_,_,hb,hn,hg,hpre,hproof,_⟩ := pin
  rw [EcPairing.ecPairingDecl_eq]
  unfold declaration helper
  congr 1
  apply EcPairing.ecPairingBody_eq_lit
  · simp [EcPairing.ecVal,hb]
  · simp [EcPairing.ecVal,hn]
  · simp [EcPairing.ecVal,hg]
  · simp [EcPairing.ecVal,hpre]
  · simp [EcPairing.ecVal,hproof]

set_option maxRecDepth 16384 in
theorem routines (hp : PfxFacts R) (pin : Pinned (layout R.plan) R.consts)
    (addr : U256) (rest : Block) :
    Routines (layout R.plan) (top c g (R.preBlock addr ++ rest)) := by
  refine ⟨Solidity.has_fail hp addr rest,?_⟩
  rw [← helper_eq pin, preBlock_of_facts hp]
  kernel_rfl

theorem pairing_eq (pin : Pinned (layout R.plan) R.consts)
    (plain : R.cfg.accumulator = none) :
    R.slice .finalPairing = pairing (layout R.plan) := by
  obtain ⟨hr,hl,_,_,_,hpre,_⟩ := pin
  have ha : R.pv.hasAccumulator = false := by
    change (planViewOf R.plan R.model R.cfg.accumulator).hasAccumulator = false
    rw [plain]
    rfl
  change Inline.inlineContractConstants R.consts (emitFinalPairing R.pv) = _
  rw [emitFinalPairing,ha,FinalPairing.fp_slice_raw]
  simp only [FinalPairing.fpVal,TraceReturn.consts_succ_none R,hr,hl,hpre]
  rfl

theorem finish_eq (pin : Pinned (layout R.plan) R.consts) :
    R.slice .traceReturn = finish (layout R.plan) := by
  obtain ⟨_,_,_,_,_,_,he,hr⟩ := pin
  rw [TraceReturn.tr_slice]
  simp only [TraceReturn.trErrExpr,TraceReturn.trRetExpr,he,hr]
  rfl

#assert_axioms helper_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms routines [propext, Classical.choice, Quot.sound] native []
#assert_axioms pairing_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms finish_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Final
