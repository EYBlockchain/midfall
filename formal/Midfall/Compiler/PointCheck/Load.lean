import Midfall.Compiler.PointCheck.Certificate
import Midfall.Compiler.KeyLoad

/-!
VK loading overwrites the validation scratch area and absorbs its
high-water mark. Deployment and the free-memory pointer are unchanged.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.PointCheck

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open Midfall.Yul (PairingProduct bytesAppend g1Of? g1PointMsmValid g1MsmPairs? g1MsmValidInput
  g1MsmOutput g1MsmRelation)
open Midfall.LoweringV2 (callsOf)
open Midfall.CheckedGenerator.Direct (num word number_eval)
open Midfall.CheckedGenerator.Vm.Execution (Expr Stmt Block)

variable {pv : PlanView} {s t : EvmState}

theorem Frame.copied (h : Frame (scratch pv) s t) (ok : check pv = true) :
    Solidity.copied pv t = {Solidity.copied pv s with returndata := t.returndata} := by
  obtain ⟨_,_,_,_,_,_,_,_,_,hn⟩ := (check_iff pv).mp ok
  exact h.erased hn 1 pv.vk.runtimeBytes.data.toList

theorem Frame.deployed (h : Frame (scratch pv) s t) {addr : U256}
    (dep : Solidity.Deployed pv addr s) : Solidity.Deployed pv addr t := by
  unfold Solidity.Deployed
  rw [h.env]
  exact dep

theorem Frame.free (h : Frame (scratch pv) s t) (ok : check pv = true) :
    loadWord t.memory 64 = loadWord s.memory 64 := by
  obtain ⟨_,_,_,_,_,_,_,hd,_⟩ := (check_iff pv).mp ok
  exact h.word (by omega)

#assert_axioms Frame.copied [propext, Classical.choice, Quot.sound] native []
#assert_axioms Frame.deployed [propext, Quot.sound] native []
#assert_axioms Frame.free [propext, Quot.sound] native []

end Midfall.CheckedGenerator.PointCheck
