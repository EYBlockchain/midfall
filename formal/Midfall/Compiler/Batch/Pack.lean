import Midfall.Compiler.Batch.Program
import Midfall.Compiler.Batch.Buffer

/-! Execute every statement that constructs the batch preimage. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Batch

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open Midfall.Yul YulSemantics.EVM
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts
  Outcome lookupFun hoist)
open Midfall.Yul.Bridge (Dialect WorldEq Obs)
open Direct (num word number_eval)
open Vm.Execution (Expr Stmt Block)
open Opening (Outside Frame store copy copy_read returned returned_bytes returned_outside
  returned_frame returned_buffer bytesAt_add Curve)
open Midfall.LoweringV2.Blocks

variable {G : Type}
variable {c : ExternalCalls} {gas : ExternalGas} {product : PairingProduct}
  {s t u : EvmState} {codec : G1Codec G} {a : Fr r} {p q n m : Nat}


variable {l : Layout} {V : VEnv (Dialect c gas)} {f : FunEnv (Dialect c gas)}

variable {digest : Word256} {x y left right : G}

def based (l : Layout) (V : VEnv (Dialect c gas)) : VEnv (Dialect c gas) :=
  ("batch_ptr",word l.ptr) :: V

theorem plus (h : VEnv.get V "batch_ptr" = some (word p)) (k : Nat) :
    EvalExpr (Dialect c gas) f V s (offset k) (.vals [word (p+k)] s) := by
  rw [show word (p+k) = word p + word k from BitVec.ofNat_add _ _]
  exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ k))
    (Step.var h)) rfl

theorem write {dst src : Expr} {w : U256}
    (he : EvalExpr (Dialect c gas) f V s src (.vals [w] t))
    (hd : EvalExpr (Dialect c gas) f V t dst (.vals [word p] t)) (hp : p < 2^256) :
    ExecStmt (Dialect c gas) f V s (.exprStmt (.builtin .mstore [dst,src]))
      V (store t p w) .normal := by
  refine Step.exprStmt (Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil he) hd) ?_)
  have h := pfxOkMstore (c := c) (g := gas) (st := t) (word p) w
  rw [Opening.word_val hp] at h
  exact h

theorem load (hp : p < 2^256) :
    EvalExpr (Dialect c gas) f V s (.builtin .mload [num p])
      (.vals [loadWord s.memory p] (touchMemory s p 32)) := by
  refine Step.builtinOk (Step.argsCons Step.argsNil (number_eval _ _ _ _)) ?_
  have h := pfxOkMload (c := c) (g := gas) (st := s) (word p)
  rw [Opening.word_val hp] at h
  exact h

theorem run_pack (h : Fits l) (b : Live codec l s digest x y left right) :
    ExecStmts (Dialect c gas) f V s (pack l) (based l V) (message l s digest) .normal := by
  have hp := h.1
  have hb : VEnv.get (D := Dialect c gas) (based l V) "batch_ptr" = some (word l.ptr) := rfl
  have hd := load (f := f) (V := based l V) (s := tag l s)
    (p := l.digest) (by have := h.2.1.1; omega)
  rw [b.after_tag h] at hd
  refine Step.seqCons (V1 := based l V) (st1 := s)
    (Step.letVal (vars := ["batch_ptr"]) (number_eval _ _ _ _) rfl) ?_
  refine Step.seqCons (st1 := tag l s) (write (w := accPairingBatchDomainTag)
    (number_eval _ _ _ accPairingBatchDomainTag.toNat) (Step.var hb) (by omega)) ?_
  refine Step.seqCons (write hd (plus hb 32) (by omega)) ?_
  have hl := h.2.2.1.1
  have hr := h.2.2.2.1.1
  have hx := h.2.2.2.2.1.1
  have hy := h.2.2.2.2.2.1.1
  refine Step.seqCons (Final.run_copy (n := 128) (plus hb 64) (number_eval _ _ _ l.result.rhs)
    (by omega) (by omega) (by decide)) ?_
  refine Step.seqCons (Final.run_copy (n := 128) (plus hb 192) (number_eval _ _ _ l.result.lhs)
    (by omega) (by omega) (by decide)) ?_
  refine Step.seqCons (Final.run_copy (n := 128) (plus hb 320) (number_eval _ _ _ l.right)
    (by omega) (by omega) (by decide)) ?_
  exact Step.seqCons (Final.run_copy (n := 128) (plus hb 448) (number_eval _ _ _ l.left)
    (by omega) (by omega) (by decide)) Step.seqNil


#assert_axioms write [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_pack [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Batch
