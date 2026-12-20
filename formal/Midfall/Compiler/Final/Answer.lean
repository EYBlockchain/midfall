import Midfall.Compiler.Final.Moves

/-!
Actual Yul execution of the two-pair static call and both return checks.
The precompile succeeds with 32 output bytes even when the equation is
false. Only the final strict equality test chooses proof rejection.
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

def static : Expr :=
  .builtin .staticcall [num Yul.pairingTwoPairGasScheduled,num 15,.var "scratch",num 768,
    .var "scratch",num 32]

def compare (value : Expr) (wanted : Nat) : Expr :=
  .builtin .and [.var "ret",.builtin .eq [value,num wanted]]

def sizeOK : Expr := compare (.builtin .returndatasize []) 32

def answerOK : Expr := compare (.builtin .mload [.var "scratch"]) 1

def tail : Block :=
  [.assign ["ret"] sizeOK, requireFlag "ret" precompileError,
   .assign ["ret"] answerOK, requireFlag "ret" proofError, .assign ["ret"] (num 1)]

def outcome (bit : Bool) : Outcome := if bit then .normal else .halt

theorem helper_split (l : Layout) :
    helper l = init l ++ (moves l ++ (.assign ["ret"] static :: tail)) := by
  rfl

variable {c : ExternalCalls} {g : ExternalGas} {l : Layout} {s t : EvmState}
  {f : FunEnv (Dialect c g)} {V : VEnv (Dialect c g)}
variable {product : PairingProduct} {bit : Bool}

theorem scratch_eval : EvalExpr (Dialect c g) f (locals l 1) s (.var "scratch")
    (.vals [word l.scratch] s) := Step.var rfl

theorem assign_ret {e : Expr} {x : U256}
    (ev : EvalExpr (Dialect c g) f (locals l 1) s e (.vals [x] t)) :
    ExecStmt (Dialect c g) f (locals l 1) s (.assign ["ret"] e)
      (locals l x) t .normal :=
  Step.assignVal (D := Dialect c g) (vars := ["ret"]) ev rfl

theorem run_static (f : FunEnv (Dialect (callsOf product) g)) (h : l.Fits)
    (hv : pairingValidInput (input l s) = true) (ha : product (input l s) = bit) :
    ExecStmt (Dialect (callsOf product) g) f (locals l 1) (prepared l s) (.assign ["ret"] static)
      (locals l 1) (answered l (prepared l s) bit) .normal := by
  have wire := prepared_input h s
  have valid : pairingValidInput (bytesAt (prepared l s) l.scratch 768) = true := by
    rw [wire,hv]
  have call := honest (gas := g) (product := product) h valid
  rw [wire,ha] at call
  refine assign_ret (Step.builtinOk ?_ call)
  exact Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons
    (Step.argsCons Step.argsNil (number_eval _ _ _ 32)) scratch_eval) (number_eval _ _ _ 768))
    scratch_eval) (number_eval _ _ _ 15)) (number_eval _ _ _ Yul.pairingTwoPairGasScheduled)

theorem run_compare {e : Expr} {x : U256} (wanted : Nat)
    (ev : EvalExpr (Dialect c g) f (locals l 1) s e (.vals [x] t)) :
    EvalExpr (Dialect c g) f (locals l 1) s (compare e wanted)
      (.vals [(1 : U256) &&& b2w (decide (x = word wanted))] t) := by
  have eq : EvalExpr (Dialect c g) f (locals l 1) s (.builtin .eq [e,num wanted])
      (.vals [b2w (decide (x = word wanted))] t) :=
    Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil (number_eval _ _ _ wanted)) ev) rfl
  have ret : EvalExpr (Dialect c g) f (locals l 1) t (.var "ret") (.vals [1] t) :=
    Step.var rfl
  exact Step.builtinOk (Step.argsCons (Step.argsCons Step.argsNil eq) ret) rfl

theorem run_size (h : s.returndata.length = 32) :
    EvalExpr (Dialect c g) f (locals l 1) s sizeOK (.vals [1] s) := by
  have ev : EvalExpr (Dialect c g) f (locals l 1) s (.builtin .returndatasize [])
      (.vals [word s.returndata.length] s) := Step.builtinOk Step.argsNil rfl
  rw [h] at ev
  exact run_compare 32 ev

theorem run_answer (h : l.Fits) (hw : loadWord s.memory l.scratch = b2w bit) :
    EvalExpr (Dialect c g) f (locals l 1) s answerOK
      (.vals [b2w bit] (touchMemory s l.scratch 32)) := by
  have ev : EvalExpr (Dialect c g) f (locals l 1) s (.builtin .mload [.var "scratch"])
      (.vals [loadWord s.memory (word l.scratch).toNat] (touchMemory s (word l.scratch).toNat 32)) :=
    Step.builtinOk (Step.argsCons Step.argsNil scratch_eval) rfl
  rw [word_nat (n := l.scratch) (by have := h.1; omega),hw] at ev
  cases bit <;> exact run_compare 1 ev

theorem run_tail (h : l.Fits) (hf : Solidity.HasFail f) (s : EvmState) (bit : Bool) :
    ExecStmts (Dialect c g) f (locals l 1) (answered l (prepared l s) bit) tail
      (locals l (b2w bit)) (result l s bit) (outcome bit) := by
  have len := answered_len l (prepared l s) bit
  have val := answered_word l (prepared l s) bit
  refine Step.seqCons (assign_ret (run_size len))
    (Step.seqCons (flag_ok rfl _) (Step.seqCons (assign_ret (run_answer h val)) ?_))
  cases bit with
  | false => exact Step.seqStop (flag_fail rfl proofError hf) (by decide)
  | true =>
    exact Step.seqCons (flag_ok rfl proofError)
      (Step.seqCons (assign_ret (number_eval _ _ _ 1)) Step.seqNil)

#assert_axioms helper_split [] native []
#assert_axioms run_static [propext, Quot.sound] native []
#assert_axioms run_tail [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Final
