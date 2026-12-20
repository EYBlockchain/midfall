import Midfall.Compiler.Accumulator.Scratch

/-! Lexical layouts inside validate_public_accumulator. Each pointer
calculation corresponds to an actual checked EVM addition. -/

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

variable {c : ExternalCalls} {gas : ExternalGas}
  {f : FunEnv (Dialect c gas)} {V W : VEnv (Dialect c gas)}
  {s t : EvmState} {l : Vm.Plan} {offset : Nat}

open Val (localVar literal)
abbrev Locals := List (String × U256)

def tailVars (z : Mark) : Locals :=
  [("success",1),("r",word r),("out",b2w z.ok),("precompile_failed",b2w z.failed)]

def leadVars (l : Vm.Plan) (i : Nat) (z : Mark) : Locals :=
  [("lhs_scalar_ptr",word (cursor l (i+5))),("acc_instance_ptr",word (cursor l i)),
   ("point_words",5),("coord_words",2),("limbs_per_word",4),
   ("limb_base",word (2^56)),("n",7),("bits",56)] ++ tailVars z

def leftVars (l : Vm.Plan) (i : Nat) (q : Point) (z : Mark) : Locals :=
  [("acc_scratch",word (scratch l)),("lhs_ok",b2w q.ok),("lhs_is_id",b2w q.isId)] ++
    leadVars l i z

def leftInner (l : Vm.Plan) (i : Nat) (q : Point) (w : U256) (z : Mark) : Locals :=
  ("lhs_scalar",w) :: leftVars l i q z

def rightVars (l : Vm.Plan) (i : Nat) (q p : Point) (addr : U256) (z : Mark) : Locals :=
  [("acc_pair_ptr",addr),("rhs_ok",b2w p.ok),("rhs_is_id",b2w p.isId),
    ("rhs_scalar_ptr",word (cursor l (i+11))),("rhs_instance_ptr",word (cursor l (i+6)))] ++
    leftVars l i q z

def closedVars (l : Vm.Plan) (i : Nat) (q p : Point) (z : Mark) : Locals :=
  ("acc_msm_len",160) :: rightVars l i q p (word (scratch l) + 160) z

def withPoint (z : Mark) (q : Point) : Mark := ⟨z.ok && q.ok,z.failed⟩
def withScalar (z : Mark) (q : Point) (w : U256) : Mark := ⟨enabled z q w,z.failed⟩

theorem acc_ptr (l : Vm.Plan) (offset : Nat) :
    word (first l) + word (offset*32) = word (cursor l offset) := by
  rw [word_sum,Nat.mul_comm offset]
  rfl

theorem lead_run (f : FunEnv (Dialect c gas)) (s : EvmState) (l : Vm.Plan) (offset : Nat) :
    ExecStmts (Dialect c gas) f (tailVars ⟨false,false⟩) s (lead offset (sites l))
      (leadVars l offset initial) s .normal := by
  refine Val.assign (localVar "success" 1 rfl) ?_
  refine Val.bind (literal 56) ?_
  refine Val.bind (literal 7) ?_
  refine Val.bind (Val.shl (localVar "bits" 56 rfl) (literal 1)) ?_
  refine Val.bind (literal 4) ?_
  refine Val.bind (Val.div (Val.add (localVar "n" 7 rfl)
    (Val.sub (localVar "limbs_per_word" 4 rfl) (literal 1))) (localVar "limbs_per_word" 4 rfl)) ?_
  refine Val.bind (Val.add (Val.mul (literal 2) (localVar "coord_words" 2 rfl)) (literal 1)) ?_
  refine Val.bind (Val.add (literal (first l)) (literal (offset*32))) ?_
  rw [acc_ptr]
  refine Val.bind (Val.add (localVar "acc_instance_ptr" (word (cursor l offset)) rfl)
    (Val.mul (localVar "point_words" 5 rfl) (literal 32))) ?_
  rw [show (5:U256)*word 32 = word (32*5) from rfl,cursor_shift]
  exact Step.seqNil

theorem read_scalar {x : Expr} {a : U256} {w : U256} (h : Value f V s x a)
    (he : wordFrom s.env.calldata a.toNat = w) :
    Value f V s (yop .calldataload [x]) w := by
  rw [←he]
  exact Val.load h

theorem side_enable (z : Mark) (q : Point) (w : U256) :
    b2w (withPoint z q).ok &&& b2w (w.ult (word r)) = b2w (withScalar z q w).ok :=
  and_word _ _

#assert_axioms lead_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms side_enable [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

