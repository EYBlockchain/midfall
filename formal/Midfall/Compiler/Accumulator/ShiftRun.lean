import Midfall.Compiler.Accumulator.ShiftLoop

/-! Link the concrete seven-iteration trace to the two calldata
reads and the arithmetic lemma for split limbs. -/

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

variable {src i hi lo a b : U256}

def shiftCond := yop .lt [yvar "i", yvar "n"]
def shiftPost := [yset "i" (yop .add [yvar "i",ylit 1])]

abbrev ShiftRun (f : FunEnv (Dialect c gas)) (s : EvmState)
    (src i hi lo a b : U256) : Prop :=
  ExecLoop (Dialect c gas) f (shiftVars src i hi lo) s shiftCond shiftPost shiftBody
    (shiftVars src 7 a b) s .normal

theorem iterate {hi' lo' : U256} (h : b2w (i.ult 7) ≠ 0)
    (hb : ExecStmt (Dialect c gas) f (shiftVars src i hi lo) s (.block shiftBody)
      (shiftVars src i hi' lo') s .normal)
    (k : ShiftRun f s src (i+1) hi' lo' a b) : ShiftRun f s src i hi lo a b := by
  refine Step.loopStep (Val.lt (localVar "i" i rfl) (localVar "n" 7 rfl))
    h hb (Or.inl rfl) ?_ k
  refine Sequence.scope (W := shiftVars src (i+1) hi' lo') ?_ rfl
  exact Val.assign (Val.add (localVar "i" i rfl) (literal 1)) Step.seqNil

theorem done (f : FunEnv (Dialect c gas)) (s : EvmState) (src a b : U256) :
    ShiftRun f s src 7 a b a b :=
  Step.loopDone (Val.lt (localVar "i" 7 rfl) (localVar "n" 7 rfl)) rfl

set_option maxHeartbeats 600000 in
theorem seven (f : FunEnv (Dialect c gas)) (h : TwoWords s src a b) :
    ShiftRun f s src 0 0 0 (highWord b) (lowWord a b) := by
  rw [←h.lo,←h.hi]
  refine iterate (by decide) (body_low (by decide) (by decide)) ?_
  refine iterate (by decide) (body_low (by decide) (by decide)) ?_
  refine iterate (by decide) (body_low (by decide) (by decide)) ?_
  refine iterate (by decide) (body_low (by decide) (by decide)) ?_
  refine iterate (by decide) (body_cross (by decide) (by decide)) ?_
  refine iterate (by decide) (body_high (by decide)) ?_
  refine iterate (by decide) (body_high (by decide)) ?_
  exact done f s src _ _

def shiftEnv (src hi lo : U256) : VEnv (Dialect c gas) :=
  [("src",src),("bits",56),("n",7),("base",word (2^56)),("limbs_per_word",4),
    ("hi",hi),("lo",lo)]

theorem run_shift (f : FunEnv (Dialect c gas)) (h : TwoWords s src a b) :
    ExecStmt (Dialect c gas) f (shiftEnv src 0 0) s (.block shiftCode)
      (shiftEnv src (highWord b) (lowWord a b)) s .normal := by
  let W : VEnv (Dialect c gas) :=
    ("mask",mask) :: shiftEnv (c := c) (gas := gas) src (highWord b) (lowWord a b)
  refine Sequence.scope (W := W) ?_ rfl
  refine Val.bind (Val.sub (localVar "base" (word (2^56)) rfl) (literal 1)) ?_
  exact Sequence.cons (Step.forLoop (Val.bind (literal 0) Step.seqNil) (seven _ h))

theorem call_shift {parent : FunEnv (Dialect c gas)} {es : List Expr}
    (hf : lookupFun f "load_acc_coord_shifted" = some (shiftDecl,parent))
    (h : TwoWords s src a b)
    (ha : EvalArgs (Dialect c gas) f V s es (.vals [src,56,7,word (2^56),4] s)) :
    EvalExpr (Dialect c gas) f V s (ycall "load_acc_coord_shifted" es)
      (.vals [highWord b,lowWord a b] s) := by
  have hx := Step.callOk ha hf rfl (run_shift parent h) (Or.inl rfl)
  exact hx

#assert_axioms seven [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_shift [propext, Classical.choice, Quot.sound] native []
#assert_axioms call_shift [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

