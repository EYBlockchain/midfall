import Midfall.Compiler.Accumulator.ShiftRun

/-! Execution of check_acc_coord_packing. The generated loop
checks exactly 224 used low bits and 168 used high bits. -/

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

variable {src a b ok : U256}

def packingBody := loopBody (packingCode.drop 2)
def packingCond := yop .lt [yvar "word_idx", yvar "coord_words"]
def packingPost := [yset "word_idx" (yop .add [yvar "word_idx",ylit 1])]

def packingEnv (src ok : U256) : VEnv (Dialect c gas) :=
  [("src",src),("bits",56),("n",7),("limbs_per_word",4),("ok",ok)]

def loopEnv (src i ok : U256) : VEnv (Dialect c gas) :=
  ("word_idx",i) :: ("coord_words",2) :: packingEnv (c := c) (gas := gas) src ok

def innerEnv (src i ok rem limbs used : U256) : VEnv (Dialect c gas) :=
  ("used_bits",used) :: ("limbs_in_word",limbs) :: ("remaining",rem) ::
    loopEnv (c := c) (gas := gas) src i ok

def testPacked (w : U256) (n : Nat) := b2w (w.ult ((1 : U256) <<< n))

theorem body_first (h : TwoWords s src a b) :
    ExecStmt (Dialect c gas) f (loopEnv src 0 ok) s (.block packingBody)
      (loopEnv src 0 (ok &&& testPacked a 224)) s .normal := by
  rw [←h.lo]
  let U := innerEnv (c := c) (gas := gas) src 0
    (ok &&& testPacked (wordFrom s.env.calldata (src + 0).toNat) 224) 7 4 224
  refine Sequence.scope (W := U) ?_ rfl
  refine Val.bind (Val.sub (localVar "n" 7 rfl)
    (Val.mul (localVar "word_idx" 0 rfl) (localVar "limbs_per_word" 4 rfl))) ?_
  refine Val.bind (localVar "limbs_per_word" 4 rfl) ?_
  refine Step.seqCons (Step.ifFalse (Val.lt (localVar "remaining" 7 rfl)
    (localVar "limbs_per_word" 4 rfl)) rfl) ?_
  refine Val.bind (Val.mul (localVar "limbs_in_word" 4 rfl) (localVar "bits" 56 rfl)) ?_
  refine Sequence.cons (Step.ifTrue (Val.lt (localVar "used_bits" 224 rfl) (literal 256))
    (show (1 : U256) ≠ 0 by decide) (Sequence.scope (W := U) ?_ rfl))
  exact Val.assign (Val.and (localVar "ok" ok rfl)
    (Val.lt (Val.load (Val.add (localVar "src" src rfl)
      (Val.mul (localVar "word_idx" 0 rfl) (literal 32))))
      (Val.shl (localVar "used_bits" 224 rfl) (literal 1)))) Step.seqNil

theorem body_second (h : TwoWords s src a b) :
    ExecStmt (Dialect c gas) f (loopEnv src 1 ok) s (.block packingBody)
      (loopEnv src 1 (ok &&& testPacked b 168)) s .normal := by
  rw [←h.hi]
  let U := innerEnv (c := c) (gas := gas) src 1
    (ok &&& testPacked (wordFrom s.env.calldata (src + 32).toNat) 168) 3 3 168
  let W : VEnv (Dialect c gas) := ("limbs_in_word",3) :: ("remaining",3) ::
    loopEnv (c := c) (gas := gas) src 1 ok
  refine Sequence.scope (W := U) ?_ rfl
  refine Val.bind (Val.sub (localVar "n" 7 rfl)
    (Val.mul (localVar "word_idx" 1 rfl) (localVar "limbs_per_word" 4 rfl))) ?_
  refine Val.bind (localVar "limbs_per_word" 4 rfl) ?_
  refine Step.seqCons (st1 := s) (V1 := W) (Step.ifTrue (Val.lt (localVar "remaining" 3 rfl)
    (localVar "limbs_per_word" 4 rfl)) (show (1 : U256) ≠ 0 by decide) (Sequence.scope (W := W) ?_ rfl)) ?_
  · exact Val.assign (localVar "remaining" 3 rfl) Step.seqNil
  refine Val.bind (Val.mul (localVar "limbs_in_word" 3 rfl) (localVar "bits" 56 rfl)) ?_
  refine Sequence.cons (Step.ifTrue (Val.lt (localVar "used_bits" 168 rfl) (literal 256))
    (show (1 : U256) ≠ 0 by decide) (Sequence.scope (W := U) ?_ rfl))
  exact Val.assign (Val.and (localVar "ok" ok rfl)
    (Val.lt (Val.load (Val.add (localVar "src" src rfl)
      (Val.mul (localVar "word_idx" 1 rfl) (literal 32))))
      (Val.shl (localVar "used_bits" 168 rfl) (literal 1)))) Step.seqNil

theorem and_word (x y : Bool) : b2w x &&& b2w y = b2w (x && y) := by
  cases x <;> cases y <;> rfl

theorem or_word (x y : Bool) : b2w x ||| b2w y = b2w (x || y) := by
  cases x <;> cases y <;> rfl

theorem zero_word (x : Bool) : b2w (b2w x = 0) = b2w (!x) := by
  cases x <;> rfl

theorem packed_eval (a b : U256) :
    1 &&& testPacked a 224 &&& testPacked b 168 = b2w (packed a b) := by
  rw [testPacked,testPacked,show (1 : U256) = b2w true from rfl,and_word,and_word,Bool.true_and]
  rfl

theorem pack_two (f : FunEnv (Dialect c gas)) (h : TwoWords s src a b) :
    ExecLoop (Dialect c gas) f (loopEnv src 0 1) s packingCond packingPost packingBody
      (loopEnv src 2 (b2w (packed a b))) s .normal := by
  rw [← packed_eval]
  refine Step.loopStep (Val.lt (localVar "word_idx" 0 rfl) (localVar "coord_words" 2 rfl))
    (show (1 : U256) ≠ 0 by decide) (body_first h) (Or.inl rfl)
    (Step.block (Val.assign (Val.add (localVar "word_idx" 0 rfl) (literal 1)) Step.seqNil)) ?_
  refine Step.loopStep (Val.lt (localVar "word_idx" 1 rfl) (localVar "coord_words" 2 rfl))
    (show (1 : U256) ≠ 0 by decide) (body_second h) (Or.inl rfl)
    (Step.block (Val.assign (Val.add (localVar "word_idx" 1 rfl) (literal 1)) Step.seqNil)) ?_
  exact Step.loopDone (Val.lt (localVar "word_idx" 2 rfl) (localVar "coord_words" 2 rfl)) rfl

theorem run_packing (f : FunEnv (Dialect c gas)) (h : TwoWords s src a b) :
    ExecStmt (Dialect c gas) f (packingEnv src 0) s (.block packingCode)
      (packingEnv src (b2w (packed a b))) s .normal := by
  let W : VEnv (Dialect c gas) :=
    ("coord_words",2) :: packingEnv (c := c) (gas := gas) src (b2w (packed a b))
  refine Sequence.scope (W := W) ?_ rfl
  refine Val.assign (literal 1) ?_
  refine Val.bind (Val.div (Val.add (localVar "n" 7 rfl)
      (Val.sub (localVar "limbs_per_word" 4 rfl) (literal 1)))
      (localVar "limbs_per_word" 4 rfl)) ?_
  exact Sequence.cons (Step.forLoop (Val.bind (literal 0) Step.seqNil) (pack_two _ h))

theorem call_packing {parent : FunEnv (Dialect c gas)} {es : List Expr}
    (hf : lookupFun f "check_acc_coord_packing" = some (packingDecl,parent))
    (h : TwoWords s src a b)
    (ha : EvalArgs (Dialect c gas) f V s es (.vals [src,56,7,4] s)) :
    Value f V s (ycall "check_acc_coord_packing" es) (b2w (packed a b)) := by
  have hx := Step.callOk ha hf rfl (run_packing parent h) (Or.inl rfl)
  exact hx

#assert_axioms packed_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms pack_two [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_packing [propext, Classical.choice, Quot.sound] native []
#assert_axioms call_packing [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

