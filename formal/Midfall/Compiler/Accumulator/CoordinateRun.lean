import Midfall.Compiler.Accumulator.Coordinate

/-! Execute the sentinel test and both possible repairs of the shifted
coordinate. Branch selection and carry depend on the actual words. -/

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

variable {src a b hi lo : U256} {ok : Bool}

theorem run_sentinel (f : FunEnv (Dialect c gas)) (s : EvmState) (hi lo : U256) :
    ExecStmt (Dialect c gas) f [("hi",hi),("lo",lo),("yes",0)] s (.block sentinelCode)
      [("hi",hi),("lo",lo),("yes",b2w (sentinel hi lo))] s .normal := by
  let U : VEnv (Dialect c gas) := [("hi",hi),("lo",lo),("yes",b2w (sentinel hi lo))]
  refine Sequence.scope (W := U) ?_ rfl
  unfold U
  rw [sentinel,← and_word]
  exact Val.assign (Val.and
    (Val.eq (localVar "hi" hi rfl) (literal accFpHi))
    (Val.eq (localVar "lo" lo rfl) (literal accFpMinusOneLo))) Step.seqNil

theorem call_sentinel {parent : FunEnv (Dialect c gas)} {es : List Expr}
    (hf : lookupFun f "is_bls_p_minus_one" = some (sentinelDecl,parent))
    (ha : EvalArgs (Dialect c gas) f V s es (.vals [hi,lo] s)) :
    Value f V s (ycall "is_bls_p_minus_one" es) (b2w (sentinel hi lo)) := by
  have hx := Step.callOk ha hf rfl (run_sentinel parent s hi lo) (Or.inl rfl)
  exact hx

def coordEnv (src ok hi lo : U256) : VEnv (Dialect c gas) :=
  [("src",src),("bits",56),("n",7),("base",word (2^56)),("limbs_per_word",4),
   ("ok",ok),("hi",hi),("lo",lo)]

def marked (src ok hi lo flag : U256) : VEnv (Dialect c gas) :=
  ("was_p_minus_one",flag) :: coordEnv (c := c) (gas := gas) src ok hi lo

theorem pad_eval (ok : Bool) (hi : U256) :
    b2w ok &&& b2w (hi.ult ((1 : U256) <<< 128)) =
      b2w (ok && hi.ult (word (2^128))) := and_word _ _

theorem run_post (f : FunEnv (Dialect c gas)) (s : EvmState) (src hi lo : U256)
    (ok : Bool) :
    ExecStmts (Dialect c gas) f
      (marked src (b2w (ok && allowed hi lo)) hi lo (b2w (sentinel hi lo))) s
      (coordCode.drop 4)
      (marked src (b2w (finish ok hi lo).ok) (finish ok hi lo).hi (finish ok hi lo).lo
        (b2w (sentinel hi lo))) s .normal := by
  simp only [finish,post,← pad_eval]
  cases hs : sentinel hi lo with
  | true =>
    let U := marked (c := c) (gas := gas) src (b2w (ok && allowed hi lo)) 0 0 1
    refine Step.seqCons (V1 := U) (st1 := s)
      (Step.ifTrue (localVar "was_p_minus_one" 1 rfl) (show (1 : U256) ≠ 0 by decide)
        (Sequence.scope (W := U) ?_ rfl)) ?_
    · exact Val.assign (literal 0) (Val.assign (literal 0) Step.seqNil)
    refine Step.seqCons (Step.ifFalse (Val.isZero (localVar "was_p_minus_one" 1 rfl)) rfl) ?_
    exact Val.assign (Val.and (localVar "ok" (b2w (ok && allowed hi lo)) rfl)
      (Val.lt (localVar "hi" 0 rfl) (Val.shl (literal 128) (literal 1)))) Step.seqNil
  | false =>
    let next := lo + 1
    let up := hi + b2w (next.ult lo)
    let U := marked (c := c) (gas := gas) src (b2w (ok && allowed hi lo)) up next 0
    refine Step.seqCons (Step.ifFalse (localVar "was_p_minus_one" 0 rfl) rfl) ?_
    refine Step.seqCons (V1 := U) (st1 := s)
      (Step.ifTrue (Val.isZero (localVar "was_p_minus_one" 0 rfl)) (show (1 : U256) ≠ 0 by decide)
        (Sequence.scope (W := ("next_lo",next)::U) ?_ rfl)) ?_
    · refine Val.bind (Val.add (localVar "lo" lo rfl) (literal 1)) ?_
      refine Val.assign (Val.add (localVar "hi" hi rfl)
        (Val.lt (localVar "next_lo" next rfl) (localVar "lo" lo rfl))) ?_
      exact Val.assign (localVar "next_lo" next rfl) Step.seqNil
    exact Val.assign (Val.and (localVar "ok" (b2w (ok && allowed hi lo)) rfl)
      (Val.lt (localVar "hi" up rfl) (Val.shl (literal 128) (literal 1)))) Step.seqNil

theorem allowed_word (ok : Bool) (hi lo : U256) :
    b2w ok &&& (b2w (hi.ult (word accFpHi)) |||
      (b2w (hi = word accFpHi) &&& b2w (b2w ((word accFpMinusOneLo).ult lo) = 0))) =
      b2w (ok && allowed hi lo) := by
  rw [zero_word,and_word,or_word,and_word]
  rfl

set_option maxHeartbeats 750000 in
theorem run_coord (hf : HasHelpers f l offset) (h : TwoWords s src a b) :
    ExecStmt (Dialect c gas) f (coordEnv src 0 0 0) s (.block coordCode)
      (coordEnv src (b2w (coordinate a b).ok) (coordinate a b).hi (coordinate a b).lo)
      s .normal := by
  let hi := highWord b
  let lo := lowWord a b
  let ok := packed a b
  refine Sequence.scope (W := marked src (b2w (coordinate a b).ok)
    (coordinate a b).hi (coordinate a b).lo (b2w (sentinel hi lo))) ?_ rfl
  refine Val.assign (call_packing (parent := f) (show lookupFun ([]::f)
    "check_acc_coord_packing" = some (packingDecl,f) from hf.packing) h ?_) ?_
  · exact Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil
      (localVar "limbs_per_word" 4 rfl)) (localVar "n" 7 rfl))
      (localVar "bits" 56 rfl)) (localVar "src" src rfl)
  refine Step.seqCons (Step.assignVal (call_shift (parent := f)
    (show lookupFun ([]::f) "load_acc_coord_shifted" = some (shiftDecl,f) from hf.shift)
    h ?_) rfl) ?_
  · exact Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil
      (localVar "limbs_per_word" 4 rfl)) (localVar "base" (word (2^56)) rfl))
      (localVar "n" 7 rfl)) (localVar "bits" 56 rfl)) (localVar "src" src rfl)
  refine Val.assign (Val.and (localVar "ok" (b2w ok) rfl) (Val.or
    (Val.lt (localVar "hi" hi rfl) (literal accFpHi)) (Val.and
      (Val.eq (localVar "hi" hi rfl) (literal accFpHi))
      (Val.isZero (Val.gt (localVar "lo" lo rfl) (literal accFpMinusOneLo)))))) ?_
  rw [allowed_word]
  refine Val.bind (call_sentinel (parent := f)
    (show lookupFun ([]::f) "is_bls_p_minus_one" = some (sentinelDecl,f) from hf.sentinel)
    (Step.argsCons (Step.argsCons Step.argsNil (localVar "lo" lo rfl)) (localVar "hi" hi rfl))) ?_
  exact run_post _ _ src hi lo ok

theorem coord_results (src : U256) (z : Coord) :
    (coordDecl (c := c) (gas := gas)).rets.map (fun r =>
      ((coordEnv (c := c) (gas := gas) src (b2w z.ok) z.hi z.lo).get r).getD
        (Dialect c gas).zero) = [b2w z.ok,z.hi,z.lo] := by
  rfl

theorem call_coord {parent : FunEnv (Dialect c gas)} {es : List Expr}
    (hf : HasHelpers parent l offset)
    (hr : lookupFun f "load_acc_coord" = some (coordDecl,parent))
    (h : TwoWords s src a b)
    (ha : EvalArgs (Dialect c gas) f V s es (.vals [src,56,7,word (2^56),4] s)) :
    EvalExpr (Dialect c gas) f V s (ycall "load_acc_coord" es)
      (.vals [b2w (coordinate a b).ok,(coordinate a b).hi,(coordinate a b).lo] s) := by
  have hx := Step.callOk ha hr rfl (run_coord hf h) (Or.inl rfl)
  rw [coord_results (c := c) (gas := gas) src (coordinate a b)] at hx
  exact hx

#assert_axioms call_sentinel [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_post [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_coord [propext, Classical.choice, Quot.sound] native []
#assert_axioms call_coord [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

