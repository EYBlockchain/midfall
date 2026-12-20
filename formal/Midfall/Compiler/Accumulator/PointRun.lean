import Midfall.Compiler.Accumulator.Store

/-! Execute load_acc_point on all inputs. Only the affine branch calls
the two coordinate decoders. The output window is exactly 128 bytes. -/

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

variable {dst : Nat} {src flag : U256} {x y : Coord}

def AtCoord (s : EvmState) (src : U256) (z : Coord) : Prop :=
  ∃ a b, TwoWords s src a b ∧ z = coordinate a b

theorem AtCoord.call {parent : FunEnv (Dialect c gas)} {es : List Expr}
    (h : AtCoord s src x) (hf : HasHelpers parent l offset)
    (hr : lookupFun f "load_acc_coord" = some (coordDecl,parent))
    (ha : EvalArgs (Dialect c gas) f V s es (.vals [src,56,7,word (2^56),4] s)) :
    EvalExpr (Dialect c gas) f V s (ycall "load_acc_coord" es)
      (.vals [b2w x.ok,x.hi,x.lo] s) := by
  obtain ⟨a,b,hw,rfl⟩ := h
  exact call_coord hf hr hw ha

def pointEnv (dst : Nat) (src ok id : U256) : VEnv (Dialect c gas) :=
  [("dst",word dst),("src",src),("bits",56),("n",7),("base",word (2^56)),("ok",ok),("is_id",id)]

def flags (dst : Nat) (src flag ok id : U256) : VEnv (Dialect c gas) :=
  ("flag",flag) :: ("coord_words",2) :: ("limbs_per_word",4) ::
    pointEnv (c := c) (gas := gas) dst src ok id

def affineVars (dst : Nat) (src flag : U256) (x y : Coord) : VEnv (Dialect c gas) :=
  [("decoded_zero",b2w (zeroAffine x y)),
   ("y_ok",b2w y.ok),("y_hi",y.hi),("y_lo",y.lo),
   ("x_ok",b2w x.ok),("x_hi",x.hi),("x_lo",x.lo)] ++
    flags (c := c) (gas := gas) dst src flag (b2w (nonIdentity x y flag).ok) 0

def affineCode : Body :=
  match pointCode.drop 6 with
  | [.cond _ b] => b
  | _ => []

theorem affine_ok (x y : Coord) (flag : U256) :
    (b2w (flag.ult 2) &&& (b2w x.ok &&& b2w y.ok)) &&&
      b2w (b2w (zeroAffine x y) = 0) = b2w (nonIdentity x y flag).ok := by
  rw [zero_word,and_word,and_word,and_word]
  rfl

set_option maxHeartbeats 600000 in
theorem run_affine (hf : HasHelpers f l offset) (ha : dst+128 ≤ 2^256)
    (hx : AtCoord s src x) (hy : AtCoord s (src+64) y) (flag : U256) :
    ExecStmt (Dialect c gas) ([] :: f)
      (flags dst src flag (b2w (flag.ult 2)) 0) s (.block affineCode)
      (flags dst src flag (b2w (nonIdentity x y flag).ok) 0)
      (put s dst (nonIdentity x y flag)) .normal := by
  have hcoord : lookupFun ([]::[]::f) "load_acc_coord" = some (coordDecl,f) := hf.coord
  refine Sequence.scope (W := affineVars dst src flag x y) ?_ rfl
  refine Step.seqCons (Step.letVal (hx.call hf hcoord ?_) rfl) ?_
  · exact Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil
      (localVar "limbs_per_word" 4 rfl)) (localVar "base" (word (2^56)) rfl))
      (localVar "n" 7 rfl)) (localVar "bits" 56 rfl)) (localVar "src" src rfl)
  refine Step.seqCons (Step.letVal (hy.call hf hcoord ?_) rfl) ?_
  · exact Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons (Step.argsCons Step.argsNil
      (localVar "limbs_per_word" 4 rfl)) (localVar "base" (word (2^56)) rfl))
      (localVar "n" 7 rfl)) (localVar "bits" 56 rfl)) (Val.add (localVar "src" src rfl)
        (Val.mul (localVar "coord_words" 2 rfl) (literal 32)))
  refine Val.assign (Val.and (localVar "ok" (b2w (flag.ult 2)) rfl)
    (Val.and (localVar "x_ok" (b2w x.ok) rfl) (localVar "y_ok" (b2w y.ok) rfl))) ?_
  refine Val.bind (Val.isZero (Val.or
    (Val.or (localVar "x_hi" x.hi rfl) (localVar "x_lo" x.lo rfl))
    (Val.or (localVar "y_hi" y.hi rfl) (localVar "y_lo" y.lo rfl)))) ?_
  refine Val.assign (Val.and (localVar "ok"
      (b2w (flag.ult 2) &&& (b2w x.ok &&& b2w y.ok)) rfl)
    (Val.isZero (localVar "decoded_zero" (b2w (zeroAffine x y)) rfl))) ?_
  rw [affine_ok]
  exact affine (q := nonIdentity x y flag) ha rfl rfl rfl rfl rfl

theorem run_branches (hf : HasHelpers f l offset) (ha : dst+128 ≤ 2^256)
    (hx : AtCoord s src x) (hy : AtCoord s (src+64) y) (flag : U256) :
    ExecStmts (Dialect c gas) ([]::f)
      (flags dst src flag (b2w (flag.ult 2)) (b2w (flag = 1))) s (pointCode.drop 5)
      (flags dst src flag (b2w (point x y flag).ok) (b2w (point x y flag).isId))
      (put s dst (point x y flag)) .normal := by
  by_cases hi : flag = 1
  · subst flag
    rw [point,ite_eq_left rfl]
    let U := flags (c := c) (gas := gas) dst src 1 1 1
    refine Step.seqCons (V1 := U) (st1 := put s dst origin)
      (Step.ifTrue (localVar "is_id" 1 rfl) (show (1 : U256) ≠ 0 by decide)
        (Sequence.scope (W := U) (zeros ha rfl) rfl)) ?_
    exact Sequence.cons (Step.ifFalse (Val.isZero (localVar "is_id" 1 rfl)) rfl)
  rw [point,ite_eq_right hi,show b2w (flag = 1) = 0 by simp only [hi,decide_false]; rfl]
  refine Step.seqCons (Step.ifFalse (localVar "is_id" 0 rfl) rfl) ?_
  exact Sequence.cons (Step.ifTrue (Val.isZero (localVar "is_id" 0 rfl))
    (show (1 : U256) ≠ 0 by decide) (run_affine hf ha hx hy flag))

theorem run_point (hf : HasHelpers f l offset) (ha : dst+128 ≤ 2^256)
    (hx : AtCoord s src x) (hy : AtCoord s (src+64) y)
    (hflag : wordFrom s.env.calldata (src+128).toNat = flag) :
    ExecStmt (Dialect c gas) f (pointEnv dst src 0 0) s (.block pointCode)
      (pointEnv dst src (b2w (point x y flag).ok) (b2w (point x y flag).isId))
      (put s dst (point x y flag)) .normal := by
  subst flag
  let flag := wordFrom s.env.calldata (src+128).toNat
  refine Sequence.scope (W := flags dst src flag
    (b2w (point x y flag).ok) (b2w (point x y flag).isId)) ?_ rfl
  refine Val.bind (literal 4) ?_
  refine Val.bind (Val.div (Val.add (localVar "n" 7 rfl)
    (Val.sub (localVar "limbs_per_word" 4 rfl) (literal 1))) (localVar "limbs_per_word" 4 rfl)) ?_
  refine Val.bind (Val.load (Val.add (localVar "src" src rfl)
    (Val.mul (Val.mul (literal 2) (localVar "coord_words" 2 rfl)) (literal 32)))) ?_
  refine Val.assign (Val.lt (localVar "flag" flag rfl) (literal 2)) ?_
  refine Val.assign (Val.eq (localVar "flag" flag rfl) (literal 1)) ?_
  exact run_branches hf ha hx hy flag

#assert_axioms run_affine [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_branches [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_point [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Accumulator

