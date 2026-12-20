import Midfall.Compiler.Coverage.Vm.CarryWrite
import Midfall.Compiler.Coverage.Vm.CarryCoordinate

/-! Both representations of a decoded accumulator point write four words to its reserved G1 slot. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 16384

namespace Midfall.CheckedGenerator.Coverage.Permission.Carry

open Midfall Midfall.Yul
open Source (Body)
open Scope (S E)
open YulSemantics.EVM
open YulSemantics (lookupFun hoist)
open Permissions
open Syntax.Access
open Direct (word num)
open Accumulator (shiftDecl sentinelDecl packingDecl coordDecl pointDecl validateDecl)
open Midfall.Lowering.GenAst (yvar yop ylit ycall ylet yset yexpr yif yblock)
variable {key : Option (List UInt8)} {fs parent : Funs} {whole b : Body}
  {l : Vm.Plan} {i d p q n m : Nat} {xs ys : Vars} {vs : Values} {h k : Heap}
  {v u : Value} {src : U256} {cell : Cell} {s : S} {e : E}
  {x : String} {post : Vars → Heap → Prop}
  {ns : List String} {es : List E} {ws : Values} {zs : Vars}
  {P : Heap → Prop} {α : Type}

def arm : Body → Body
  | .cond _ b :: _ => b
  | _ => []

def pointBase (p : Nat) (src : U256) (v u : Value) : Vars :=
  [("dst",.number (word p)),("src",.number src),("bits",.number 56),("n",.number 7),
   ("base",.number (word (2 ^ 56))),("ok",v),("is_id",u)]

def pointVars (p : Nat) (src : U256) (v u : Value) : Vars :=
  ("flag",.unknown) :: ("coord_words",.number 2) :: ("limbs_per_word",.number 4) ::
    pointBase p src v u

def idArm := arm (Accumulator.pointCode.drop 5)
def nonIdArm := arm (Accumulator.pointCode.drop 6)

def flags (p : Nat) (src : U256) := pointVars p src .unknown .unknown
def xVals (p : Nat) (src : U256) : Vars :=
  [("x_ok",.unknown),("x_hi",.unknown),("x_lo",.unknown)] ++ flags p src
def yVals (p : Nat) (src : U256) : Vars :=
  [("y_ok",.unknown),("y_hi",.unknown),("y_lo",.unknown)] ++ xVals p src
def decoded (p : Nat) (src : U256) : Vars := ("decoded_zero",.unknown) :: yVals p src

theorem pointZero (hf : Frame P p 128) :
    Many P key fs (flags p src) idArm (flags p src) 32 := by
  refine One.cons (One.store (v := .number 0)
    (hf.sub (i := p) le_rfl (by omega)) (by intros; rfl)) ?_
  refine One.cons (One.offset (v := .number 0) (j := 32) hf (by decide)
    (by intros; rfl)) ?_
  refine One.cons (One.offset (v := .number 0) (j := 64) hf (by decide)
    (by intros; rfl)) ?_
  refine One.cons (One.offset (v := .number 0) (j := 96) hf (by decide)
    (by intros; rfl)) ?_
  exact .nil (by decide)

theorem pointData (hf : Frame P p 128) :
    Many P key fs (decoded p src) (nonIdArm.drop 5) (decoded p src) 32 := by
  refine One.cons (One.store (v := .unknown)
    (hf.sub (i := p) le_rfl (by omega)) (by intros; rfl)) ?_
  refine One.cons (One.offset (v := .unknown) (j := 32) hf (by decide)
    (by intros; rfl)) ?_
  refine One.cons (One.offset (v := .unknown) (j := 64) hf (by decide)
    (by intros; rfl)) ?_
  refine One.cons (One.offset (v := .unknown) (j := 96) hf (by decide)
    (by intros; rfl)) ?_
  exact .nil (by decide)

#assert_axioms pointZero [propext, Classical.choice, Quot.sound] native []
#assert_axioms pointData [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
