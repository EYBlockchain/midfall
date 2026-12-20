import Midfall.Compiler.Coverage.Vm.CarrySteps

/-! Verify the concrete accumulator loop bodies at each emitted limb and word position. -/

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

def pieces : Body → E × Body × Body
  | [.forLoop _ e post body] => (e,post,body)
  | _ => (ylit 0,[],[])

def shift := pieces (Accumulator.shiftCode.drop 1)
def pack := pieces (Accumulator.packingCode.drop 2)

def shiftVars (src : U256) (j : Nat) : Vars :=
  [("i",.number (word j)),("mask",.number (word (2 ^ 56 - 1))),
   ("src",.number src),("bits",.number 56),("n",.number 7),
   ("base",.number (word (2 ^ 56))),("limbs_per_word",.number 4),
   ("hi",if j < 5 then .number 0 else .unknown),
   ("lo",if j = 0 then .number 0 else .unknown)]

def shiftNext (src : U256) (j : Nat) : Vars :=
  ("i",.number (word j)) :: (shiftVars src (j+1)).tail

def packVars (src : U256) (j : Nat) : Vars :=
  [("word_idx",.number (word j)),("coord_words",.number 2),("src",.number src),
   ("bits",.number 56),("n",.number 7),("limbs_per_word",.number 4),
   ("ok",if j = 0 then .number 1 else .unknown)]

def packNext (src : U256) (j : Nat) : Vars :=
  ("word_idx",.number (word j)) :: (packVars src (j+1)).tail

theorem shift_step {j : Nat} (hj : j < 7) :
    One P key fs (shiftVars src j) (.block shift.2.2) (shiftNext src j) 24 := by
  apply One.pure
  intro m h
  interval_cases j <;> rfl

theorem pack_step {j : Nat} (hj : j < 2) :
    One P key fs (packVars src j) (.block pack.2.2) (packNext src j) 24 := by
  apply One.pure
  intro m h
  interval_cases j <;> rfl

#assert_axioms shift_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms pack_step [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
