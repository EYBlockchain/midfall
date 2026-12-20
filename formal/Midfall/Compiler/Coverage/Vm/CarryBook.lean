import Midfall.Compiler.Coverage.SyntaxTraceCalls
import Midfall.Compiler.Coverage.SyntaxKeyPreload
import Midfall.Compiler.Decider.Routines

/-! Lexical declarations for the public accumulator memory check, recovered from the same verifier body. -/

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

structure Book (l : Vm.Plan) (i : Nat) (fs parent : Funs) : Prop where
  shift : Resolves fs "load_acc_coord_shifted" shiftDecl parent
  sentinel : Resolves fs "is_bls_p_minus_one" sentinelDecl parent
  packing : Resolves fs "check_acc_coord_packing" packingDecl parent
  coord : Resolves fs "load_acc_coord" coordDecl parent
  point : Resolves fs "load_acc_point" pointDecl parent
  validate : Resolves fs "validate_public_accumulator" (validateDecl l i) parent

theorem Book.checked (hc : Decider.Routine.carryCheck l i whole = true) :
    Book l i [hoist evm whole] [hoist evm whole] := by
  simp only [Decider.Routine.carryCheck,Bool.and_eq_true] at hc
  obtain ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩ := hc
  exact ⟨.checked ha,.checked hb,.checked hc,.checked hd,.checked he,.checked hf⟩

theorem Book.push (hb : Book l i fs parent) : Book l i ([]::fs) parent :=
  ⟨hb.shift.push,hb.sentinel.push,hb.packing.push,hb.coord.push,hb.point.push,hb.validate.push⟩

def constants : Values := [.number 56,.number 7,.number (word (2 ^ 56)),.number 4]
def params (src : U256) := Value.number src :: constants

#assert_axioms Book.checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Book.push [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
