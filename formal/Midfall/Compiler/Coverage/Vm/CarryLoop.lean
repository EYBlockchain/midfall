import Midfall.Compiler.Coverage.Vm.CarryIteration
import Midfall.Compiler.Coverage.Vm.CarryCycle

/-! Instantiate the loop argument at all seven radix limbs and both packed calldata words. -/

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

theorem shift_cycle : Cycle key fs shift (shiftVars src) (shiftNext src) 7 := by
  refine ⟨?_,fun _ hj _ => shift_step hj,?_⟩
  · intro j hj m h
    interval_cases j <;> rfl
  · intro j hj P
    apply One.pure
    intro m h
    interval_cases j <;> rfl

theorem pack_cycle : Cycle key fs pack (packVars src) (packNext src) 2 := by
  refine ⟨?_,fun _ hj _ => pack_step hj,?_⟩
  · intro j hj m h
    interval_cases j <;> rfl
  · intro j hj P
    apply One.pure
    intro m h
    interval_cases j <;> rfl

theorem shift_loop (hd : 32 ≤ d) :
    One P key fs (shiftVars src 0).tail
      (.forLoop [ylet "i" (ylit 0)] shift.1 shift.2.1 shift.2.2)
      (shiftVars src 7).tail (d+1) := by
  apply Cycle.start (shift_cycle (src := src)) _ rfl hd
  intro m h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hd
  rfl

theorem pack_loop (hd : 32 ≤ d) :
    One P key fs (packVars src 0).tail
      (.forLoop [ylet "word_idx" (ylit 0)] pack.1 pack.2.1 pack.2.2)
      (packVars src 2).tail (d+1) := by
  apply Cycle.start (pack_cycle (src := src)) _ rfl (by omega)
  intro m h
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' hd
  rfl

#assert_axioms shift_cycle [propext, Classical.choice, Quot.sound] native []
#assert_axioms pack_cycle [propext, Classical.choice, Quot.sound] native []
#assert_axioms shift_loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms pack_loop [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Permission.Carry
