import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Operands

/-! Instruction-level completeness of the existing compact VM decoder. The inverse direction is useful for every one of its constructors, including the constant shortcuts retained on the original path. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

variable {n j k i x t pc fuel : Nat} {xs ys zs bs pre post : List Nat}
  {pool : List Word256} {keys : Vm.Keys} {op : Arithmetic.Op} {ops ops' : List Arithmetic.Op}
  {v : FrR} {e : Direct.Expr FrR} {f : Vm.Frame} {p : QuotientMem}


set_option maxHeartbeats 800000 in
theorem decode_at {v : Vm.Op} (head : byteAt bs pc = .ok v.code)
    (h : v.operands bs pool pc keys) :
    Vm.decodeOp bs pool pc = some v := by
  have ret : ∀ n : Nat, (Except.ok (ε := QVMFault) n).toOption = some n := fun _ => rfl
  cases v <;> simp only [Vm.Op.operands] at h
  all_goals
    simp [Vm.decodeOp,head,ret,Vm.Op.code,
      qOpPushConst,qOpPushConstU8,qOpPushMemLiteral,qOpPushMemU16,qOpPushMemToken,
      qOpPushMemTokenOffset,qOpAdd,qOpMul,qOpNeg,qOpPow5,qOpAddConstU8,qOpMulConstU8,
      qOpAddConst,qOpMulConst,qOpAddMemU16,qOpMulMemU16]
  all_goals
    first
    | (have h1 := h.1; have h2 := h.2.1; simp [h1,h2])
    | (have h1 := h.1; have h2 := h.2; simp [h1,h2])

theorem stop_main (pre post : List Nat) (pool : List Word256) :
    Vm.decodeOp (pre ++ qOpFoldMain :: post) pool pre.length = none := by
  rw [Vm.decodeOp,first]
  rfl

theorem stop_selector (pre post : List Nat) (pool : List Word256) :
    Vm.decodeOp (pre ++ qOpFoldSelector :: post) pool pre.length = none := by
  rw [Vm.decodeOp,first]
  rfl

structure Encodes (pool : List Word256) (keys : Vm.Keys)
    (o : Arithmetic.Op) (v : Vm.Op) : Prop where
  code : o.code = v.code
  length : o.bytes.length = v.width
  width : Octets o.bytes
  operands : ∀ (pre post : List Nat), v.operands (pre ++ (o.bytes ++ post)) pool pre.length keys

theorem Encodes.decode {v : Vm.Op} (h : Encodes pool keys op v) (pre post : List Nat) :
    Vm.decodeOp (pre ++ (op.bytes ++ post)) pool pre.length = some v := by
  apply decode_at _ (h.operands pre post)
  rw [Arithmetic.Op.bytes,List.cons_append,first,h.code]

end Emit

end Qvm

#assert_axioms Qvm.Emit.decode_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.stop_main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.stop_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Encodes.decode [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

