import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Decode

/-! Each arithmetic operand and instruction is encodable under its exact, independently verified memory footprint. -/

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


theorem first_after (pre : List Nat) (a x : Nat) (post : List Nat) :
    byteAt (pre ++ a :: x :: post) (pre.length + 1) = .ok x := by
  rw [byteAt,later]
  rfl

theorem two_after (pre : List Nat) (a n : Nat) (post : List Nat) :
    readU16 (pre ++ a :: (Arithmetic.two n ++ post)) (pre.length + 1) = .ok n := by
  have h := read_two (pre ++ [a]) n post
  rw [List.length_append,List.append_assoc] at h
  exact h

theorem four_after (pre : List Nat) (a n : Nat) (post : List Nat) :
    readU32 (pre ++ a :: (Arithmetic.four n ++ post)) (pre.length + 1) = .ok n := by
  have h := read_four (pre ++ [a]) n post
  rw [List.length_append,List.append_assoc] at h
  exact h

theorem four_offset (pre : List Nat) (a t n : Nat) (post : List Nat) :
    readU32 (pre ++ a :: t :: (Arithmetic.four n ++ post)) (pre.length + 2) = .ok n := by
  have h := read_four (pre ++ [a,t]) n post
  rw [List.length_append,List.append_assoc] at h
  exact h

theorem literal {pre post : List Word256} (hb : pre.length < 65536) (v : FrR) :
    Encodes (pre ++ frWord v :: post) keys (.lit pre.length) (.pushConst pre.length v) := by
  refine ⟨rfl,rfl,(two_width hb).cons (by rw [Arithmetic.Op.code]; decide),?_⟩
  intro as bs
  rw [Vm.Op.operands,Arithmetic.Op.bytes,Arithmetic.Op.payload,List.cons_append,two_after,
    read_const]
  exact ⟨rfl,rfl⟩

def push : QuotientMem → Vm.Op
  | .literal p => .pushMemLiteral p
  | .token t => .pushMemToken t
  | .tokenOffset t p => .pushMemTokenOffset t p

theorem push_effect (p : QuotientMem) (xs : List Vm.Term) :
    (push p).run xs = some (Vm.Term.load (memKey p) :: xs) := by cases p <;> rfl

theorem memory (hf : Vm.fits p = true) (hk : memKey p ∈ keys) :
    Encodes pool keys (.load p) (push p) := by
  cases p with
  | literal p =>
    rw [Vm.fits,decide_eq_true_eq] at hf
    refine ⟨rfl,rfl,(four_width hf.1).cons (by rw [Arithmetic.Op.code]; decide),?_⟩
    intro as bs
    rw [push,Vm.Op.operands,Arithmetic.Op.bytes,Arithmetic.Op.payload,List.cons_append,four_after]
    exact ⟨rfl,hk⟩
  | token t =>
    rw [Vm.fits,decide_eq_true_eq] at hf
    have hw : Octets [t] := List.forall_mem_singleton.mpr (show t < 256 by omega)
    refine ⟨rfl,rfl,hw.cons (by rw [Arithmetic.Op.code]; decide),?_⟩
    intro as bs
    rw [push,Vm.Op.operands,Arithmetic.Op.bytes,Arithmetic.Op.payload,List.cons_append,
      List.cons_append,first_after]
    exact ⟨rfl,hk⟩
  | tokenOffset t p =>
    rw [Vm.fits,decide_eq_true_eq] at hf
    have hw := (four_width hf.2.1).cons (show t < 256 by omega)
    refine ⟨rfl,rfl,hw.cons (by rw [Arithmetic.Op.code]; decide),?_⟩
    intro as bs
    rw [push,Vm.Op.operands,Arithmetic.Op.bytes,Arithmetic.Op.payload,List.cons_append,
      List.cons_append,first_after,four_offset]
    exact ⟨rfl,rfl,hk⟩

theorem neg : Encodes pool keys .neg .neg :=
  ⟨rfl,rfl,by simp [Octets,Arithmetic.Op.bytes,Arithmetic.Op.payload,Arithmetic.Op.code,qOpNeg],
    fun _ _ => trivial⟩

theorem add : Encodes pool keys .add .add :=
  ⟨rfl,rfl,by simp [Octets,Arithmetic.Op.bytes,Arithmetic.Op.payload,Arithmetic.Op.code,qOpAdd],
    fun _ _ => trivial⟩

theorem mul : Encodes pool keys .mul .mul :=
  ⟨rfl,rfl,by simp [Octets,Arithmetic.Op.bytes,Arithmetic.Op.payload,Arithmetic.Op.code,qOpMul],
    fun _ _ => trivial⟩

end Emit

end Qvm

#assert_axioms Qvm.Emit.first_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.two_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.four_after [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.four_offset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.literal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.push_effect [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.memory [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.mul [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

