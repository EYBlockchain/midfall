import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.ReferenceStep

/-! Exact subprogram boundaries in the generator’s own walkers. A sequential reference trace runs to the end and the certification walker sees the following fold, regardless of prefix placement or suffix bytes. -/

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

namespace Ref

open Midfall.Generator.QuotientCertify

variable {m n t : QuotientRefMemory} {x y : QVMFr} {p : QuotientMem}
  {d a base j k pc fuel : Nat} {pre post : List Nat}
  {ops ops' : List Arithmetic.Op} {u : Arithmetic.Op} {pool : List Word256}
  {xs ys zs : List QVMFr} {v : FrR} {f : Vm.Frame} {e : Direct.Expr FrR}
  {g r₀ : QuotientExpr}


theorem opcode (pre post : List Nat) (u : Arithmetic.Op) :
    (pre ++ (u.bytes ++ post)).getD pre.length 0 = u.code := by
  rw [Arithmetic.Op.bytes,List.cons_append,code_at]

theorem length (pre post : List Nat) (u : Arithmetic.Op) :
    QuotientBuilder.quotientOpLen (pre ++ (u.bytes ++ post)) pre.length =
      .ok u.bytes.length := by
  have h := Check.fixed u
  have hx : QuotientBuilder.walkByte (pre ++ (u.bytes ++ post)) pre.length =
      .ok u.code := by rw [QuotientBuilder.walkByte,List.drop_left]; rfl
  simp only [QuotientBuilder.quotientOpLen,hx,bind,Except.bind,h.run1,h.run2,
    h.affine,h.limbs,h.size,Bool.false_eq_true,ite_false]

theorem live (pre post : List Nat) (u : Arithmetic.Op) :
    pre.length < (pre ++ (u.bytes ++ post)).length := by
  have := Check.op_width u
  simp only [List.length_append]
  omega

theorem Sequence.loop (h : Sequence pool ops xs ys m n) (pre : List Nat)
    (hf : ops.length ≤ fuel) :
    evalQuotientIdentityLoop.go (pre ++ bytes ops) pool fuel pre.length xs m = .ok (ys,n) := by
  induction h generalizing pre fuel with
  | nil => cases fuel <;> simp [evalQuotientIdentityLoop.go,bytes]
  | @cons u ops xs ys zs m n t h _ ih =>
    cases fuel with
    | zero => simp at hf
    | succ j =>
      have hx := ih (pre ++ u.bytes) (Nat.le_of_succ_le_succ hf)
      rw [List.length_append,List.append_assoc] at hx
      rw [bytes_cons,evalQuotientIdentityLoop.go,ite_eq_left (live ..),opcode,h.runs]
      exact hx

theorem Sequence.identity (h : Sequence pool ops [] [x] m n) :
    evalQuotientIdentity (bytes ops) pool m = .ok (x,n) := by
  have hx : evalQuotientIdentityLoop (bytes ops) pool 0 [] m = .ok ([x],n) :=
    h.loop [] (capacity ops)
  rw [evalQuotientIdentity,hx]
  rfl

theorem stop (pre post : List Nat) (start fuel : Nat) (u : Arithmetic.Op)
    (h : (u.code == qOpFoldMain || u.code == qOpFoldSelector) = true) :
    identitySegment.go (pre ++ (u.bytes ++ post)) start (fuel+1) pre.length =
      .ok (pre.length,u.code) := by
  rw [identitySegment.go,ite_eq_left (live ..),opcode]
  exact ite_eq_left h

theorem Sequence.walk (h : Sequence pool ops xs ys m n)
    (pre post : List Nat) (start : Nat) (fold : Arithmetic.Op)
    (hs : (fold.code == qOpFoldMain || fold.code == qOpFoldSelector) = true)
    (hf : ops.length < fuel) :
    identitySegment.go (pre ++ (bytes ops ++ (fold.bytes ++ post))) start fuel pre.length =
      .ok ((pre ++ bytes ops).length,fold.code) := by
  induction h generalizing pre fuel with
  | nil =>
    cases fuel with
    | zero => omega
    | succ j =>
      simp only [bytes,List.flatMap_nil,List.append_nil,List.nil_append]
      exact stop _ _ _ _ _ hs
  | @cons u ops xs ys zs m n t h _ ih =>
    cases fuel with
    | zero => omega
    | succ j =>
      have hx := ih (pre ++ u.bytes) (Nat.lt_of_succ_lt_succ hf)
      rw [List.length_append,List.append_assoc,List.append_assoc] at hx
      rw [bytes_cons,List.append_assoc u.bytes,identitySegment.go,ite_eq_left (live ..),opcode]
      simp only [h.body,h.pure,Bool.false_eq_true,ite_false,length]
      exact hx

theorem Sequence.segment (h : Sequence pool ops xs ys m n)
    (pre post : List Nat) (fold : Arithmetic.Op)
    (hs : (fold.code == qOpFoldMain || fold.code == qOpFoldSelector) = true) :
    identitySegment (pre ++ (bytes ops ++ (fold.bytes ++ post))) pre.length =
      .ok ((pre ++ bytes ops).length,fold.code) := by
  apply h.walk pre post pre.length fold hs
  have := capacity ops
  have := Check.op_width fold
  simp only [List.length_append]
  omega

end Ref

end Emit

end Qvm

#assert_axioms Qvm.Emit.Ref.opcode [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.live [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Sequence.loop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Sequence.identity [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.stop [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Sequence.walk [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Ref.Sequence.segment [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

