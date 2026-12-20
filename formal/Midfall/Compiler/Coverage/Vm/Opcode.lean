import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Generate

/-! Check both instruction walkers used by the original lowering validator. This fragment uses only fixed-width instructions. Bounds and token membership are verified even when a packet occurs between arbitrary instruction prefixes and suffixes. -/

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

namespace Check

open Midfall.Generator.QuotientValidator

variable {n j k i x t pc fuel line d s d' s' : Nat} {pre post bs : List Nat}
  {u : Arithmetic.Op} {ops ops' : List Arithmetic.Op} {model : QuotientOperandModel}
  {p : QuotientMem} {e : QuotientExpr}


structure Fixed (u : Arithmetic.Op) : Prop where
  run1 : (u.code == qOpRunAddMulMemMemConstU8) = false
  run2 : (u.code == qOpRunAddMulConstU8MemU16) = false
  affine : (u.code == qOpAffineSum) = false
  limbs : (u.code == qOpModarith7) = false
  size : quotientOpcodeByteLen u.code = some u.bytes.length
  token : (u.code == qOpPushMemToken || u.code == qOpPushMemTokenOffset) = u.token.isSome

theorem fixed (u : Arithmetic.Op) : Fixed u := by
  cases u with
  | load p => cases p <;> constructor <;> rfl
  | _ => constructor <;> rfl

theorem hasSpec (u : Arithmetic.Op) : ∃ spec, quotientOpcodeSpec u.code = some spec := by
  have h := (fixed u).size
  unfold quotientOpcodeByteLen at h
  cases he : quotientOpcodeSpec u.code with
  | some spec => exact ⟨spec,rfl⟩
  | none => rw [he] at h; cases h

def Known (u : Arithmetic.Op) : Prop :=
  ∀ t, u.token = some t → (quotientVmSpec.memTokens.any fun m => m.token == t) = true

theorem token_read (ht : u.token = some t) :
    byteAtPanic (pre ++ (u.bytes ++ post)) (pre.length + 1) line = .ok t := by
  rw [byteAtPanic,later]
  cases u with
  | load p =>
    cases p <;> simp only [Arithmetic.Op.token] at ht <;> cases ht <;> rfl
  | _ => cases ht

theorem first_op (u : Arithmetic.Op) (pre post : List Nat) (line : Nat) :
    byteAtPanic (pre ++ (u.bytes ++ post)) pre.length line = .ok u.code := by
  rw [byteAtPanic,List.drop_left]
  rfl

theorem require_ok (h : pc + n ≤ bs.length) (why : String) :
    requireQuotientBytes bs pc n why = .ok () := by
  simp only [requireQuotientBytes,not_lt.mpr (Nat.le_add_right pc n),
    ite_false,not_lt.mpr h]

theorem op_width (u : Arithmetic.Op) : 1 ≤ u.bytes.length := Nat.succ_le_succ (Nat.zero_le _)

theorem len (pre post : List Nat) (u : Arithmetic.Op) :
    quotientOpLen (pre ++ (u.bytes ++ post)) pre.length = .ok u.bytes.length := by
  have h := fixed u
  simp only [quotientOpLen,first_op,bind,Except.bind,h.run1,h.run2,
    h.affine,h.limbs,h.size,Bool.false_eq_true,ite_false]

theorem len_checked (pre post : List Nat) (u : Arithmetic.Op) :
    quotientByteInstructionLenChecked (pre ++ (u.bytes ++ post)) pre.length =
      .ok u.bytes.length := by
  have h := fixed u
  have hx : pre.length + u.bytes.length ≤ (pre ++ (u.bytes ++ post)).length := by
    simp only [List.length_append]
    omega
  simp only [quotientByteInstructionLenChecked,first_op,bind,Except.bind,
    h.run1,h.run2,h.affine,h.limbs,h.size,Bool.false_eq_true,ite_false,require_ok hx]

theorem decode (pre post : List Nat) (h : Known u) :
    decodeByteQuotientInstruction (pre ++ (u.bytes ++ post)) pre.length =
      .ok (u.code,u.bytes.length) := by
  obtain ⟨spec,hs⟩ := hasSpec u
  have hn : u.bytes.length ≠ 0 := Nat.ne_of_gt (op_width u)
  have hx : pre.length + 1 ≤ (pre ++ (u.bytes ++ post)).length := by
    simp only [List.length_append]
    have := op_width u
    omega
  simp only [decodeByteQuotientInstruction,require_ok hx,first_op,hs,len_checked,
    (fixed u).token,bind,Except.bind,beq_eq_false_iff_ne.mpr hn,Bool.false_eq_true,ite_false]
  cases ht : u.token with
  | none => rfl
  | some t =>
    rw [token_read ht]
    simp only [validateQuotientMemToken,h t ht,ite_true]
    rfl

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.fixed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.hasSpec [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.token_read [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.first_op [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.require_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.op_width [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.len [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.len_checked [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.decode [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

