import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Opcode

/-! The original operand visitor reads the untruncated indices, offsets and gaps in network byte order. Its output is independent of the surrounding byte stream. -/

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


def reads : Arithmetic.Op → List QuotientOperand
  | .lit n => [.konst n true]
  | .load (.literal x) => [.mem "literal" x]
  | .load (.token t) => [.token t 0]
  | .load (.tokenOffset t x) => [.token t x]
  | .selector k n => [.selectorBucket k,.selectorGap n]
  | _ => []

theorem two (pre : List Nat) (n : Nat) (post : List Nat) :
    QuotientValidator.readU16 (pre ++ (Arithmetic.two n ++ post)) pre.length = .ok n := by
  rw [QuotientValidator.readU16,List.drop_left]
  change Except.ok (n / 256 * 256 + n % 256) = Except.ok (ε := QuotientValidationFault) n
  congr 1
  omega

theorem four (pre : List Nat) (n : Nat) (post : List Nat) :
    QuotientValidator.readU32 (pre ++ (Arithmetic.four n ++ post)) pre.length = .ok n := by
  rw [QuotientValidator.readU32,List.drop_left]
  let x := n / 65536
  let y := n % 65536
  change Except.ok ((((x / 256 * 256 + x % 256) * 256 + y / 256) * 256 + y % 256)) =
    Except.ok (ε := QuotientValidationFault) n
  dsimp [x,y]
  congr 1
  omega

theorem step2 (pre post : List Nat) (x v : Nat) :
    QuotientValidator.readU16 (pre ++ (x :: Arithmetic.two v ++ post)) (pre.length + 1) =
      .ok v := by
  simpa only [List.length_append,List.length_singleton,List.append_assoc,List.cons_append,List.nil_append]
    using two (pre ++ [x]) v post

theorem step4 (pre post : List Nat) (x v : Nat) :
    QuotientValidator.readU32 (pre ++ (x :: Arithmetic.four v ++ post)) (pre.length + 1) =
      .ok v := by
  simpa only [List.length_append,List.length_singleton,List.append_assoc,List.cons_append,List.nil_append]
    using four (pre ++ [x]) v post

theorem step2' (pre post : List Nat) (x t v : Nat) :
    QuotientValidator.readU16 (pre ++ (x :: t :: Arithmetic.two v ++ post)) (pre.length + 2) =
      .ok v := by
  simpa only [List.length_append,List.length_singleton,List.append_assoc,List.cons_append,List.nil_append]
    using step2 (pre ++ [x]) post t v

theorem step4' (pre post : List Nat) (x t v : Nat) :
    QuotientValidator.readU32 (pre ++ (x :: t :: Arithmetic.four v ++ post)) (pre.length + 2) =
      .ok v := by
  simpa only [List.length_append,List.length_singleton,List.append_assoc,List.cons_append,List.nil_append]
    using step4 (pre ++ [x]) post t v

theorem second (pre post : List Nat) (x t line : Nat) :
    byteAtPanic (pre ++ (x :: t :: post)) (pre.length+1) line = .ok t := by
  rw [byteAtPanic,later]
  rfl

theorem visit (pre post : List Nat) (u : Arithmetic.Op) :
    visitQuotientOperands (pre ++ (u.bytes ++ post)) pre.length u.code =
      .ok (reads u) := by
  cases u with
  | lit n =>
    change (do let s ← QuotientValidator.readU16
                    (pre ++ (qOpPushConst :: Arithmetic.two n ++ post)) (pre.length+1)
               Except.ok [QuotientOperand.konst s true]) = _
    rw [step2]
    rfl
  | load p =>
    cases p with
    | literal v =>
      change (do let s ← QuotientValidator.readU32
                      (pre ++ (qOpPushMemLiteral :: Arithmetic.four v ++ post)) (pre.length+1)
                 Except.ok [QuotientOperand.mem "literal" s]) = _
      rw [step4]
      rfl
    | token t =>
      change (do let s ← byteAtPanic (pre ++ (qOpPushMemToken :: t :: post)) (pre.length+1) 2376
                 Except.ok [QuotientOperand.token s 0]) = _
      rw [second]
      rfl
    | tokenOffset t v =>
      let bs := pre ++ (qOpPushMemTokenOffset :: t :: Arithmetic.four v ++ post)
      change (do let s ← byteAtPanic bs (pre.length+1) 2377
                 let a ← QuotientValidator.readU32 bs (pre.length+2)
                 Except.ok [QuotientOperand.token s a]) = _
      have h : byteAtPanic bs (pre.length+1) 2377 = .ok t := second pre _ _ _ _
      have e : QuotientValidator.readU32 bs (pre.length+2) = .ok v := step4' pre post _ _ _
      rw [h,e]
      rfl
  | selector k n =>
    let bs := pre ++ (qOpFoldSelector :: k :: Arithmetic.two n ++ post)
    change (do let s ← byteAtPanic bs (pre.length+1) 2385
               let a ← QuotientValidator.readU16 bs (pre.length+2)
               Except.ok [QuotientOperand.selectorBucket s,QuotientOperand.selectorGap a]) = _
    have h : byteAtPanic bs (pre.length+1) 2385 = .ok k := second pre _ _ _ _
    have e : QuotientValidator.readU16 bs (pre.length+2) = .ok n := step2' pre post _ _ _
    rw [h,e]
    rfl
  | _ => rfl

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.four [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.step2 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.step4 [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.step2' [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.step4' [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.second [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.visit [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

