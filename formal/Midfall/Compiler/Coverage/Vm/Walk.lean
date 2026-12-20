import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Access

/-! A compositional judgment for the original VM validator. Both passes visit exactly the arithmetic instruction boundaries. The first carries stack depth and its high-water mark. The second rechecks each operand in the final memory model. -/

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


structure Tick (model : QuotientOperandModel) (u : Arithmetic.Op)
    (d s d' s' : Nat) : Prop where
  known : Known u
  step : ∀ i, applyQuotientStackEffect u.code i d s = .ok (d',s')
  check : ∀ i, forEachM (reads u) (checkQuotientOperand model i) = .ok ()

inductive Run (model : QuotientOperandModel) :
    Nat → Nat → List Arithmetic.Op → Nat → Nat → Prop
  | nil {d s : Nat} : Run model d s [] d s
  | cons {d s d₁ s₁ d' s' : Nat} {u : Arithmetic.Op} {tail : List Arithmetic.Op} : Tick model u d s d₁ s₁ →
      Run model d₁ s₁ tail d' s' → Run model d s (u :: tail) d' s'

theorem Tick.one (h : Tick model u d s d' s') : Run model d s [u] d' s' :=
  .cons h .nil

theorem Run.append {d₂ s₂ : Nat} (h : Run model d s ops d' s')
    (h' : Run model d' s' ops' d₂ s₂) : Run model d s (ops ++ ops') d₂ s₂ := by
  induction h with
  | nil => exact h'
  | cons t _ ih => exact .cons t (ih h')

theorem valid_byte (h : Octets bs) : requireByteProgram bs = .ok () := by
  suffices hv : ∀ i, firstNonByte bs i = none by rw [requireByteProgram,hv]
  induction bs with
  | nil => intro i; rfl
  | cons x xs ih =>
    intro i
    rw [firstNonByte,ite_eq_left (h _ List.mem_cons_self)]
    exact ih (List.forall_mem_cons.mp h).2 _

theorem progress (pre : List Nat) (u : Arithmetic.Op) (ops : List Arithmetic.Op) :
    pre.length < (pre ++ (u.bytes ++ bytes ops)).length := by
  simp only [List.length_append]
  have := op_width u
  omega

theorem Run.first_pass (h : Run model d s ops d' s') (pre : List Nat)
    (hf : ops.length ≤ fuel) :
    validateQuotientProgramGo (pre ++ bytes ops) fuel pre.length d s =
      quotientProgramFinishCheck d' s' := by
  induction h generalizing pre fuel with
  | nil =>
    cases fuel <;> simp [bytes,validateQuotientProgramGo]
  | @cons d s d₁ s₁ d' s' u tail t _ ih =>
    cases fuel with
    | zero => simp at hf
    | succ n =>
      have hx := ih (pre ++ u.bytes) (Nat.le_of_succ_le_succ hf)
      rw [List.length_append,List.append_assoc] at hx
      simp only [bytes_cons,validateQuotientProgramGo,
        ite_eq_right (not_le.mpr (progress pre u tail)),decode _ _ t.known,t.step,
        bind,Except.bind,hx]

def walk (pc : Nat) : List Arithmetic.Op → List QuotientBytecodeOp
  | [] => []
  | u :: tail => (pc,u.code,u.bytes.length) :: walk (pc+u.bytes.length) tail

theorem walk_eq (pre : List Nat) (acc : List QuotientBytecodeOp)
    (hf : ops.length ≤ fuel) :
    quotientBytecodeOpsGo (pre ++ bytes ops) fuel pre.length acc =
      .ok (acc.reverse ++ walk pre.length ops) := by
  induction ops generalizing acc pre fuel with
  | nil => cases fuel <;> simp [walk,bytes,quotientBytecodeOpsGo]
  | cons u tail ih =>
    cases fuel with
    | zero => simp at hf
    | succ n =>
      have hx := ih (pre ++ u.bytes) ((pre.length,u.code,u.bytes.length)::acc)
        (Nat.le_of_succ_le_succ hf)
      rw [List.length_append,List.append_assoc,List.reverse_cons,List.append_assoc] at hx
      simp only [bytes_cons,quotientBytecodeOpsGo,
        ite_eq_left (progress pre u tail),first_op,len,bind,Except.bind,hx,walk,
        List.singleton_append]

def checkAt (model : QuotientOperandModel) (bs : List Nat) (op : Nat × Nat) :
    VResult Unit := do
  let args ← visitQuotientOperands bs op.1 op.2
  forEachM args (checkQuotientOperand model op.1)

def sites (xs : List QuotientBytecodeOp) := xs.map fun (idx, code, _) => (idx,code)

theorem Run.second_pass (h : Run model d s ops d' s') (pre : List Nat) :
    forEachM (sites (walk pre.length ops)) (checkAt model (pre ++ bytes ops)) = .ok () := by
  induction h generalizing pre with
  | nil => rfl
  | @cons d s d₁ s₁ d' s' u tail t _ ih =>
    have hx := ih (pre ++ u.bytes)
    rw [List.length_append,List.append_assoc] at hx
    have ht : checkAt model (pre ++ (u.bytes ++ bytes tail)) (pre.length,u.code) = .ok () := by
      simp only [checkAt,visit,bind,Except.bind,t.check]
    rw [bytes_cons,walk,sites,List.map_cons,forEachM]
    simp only [ht,bind,Except.bind]
    exact hx

theorem walks (h : Octets (bytes ops)) :
    quotientBytecodeOps (bytes ops) = .ok (walk 0 ops) := by
  rw [quotientBytecodeOps,valid_byte h]
  exact walk_eq [] [] (capacity ops)

theorem Run.valid (h : Run model 0 0 ops 0 s) (hw : Octets (bytes ops))
    (hs : s ≤ model.stackWords) :
    validateQuotientProgramOperands (bytes ops) model = .ok () := by
  have h₁ : validateQuotientProgram (bytes ops) = .ok s := by
    rw [validateQuotientProgram,valid_byte hw]
    exact h.first_pass [] (capacity ops)
  simp only [validateQuotientProgramOperands,valid_byte hw,h₁,
    ite_eq_right (not_lt.mpr hs),walks hw,bind,Except.bind]
  exact h.second_pass []

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.Tick.one [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Run.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.valid_byte [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.progress [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Run.first_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.walk_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Run.second_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.walks [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Run.valid [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

