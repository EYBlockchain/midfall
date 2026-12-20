import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Walk

/-! Concrete stack transitions. Fold boundaries consume exactly one value. Each native marker requires depth zero. -/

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


def Allowed (model : QuotientOperandModel) (p : QuotientMem) : Prop :=
  Known (.load p) ∧ ∀ pc, forEachM (reads (.load p)) (checkQuotientOperand model pc) = .ok ()

theorem push (u : Arithmetic.Op) (h : u.code = qOpPushConst ∨ u.code = qOpPushMemLiteral ∨
    u.code = qOpPushMemToken ∨ u.code = qOpPushMemTokenOffset) (d s pc : Nat) :
    applyQuotientStackEffect u.code pc d s = .ok (d+1,max s (d+1)) := by
  rw [applyQuotientStackEffect]
  have he : (u.code == qOpPushConst || u.code == qOpPushMemLiteral ||
      u.code == qOpPushMemToken || u.code == qOpPushMemTokenOffset ||
      u.code == qOpPushMemU16 || u.code == qOpPushConstU8 || u.code == qOpLin7 ||
      u.code == qOpBilin7Row || u.code == qOpBilin7Pairwise || u.code == qOpModarith7) = true := by
    rcases h with h|h|h|h <;> simp only [h,beq_self_eq_true,Bool.or_true,Bool.true_or]
  rw [ite_eq_left he]
  dsimp only
  rw [ite_eq_right (by omega)]

theorem konst (h : n < model.numConsts) :
    Tick model (.lit n) d s (d+1) (max s (d+1)) := by
  refine ⟨fun _ ht => (by cases ht),push (.lit n) (.inl rfl) _ _,?_⟩
  intro pc
  simp only [reads,forEachM,checkQuotientOperand,checkQuotientConstSlot,
    ite_eq_right (not_le.mpr h),bind,Except.bind]

theorem load (h : Allowed model p) :
    Tick model (.load p) d s (d+1) (max s (d+1)) := by
  refine ⟨h.1,push _ ?_ _ _,h.2⟩
  cases p with
  | literal => exact .inr (.inl rfl)
  | token => exact .inr (.inr (.inl rfl))
  | tokenOffset => exact .inr (.inr (.inr rfl))

theorem neg : Tick model .neg (d+1) s (d+1) s :=
  ⟨fun _ h => (by cases h),fun _ => rfl,fun _ => rfl⟩

theorem add : Tick model .add (d+2) s (d+1) s :=
  ⟨fun _ h => (by cases h),fun _ => rfl,fun _ => rfl⟩

theorem mul : Tick model .mul (d+2) s (d+1) s :=
  ⟨fun _ h => (by cases h),fun _ => rfl,fun _ => rfl⟩

theorem main : Tick model .main 1 s 0 s :=
  ⟨fun _ h => (by cases h),fun _ => rfl,fun _ => rfl⟩

theorem selector (hk : k < model.numSelectorBuckets) (hn : n ≤ model.selectorMaxPower) :
    Tick model (.selector k n) 1 s 0 s := by
  refine ⟨fun _ ht => (by cases ht),fun _ => rfl,?_⟩
  intro pc
  simp only [reads,forEachM,checkQuotientOperand,
    ite_eq_right (not_le.mpr hk),ite_eq_right (not_lt.mpr hn),bind,Except.bind]

theorem perm : Tick model .permutation 0 s 0 s :=
  ⟨fun _ h => (by cases h),fun _ => rfl,fun _ => rfl⟩

theorem lookup : Tick model .lookup 0 s 0 s :=
  ⟨fun _ h => (by cases h),fun _ => rfl,fun _ => rfl⟩

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.push [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.konst [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.load [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.neg [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.add [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.mul [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.lookup [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

