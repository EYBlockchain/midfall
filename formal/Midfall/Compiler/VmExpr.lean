import Midfall.Compiler.NativeGates
import Midfall.Lowering.Qvm
import Midfall.Halo2.Exec.Accumulator

/-! Tie the Direct gate tree to the existing QVM expression language and
its actual reference interpreter over *arbitrary* Fr-valued memories.
The memory model includes the QVM token and offset widths. A later
layout checker has to prove real word addresses implement those keys. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

abbrev Slots := Slot → QuotientMem
abbrev Memory := Nat → Nat → FrR

def raw (m : Memory) : Valuation := fun d a => (m d a).val

def readSlot (alloc : Slots) (m : Memory) (s : Slot) : FrR :=
  m (memKey (alloc s)).1 (memKey (alloc s)).2

def toExpr (alloc : Slots) : Expr FrR → QuotientExpr
  | .constant x => .const (frWord x)
  | .simpleSelector _ => .const (frWord (p := r) 1)
  | .slot s => .mem (alloc s)
  | .negated e => .neg (toExpr alloc e)
  | .sum x y => .add (toExpr alloc x) (toExpr alloc y)
  | .product x y => .mul (toExpr alloc x) (toExpr alloc y)

theorem constant_read (x : FrR) : fqFromU256 (frWord x) = .ok x.val := by
  have h := frWord_toNat (p := r) (by decide) x
  simp only [fqFromU256, h, qvmFrModulus_eq_r, x.val_lt, ite_true]

theorem add_val (x y : FrR) : qvmFrAdd x.val y.val = (x + y).val := by
  rw [qvmFrAdd, qvmFrModulus_eq_r, ZMod.val_add]

theorem mul_val (x y : FrR) : qvmFrMul x.val y.val = (x * y).val := by
  rw [qvmFrMul, qvmFrModulus_eq_r, ZMod.val_mul]

theorem neg_val (x : FrR) : qvmFrNeg x.val = (-x).val := by
  apply qvmToFr_injOn
  · exact Nat.mod_lt _ (by decide : 0 < qvmFrModulus)
  · rw [qvmFrModulus_eq_r]
    exact ZMod.val_lt _
  · rw [qvmToFr_neg _ (by rw [qvmFrModulus_eq_r]; exact x.val_lt)]
    simp only [qvmToFr, ZMod.natCast_zmod_val]

theorem toExpr_correct (alloc : Slots) (m : Memory) (e : Expr FrR) :
    evalExprρ (raw m) (toExpr alloc e) = .ok (e.eval (readSlot alloc m)).val := by
  induction e with
  | constant x => exact constant_read x
  | simpleSelector c => exact constant_read (1 : FrR)
  | slot s => rfl
  | negated e ih =>
    rw [toExpr, evalExprρ, ih, Expr.eval, ← neg_val]
    rfl
  | sum x y ihx ihy =>
    rw [toExpr, evalExprρ, ihx, ihy, Expr.eval, ← add_val]
    rfl
  | product x y ihx ihy =>
    rw [toExpr, evalExprρ, ihx, ihy, Expr.eval, ← mul_val]
    rfl

theorem reference_correct (alloc : Slots) (m : Memory) (e : Expr FrR)
    (keys : List (Nat × Nat)) (hk : ∀ k ∈ leafKeys (toExpr alloc e), k ∈ keys) :
    evalQuotientExpr (toExpr alloc e) (memOfρ (raw m) keys) =
      .ok ((e.eval (readSlot alloc m)).val, memOfρ (raw m) keys) := by
  rw [evalQuotientExpr_memOfρ _ _ _ hk, toExpr_correct]
  rfl

/-- Same source polynomial, real verifier callback and QVM AST evaluator.
    No premise about the result of either evaluation. -/
theorem three_way (cs : ConstraintSystem FrR) (alloc : Slots) (m : Memory)
    {src : Expression FrR} {code : Expr FrR} (ok : lower cs src = some code) :
    let t := toExpr alloc code
    let mem := memOfρ (raw m) (leafKeys t)
    let v := code.eval (readSlot alloc m)
    Expression.evaluate (callbacks cs (readSlot alloc m)) src = .ok v ∧
    evalQuotientExpr t mem = .ok (v.val, mem) :=
  ⟨lower_correct cs _ ok, reference_correct alloc m code _ fun _ h => h⟩

#assert_axioms toExpr_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms reference_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms three_way [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
