import Midfall.Compiler.Symbol
import Midfall.Compiler.Writes

/-!
A small symbolic domain for execution of a closed quotient numerator.
Control words and addresses are ordinary EVM words. Arithmetic expressions
range over an arbitrary `Vm.Memory`. The raw result of `sub(r, x)` is kept
distinct from a field value, since EVM SUB returns `r` when `x = 0`.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm.Execution

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open YulSemantics (Step EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM
open Midfall.Yul.Bridge (Dialect dialect_deterministic)

open Midfall.LoweringV3.LagrangeRows Midfall.LoweringV3.QuotientRows

abbrev Cells := List (Nat × Term)
abbrev Constants := List (Nat × U256)
abbrev Expr := YulSemantics.Expr YulSemantics.EVM.Op
abbrev Stmt := YulSemantics.Stmt YulSemantics.EVM.Op
abbrev Block := YulSemantics.Block YulSemantics.EVM.Op

def modulus : U256 := BitVec.ofNat 256 r

theorem r_bound : r < 2^256 := by decide

@[simp] theorem modulus_toNat : modulus.toNat = r := by
  rw [modulus, BitVec.toNat_ofNat, Nat.mod_eq_of_lt r_bound]

inductive Value where
  | lit (w : U256)
  | field (t : Term)
  | minus (t : Term)

def Value.eval (m : Memory) : Value → U256
  | .lit w => w
  | .field t => frWord (t.eval m)
  | .minus t => modulus - frWord (t.eval m)

def Value.reduce : Value → Term
  | .lit w => .lit w.toNat
  | .field t => t
  | .minus t => .neg t

def Value.canonical : Value → Option Term
  | .lit w => if w.toNat < r then some (.lit w.toNat) else none
  | .field t => some t
  | .minus _ => none

def Value.concrete : Value → Option U256
  | .lit w => some w
  | _ => none

theorem Value.concrete_eval {v : Value} {w : U256} (h : v.concrete = some w) (m : Memory) :
    v.eval m = w := by
  cases v <;> simp_all [concrete, eval]

theorem Value.canonical_eval {v : Value} {t : Term} (h : v.canonical = some t) (m : Memory) :
    frWord (t.eval m) = v.eval m := by
  cases v with
  | lit w =>
    simp only [canonical] at h
    split at h
    · rename_i hw
      cases h
      apply BitVec.eq_of_toNat_eq
      rw [frWord_toNat r_bound, Term.eval, ZMod.val_natCast, Nat.mod_eq_of_lt hw]
      rfl
    · contradiction
  | field t =>
    cases h
    rfl
  | minus t => contradiction

@[simp] theorem Value.reduce_eval (v : Value) (m : Memory) :
    v.reduce.eval m = ((v.eval m).toNat : FrR) := by
  cases v with
  | lit w => rfl
  | field t =>
    simp [reduce, eval, frWord_toNat r_bound]
  | minus t =>
    have le : (frWord (t.eval m)).toNat ≤ modulus.toNat := by
      rw [modulus_toNat]
      exact Nat.le_of_lt (frWord_toNat_lt r_bound _)
    rw [reduce, Term.eval, eval, BitVec.toNat_sub_of_le le, Nat.cast_sub le,
      frWord_toNat r_bound, modulus_toNat, ZMod.natCast_zmod_val, ZMod.natCast_self, zero_sub]

/-- Fold neutral elements before constructing a large Horner accumulator. -/
def plus (a b : Term) : Term :=
  match a, b with
  | .lit x, .lit y => .lit (x+y)
  | .lit x, _ => if x = 0 then b else .add a b
  | _, .lit y => if y = 0 then a else .add a b
  | _, _ => .add a b

def times (a b : Term) : Term :=
  match a, b with
  | .lit x, .lit y => .lit (x*y)
  | .lit x, _ => if x = 0 then .lit 0 else if x = 1 then b else .mul a b
  | _, .lit y => if y = 0 then .lit 0 else if y = 1 then a else .mul a b
  | _, _ => .mul a b

@[simp] theorem plus_eval (a b : Term) (m : Memory) :
    (plus a b).eval m = a.eval m + b.eval m := by
  unfold plus
  split <;> (try split_ifs) <;> simp_all [Term.eval]

@[simp] theorem times_eval (a b : Term) (m : Memory) :
    (times a b).eval m = a.eval m * b.eval m := by
  unfold times
  split <;> (try split_ifs) <;> simp_all [Term.eval]

theorem plus_word (v w : Value) (m : Memory) :
    frWord ((plus v.reduce w.reduce).eval m) = wAddmodAt (v.eval m) (w.eval m) modulus := by
  apply BitVec.eq_of_toNat_eq
  rw [frWord_toNat r_bound, modulus, wAddmodAt_toNat r_bound, plus_eval, Value.reduce_eval,
    Value.reduce_eval, ← Nat.cast_add, ZMod.val_natCast]

theorem times_word (v w : Value) (m : Memory) :
    frWord ((times v.reduce w.reduce).eval m) = wMulmodAt (v.eval m) (w.eval m) modulus := by
  apply BitVec.eq_of_toNat_eq
  rw [frWord_toNat r_bound, modulus, wMulmodAt_toNat r_bound, times_eval, Value.reduce_eval,
    Value.reduce_eval, ← Nat.cast_mul, ZMod.val_natCast]

#assert_axioms Value.reduce_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Value.canonical_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms plus_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms times_word [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm.Execution
