import Midfall.Compiler.VmExpr

/-! Symbolic QVM stack values, indexed by the actual operand memory key. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

inductive Term where
  | lit (x : FrR)
  | load (key : Nat × Nat)
  | add (a b : Term)
  | mul (a b : Term)
  | neg (a : Term)
  deriving DecidableEq

def Term.eval (m : Memory) : Term → FrR
  | .lit x => x
  | .load (d, a) => m d a
  | .add a b => a.eval m + b.eval m
  | .mul a b => a.eval m * b.eval m
  | .neg a => -a.eval m

def Term.word (m : Memory) (t : Term) := (t.eval m).val

def stackWords (m : Memory) (s : List Term) := s.map (Term.word m)

def symbolic (alloc : Slots) : Expr FrR → Term
  | .constant x => .lit x
  | .simpleSelector _ => .lit 1
  | .slot s => .load (memKey (alloc s))
  | .negated e => .neg (symbolic alloc e)
  | .sum x y => .add (symbolic alloc x) (symbolic alloc y)
  | .product x y => .mul (symbolic alloc x) (symbolic alloc y)

@[simp] theorem symbolic_correct (alloc : Slots) (m : Memory) (e : Expr FrR) :
    (symbolic alloc e).eval m = e.eval (readSlot alloc m) := by
  induction e <;> simp [symbolic, Term.eval, Expr.eval, readSlot, *]

theorem literal_read (m : Memory) (keys : List (Nat × Nat)) (p : Nat)
    (h : memKey (.literal p) ∈ keys) :
    (memOfρ (raw m) keys).literal p =
      ((Term.load (memKey (.literal p))).word m, memOfρ (raw m) keys) := by
  rw [literal_memOfρ]
  · rfl
  · exact List.mem_map.mpr ⟨_, h, by simp [memKey]⟩

theorem token_read (m : Memory) (keys : List (Nat × Nat)) (t p : Nat)
    (h : memKey (.tokenOffset t p) ∈ keys) :
    (memOfρ (raw m) keys).token t p =
      ((Term.load (memKey (.tokenOffset t p))).word m, memOfρ (raw m) keys) := by
  rw [token_memOfρ]
  · rfl
  · exact List.mem_map.mpr ⟨_, h, by simp [memKey]⟩

@[simp] theorem stack_cons (x : Term) (xs : List Term) (m : Memory) :
    stackWords m (x :: xs) = x.word m :: stackWords m xs := rfl

@[simp] theorem word_add (x y : Term) (m : Memory) :
    (Term.add x y).word m = qvmFrAdd (x.word m) (y.word m) := (add_val _ _).symm

@[simp] theorem word_mul (x y : Term) (m : Memory) :
    (Term.mul x y).word m = qvmFrMul (x.word m) (y.word m) := (mul_val _ _).symm

@[simp] theorem word_neg (x : Term) (m : Memory) :
    (Term.neg x).word m = qvmFrNeg (x.word m) := (neg_val _).symm

@[simp] theorem word_lit (x : FrR) (m : Memory) :
    (Term.lit x).word m = x.val := rfl

#assert_axioms symbolic_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
