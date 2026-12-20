import Midfall.Compiler.Symbol

/-!
Reflection for gate arithmetic over the scalar field. Expanding produces a
list of products. The checker folds together equal monomials up to permutation
and requires every residual coefficient to vanish. Its soundness holds for
every memory, independently of any finite set of sample evaluations.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Vm

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Direct

namespace Poly

abbrev Factors := List (Nat × Nat)
abbrev SumOfProducts := List (Factors × FrR)

def product (m : Memory) (ks : Factors) : FrR :=
  (ks.map fun k => m k.1 k.2).prod

def value (m : Memory) : SumOfProducts → FrR
  | [] => 0
  | (ks, a) :: ps => a * product m ks + value m ps

def insert (ks : Factors) (a : FrR) : SumOfProducts → SumOfProducts
  | [] => [(ks, a)]
  | (ls, b) :: ps =>
    if ks.Perm ls then (ls, a + b) :: ps
    else (ls, b) :: insert ks a ps

def collect : SumOfProducts → SumOfProducts
  | [] => []
  | (ks, a) :: ps => insert ks a (collect ps)

def scale (ks : Factors) (a : FrR) (ps : SumOfProducts) : SumOfProducts :=
  ps.map fun (ls, b) => (ks ++ ls, a * b)

def multiply (ps qs : SumOfProducts) : SumOfProducts :=
  ps.flatMap fun (ks, a) => scale ks a qs

def expand : Term → SumOfProducts
  | .lit x => [([], x)]
  | .load k => [([k], 1)]
  | .add x y => expand x ++ expand y
  | .mul x y => multiply (expand x) (expand y)
  | .neg x => scale [] (-1) (expand x)

variable (m : Memory)

theorem product_perm {ks ls : Factors} (h : ks.Perm ls) :
    product m ks = product m ls :=
  (h.map fun k : Nat × Nat => m k.1 k.2).prod_eq

theorem value_insert (ks : Factors) (a : FrR) (ps : SumOfProducts) :
    value m (insert ks a ps) = a * product m ks + value m ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨ls, b⟩ := p
    rw [insert]
    split
    · rename_i h
      rw [value, value, product_perm m h, add_mul, add_assoc]
    · rw [value, value, ih, add_left_comm]

theorem value_collect (ps : SumOfProducts) : value m (collect ps) = value m ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases p
    rw [collect, value_insert, ih, value]

theorem value_append (ps qs : SumOfProducts) :
    value m (ps ++ qs) = value m ps + value m qs := by
  induction ps with
  | nil => simp [value]
  | cons p ps ih =>
    cases p
    rw [List.cons_append, value, value, ih, add_assoc]

theorem value_scale (ks : Factors) (a : FrR) (ps : SumOfProducts) :
    value m (scale ks a ps) = a * product m ks * value m ps := by
  induction ps with
  | nil => simp [value, scale]
  | cons p ps ih =>
    obtain ⟨ls, b⟩ := p
    rw [show scale ks a ((ls, b) :: ps) = (ks ++ ls, a * b) :: scale ks a ps from rfl,
      value, value, ih, show product m (ks ++ ls) = product m ks * product m ls by
        simp [product]]
    ring

theorem value_multiply (ps qs : SumOfProducts) :
    value m (multiply ps qs) = value m ps * value m qs := by
  induction ps with
  | nil => simp [value, multiply]
  | cons p ps ih =>
    obtain ⟨ks, a⟩ := p
    rw [show multiply ((ks, a) :: ps) qs = scale ks a qs ++ multiply ps qs from rfl,
      value_append, value_scale, ih, value, add_mul]

theorem value_expand (x : Term) : value m (expand x) = x.eval m := by
  induction x with
  | lit a => simp [expand, value, Term.eval, product]
  | load k => cases k; simp [expand, value, Term.eval, product]
  | add a b ha hb => rw [expand, value_append, ha, hb, Term.eval]
  | mul a b ha hb => rw [expand, value_multiply, ha, hb, Term.eval]
  | neg a ha => rw [expand, value_scale, ha, Term.eval]; simp [product]

theorem vanishes (ps : SumOfProducts) (h : ∀ p ∈ ps, p.2 = 0) : value m ps = 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨ks, a⟩ := p
    simp only [List.forall_mem_cons] at h
    simp [value, h.1, ih h.2]

end Poly

def equivalent (x y : Term) : Bool :=
  (Poly.collect (Poly.expand (.add x (.neg y)))).all (fun p => decide (p.2 = 0))

theorem equivalent_sound {x y : Term} (ok : equivalent x y = true) (m : Memory) :
    x.eval m = y.eval m := by
  simp only [equivalent, List.all_eq_true, decide_eq_true_eq] at ok
  have h := Poly.vanishes m _ ok
  rw [Poly.value_collect, Poly.value_expand, Term.eval, Term.eval, ← sub_eq_add_neg] at h
  exact sub_eq_zero.mp h

#assert_axioms equivalent_sound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Vm
