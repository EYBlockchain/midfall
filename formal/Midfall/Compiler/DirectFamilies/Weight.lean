import Midfall.Compiler.DirectFamilies.Guard

/-! Connect the weighted symbolic accumulator with the exact reverse
grouped fold in the Lean verifier. Domain zero retains the original
memory. Domain one supplies the partial accumulator and domain two
supplies each power of the folding challenge. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.CheckedGenerator.Fold

def extend (m : Memory) (acc y : FrR) : Memory
  | 0, p => m 0 p
  | 1, _ => acc
  | _, k => y ^ k

def start : Term := .load (1, 0)
def power (k : Nat) : Term := .load (2, k)

def sumTerms : List Term → Term
  | [] => .lit 0
  | x :: xs => .add (.mul (power xs.length) x) (sumTerms xs)

def expected (O : Output) : Term := .add start (sumTerms O.terms.toList)

def rows (gs : Gates) (B : Bindings) (O : Output) (m : Memory) : Terms r :=
  (evalRows (B.input.readAt m) gs).toArray ++ O.extra m

def totals (gs : Gates) (B : Bindings) (O : Output) (m : Memory) (y : FrR) : Acc :=
  fun b => bucket b (linearizationFold y (rows gs B O m).toList).1

theorem extend_eval {B : Bindings} (m : Memory) (acc y : FrR) (x : Term)
    (ok : covered B x = true) : x.eval (extend m acc y) = x.eval m := by
  induction x with
  | lit => rfl
  | load k =>
    obtain ⟨d, p⟩ := k
    obtain ⟨rfl, _, _⟩ := of_decide_eq_true (show decide (d = 0 ∧ p < 2^256 ∧ p ∈ B.addresses) = _ from ok)
    rfl
  | add a b ha hb =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp ok
    rw [Term.eval, Term.eval, ha h₁, hb h₂]
  | mul a b ha hb =>
    obtain ⟨h₁, h₂⟩ := Bool.and_eq_true_iff.mp ok
    rw [Term.eval, Term.eval, ha h₁, hb h₂]
  | neg x ih => rw [Term.eval, Term.eval, ih ok]

theorem sumTerms_eval {B : Bindings} (m : Memory) (acc y : FrR) (xs : List Term)
    (ok : xs.all (covered B) = true) :
    (sumTerms xs).eval (extend m acc y) =
      weighted none y (xs.map fun x => (none, x.eval m)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := Bool.and_eq_true_iff.mp ok
    simp only [sumTerms, Term.eval, power, extend, extend_eval m acc y x hx, ih ht,
      List.map_cons, weighted, List.length_map, term, ite_true]

theorem weighted_append (b : Bucket) (y : FrR) (xs ys : List (Row FrR)) :
    weighted b y (xs ++ ys) = y ^ ys.length * weighted b y xs + weighted b y ys := by
  induction xs with
  | nil => simp [weighted]
  | cons x xs ih =>
    simp only [List.cons_append, weighted, ih, List.length_append, pow_add]
    ring

theorem extra_ignored (c : Nat) (y : FrR) (m : Memory) (O : Output) :
    weighted (some c) y (O.extra m).toList = 0 := by
  simp only [Output.extra, toRows, Array.toList_map]
  induction O.terms.toList <;> simp [weighted, term, *]

variable {l : Layout} {gs : Gates} {B : Bindings} {O : Output}

theorem totals_eq (m : Memory) (y : FrR)
    (count : l.count = gs.length + O.terms.size) (b : Bucket) :
    totals gs B O m y b =
      contribution l gs (B.input.readAt m) y b + weighted b y (O.extra m).toList := by
  simp only [totals, rows, Array.toList_append, contribution,
    (reference b y _).1, weighted_append, count, Nat.add_sub_cancel_left]
  simp [Output.extra, toRows]

theorem expected_eval (m : Memory) (y : FrR)
    (count : l.count = gs.length + O.terms.size)
    (ok : O.terms.toList.all (covered B) = true) :
    (expected O).eval (extend m (contribution l gs (B.input.readAt m) y none) y) =
      totals gs B O m y none := by
  rw [totals_eq m y count, expected, Term.eval, sumTerms_eval _ _ _ _ ok]
  simp only [Output.extra, toRows, Array.toList_map]
  rfl

theorem selector_total (m : Memory) (y : FrR)
    (count : l.count = gs.length + O.terms.size) (c : Nat) :
    totals gs B O m y (some c) = contribution l gs (B.input.readAt m) y (some c) := by
  rw [totals_eq m y count, extra_ignored, add_zero]

#assert_axioms sumTerms_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms totals_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms expected_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms selector_total [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

