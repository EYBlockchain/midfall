import Midfall.Compiler.QuotientFold

/-! Validate the actual sparse selector exponents. A selector is advanced
only by the gaps supplied by the plan, then by the single published tail.
Zero challenges, absent selectors and adjacent repeated hits are included. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Fold

open Midfall Midfall.Generator
local instance : NeZero qvmFrModulus := ⟨by decide⟩

def age (p : Pending) : Option Nat := p.map Prod.snd
def current (p : Pending) : Nat := (p.map Prod.fst).getD 0

def gapFor : Option Nat → Nat
  | none => 0
  | some k => k + 1

def validGaps (c tail : Nat) : List Bucket → List (Option Nat) → Option Nat → Bool
  | [], [], k => decide (k.getD 0 = tail)
  | b :: bs, g :: gs, k =>
    if b = some c then decide (g = some (gapFor k)) && validGaps c tail bs gs (some 0)
    else validGaps c tail bs gs (k.map (· + 1))
  | _, _, _ => false

def selector (c y tail : Nat) :
    List (Row Scalar) → List (Option Nat) → Nat → Scalar
  | [], [], a => (a : Scalar) * (y : Scalar)^tail
  | e :: es, g :: gs, a =>
    let next := if e.1 = some c then
      (evalQuotientStreamSelectorStep y 0 (fun _ => a) 0 (g.getD 0) e.2.val).2 0
      else a
    selector c y tail es gs next
  | _, _, _ => 0

private theorem step_match (c y : Nat) (e : Row Scalar) (p : Pending) (g : Option Nat)
    (ok : e.1 = some c → g = some (gapFor (age p))) :
    current (advance c y p e) =
      if e.1 = some c then
        (evalQuotientStreamSelectorStep y 0 (fun _ => current p) 0 (g.getD 0) e.2.val).2 0
      else current p := by
  by_cases h : e.1 = some c
  · rw [ok h]
    cases p with
    | none => simp [advance, age, current, gapFor, h]
    | some k => cases k; simp [advance, age, current, gapFor, h]
  · cases p <;> simp [advance, current, h]

theorem selector_from (c y tail : Nat) (xs : List (Row Scalar)) (gs : List (Option Nat))
    (p : Pending) (ok : validGaps c tail (xs.map Prod.fst) gs (age p) = true) :
    selector c y tail xs gs (current p) = flush y (xs.foldl (advance c y) p) := by
  induction xs generalizing gs p with
  | nil =>
    cases gs with
    | nil =>
      simp only [List.map_nil, validGaps, decide_eq_true_eq] at ok
      subst tail
      cases p <;> simp [current, age, selector, flush]
    | cons g gs => contradiction
  | cons x xs ih =>
    cases gs with
    | nil => contradiction
    | cons g gs =>
      rw [List.map_cons, validGaps] at ok
      rw [selector, List.foldl_cons]
      have pair : (x.1 = some c → g = some (gapFor (age p))) ∧
          validGaps c tail (xs.map Prod.fst) gs (age (advance c y p x)) = true := by
        split at ok
        · rename_i h
          obtain ⟨hg, hn⟩ := Bool.and_eq_true_iff.mp ok
          refine ⟨fun _ => of_decide_eq_true hg, ?_⟩
          simpa only [advance, h, ↓reduceIte, age, Option.map_some] using hn
        · rename_i h
          refine ⟨fun hx => False.elim (h hx), ?_⟩
          cases p <;> simpa [advance, h, age] using ok
      rw [← step_match c y x p g pair.1]
      exact ih gs _ pair.2

theorem selector_correct (c y tail : Nat) (xs : List (Row Scalar)) (gs : List (Option Nat))
    (ok : validGaps c tail (xs.map Prod.fst) gs none = true) :
    selector c y tail xs gs 0 = bucket (some c) (linearizationFold (y : Scalar) xs).1 := by
  rw [show selector c y tail xs gs 0 = _ from selector_from c y tail xs gs none ok,
    vm_selector, (reference _ _ _).1]

#assert_axioms selector_from [propext, Quot.sound] native []
#assert_axioms selector_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Fold
