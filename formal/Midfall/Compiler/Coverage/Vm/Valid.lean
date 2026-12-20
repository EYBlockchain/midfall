import Midfall.Compiler.Coverage.Vm.SelectorPlan

/-! Validate every sparse selector exponent against the independent fold semantics. The cursor counts all intervening identities, including main rows and other selectors. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Selector

open Midfall.CheckedGenerator.Vm.Execution (lookup_mem)
open Midfall.CheckedGenerator.Fold (Bucket validGaps gapFor)

variable {ids : List QuotientIdentity} {idn : QuotientIdentity} {c d i n k j : Nat}


private def age (k : Nat) (prev : Option Nat) := prev.map (k - 1 - ·)

private theorem miss {prev : Option Nat} (h : ∀ i, prev = some i → i < k) :
    (age k prev).map (· + 1) = age (k+1) prev := by
  cases prev with
  | none => rfl
  | some j =>
    have := h _ rfl
    simp [age]; omega

private theorem hit {prev : Option Nat} (h : ∀ i, prev = some i → i < k) :
    gapFor (age k prev) = distance prev k := by
  cases prev with
  | none => simp [gapFor,age,distance]
  | some j =>
    have := h _ rfl
    simp [gapFor,age,distance]; omega

private def tail (c k : Nat) (xs : List QuotientIdentity) (prev : Option Nat) :=
  (age (k + xs.length) ((positions xs c).getLast?.or prev)).getD 0

private theorem cons_hit {xs : List QuotientIdentity} (prev : Option Nat)
    (he : idx idn = k) (hh : slot idn = some c) :
    tail c k (idn :: xs) prev = tail c (k+1) xs (some k) := by
  simp only [tail,at_cons,hh,ite_true,he,List.length_cons,List.getLast?_cons,
    show k + (xs.length+1) = k+1+xs.length by omega]
  cases (positions xs c).getLast? <;> rfl

private theorem cons_miss {xs : List QuotientIdentity} (prev : Option Nat)
    (k : Nat) (hh : slot idn ≠ some c) :
    tail c k (idn :: xs) prev = tail c (k+1) xs prev := by
  simp only [tail,at_cons,hh,ite_false,List.length_cons,
    show k + (xs.length+1) = k+1+xs.length by omega]

private theorem valid_suffix (xs : List QuotientIdentity) (prev : Option Nat)
    (hp : ∀ i, prev = some i → i < k)
    (hd : xs.map idx = List.range' k xs.length)
    (hl : ∀ i d, (i,d) ∈ successive prev (positions xs c) →
      (table ids n).lookup i = some d) :
    validGaps c (tail c k xs prev) (xs.map slot) (xs.map (gap ids n)) (age k prev) = true := by
  induction xs generalizing k prev with
  | nil => simp [tail,positions,validGaps]
  | cons a xs ih =>
    rw [List.map_cons,List.length_cons,List.range'_succ,List.cons.injEq] at hd
    rw [List.map_cons,List.map_cons,validGaps]
    rw [at_cons] at hl
    by_cases ha : slot a = some c
    · rw [ite_eq_left ha,hd.1,successive] at hl
      have hv := ih (some k) (k := k+1) (by intros; simp_all only [Option.some.injEq]; omega)
        hd.2 (fun i d h => hl i d (List.mem_cons_of_mem _ h))
      have hg : gap ids n a = some (gapFor (age k prev)) := by
        rw [gap,hit hp]
        cases h : a.target with
        | main => simp [slot,h] at ha
        | selector j =>
          rw [hd.1]
          exact hl _ _ List.mem_cons_self
      rw [ite_eq_left ha,hg,cons_hit prev hd.1 ha]
      have hr : age (k+1) (some k) = some 0 := by simp [age]
      rw [hr] at hv
      simp [hv]
    · rw [ite_eq_right ha] at hl
      rw [ite_eq_right ha,miss hp,cons_miss prev k ha]
      apply ih prev _ hd.2 hl
      intro i hi; exact (hp i hi).trans (Nat.lt_succ_self _)

theorem Dense.valid_gaps (h : Dense ids n) (hc : c < n) :
    validGaps c (trailing ids.length (positions ids c)) (ids.map slot)
      (plan ids n).gapsByIdentity none = true := by
  have hd := h.range
  rw [List.range_eq_range'] at hd
  have hv := valid_suffix ids none (c := c) (n := n) (ids := ids)
    (by intros; contradiction) hd (fun _ _ hx =>
      h.lookup hc (by rw [distances_eq]; exact hx))
  have ht : tail c 0 ids none = trailing ids.length (positions ids c) := by
    rw [tail,trailing,Nat.zero_add]
    cases (positions ids c).getLast? <;> rfl
  rw [ht] at hv
  exact hv

theorem tail_at (ids : List QuotientIdentity) (n c : Nat) (hc : c < n) :
    (plan ids n).tailExponents[c]? = some (trailing ids.length (positions ids c)) := by
  simp [plan,tails,buckets,hc]

end Selector

end Qvm

#assert_axioms Qvm.Selector.Dense.valid_gaps [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.tail_at [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

