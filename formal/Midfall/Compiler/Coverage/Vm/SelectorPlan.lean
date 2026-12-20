import Midfall.Compiler.Coverage.Vm.Positions

/-! Totality and width bounds for the original selector planner. This includes unused buckets, empty streams, selector tails, and computation of the maximum from actual nonnegative candidates. -/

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


open Midfall.Generator.QuotientBuilder (panicAt)
variable {ids : List QuotientIdentity} {idn : QuotientIdentity} {c d i n k j : Nat}


def get (ids : List QuotientIdentity) (n i : Nat) : Except QVMFault (Option Nat) :=
  match (targets ids).lookup i with
  | none => panicAt siteDenseIndices
  | some t =>
    match t with
    | .selector _ =>
      match (table ids n).lookup i with
      | none => panicAt siteGapPresent
      | some d => .ok (some d)
    | .main => .ok none

def trailing (length : Nat) (xs : List Nat) : Nat :=
  match xs.getLast? with
  | none => 0
  | some j => length - 1 - j

def tails (ids : List QuotientIdentity) (n : Nat) :=
  (buckets ids n).map (trailing ids.length)

def gaps (ids : List QuotientIdentity) (n : Nat) := ids.map (gap ids n)

def extent (xs : List Nat) : Nat :=
  match xs.maximum with
  | some x => x
  | none => 0

def plan (ids : List QuotientIdentity) (n : Nat) : SelectorFoldPlan :=
  ⟨gaps ids n,tails ids n,extent ((gaps ids n).filterMap id ++ tails ids n)⟩

theorem Dense.get_ok (h : Dense ids n) (hi : idn ∈ ids) :
    get ids n (idx idn) = .ok (gap ids n idn) := by
  rw [get,h.target hi,gap]
  cases ht : idn.target with
  | main => rfl
  | selector k =>
    obtain ⟨_,he,_⟩ := h.has_gap hi (show slot idn = some k by simp [slot,ht])
    rw [he]

theorem Dense.map_ok (h : Dense ids n) (xs : List QuotientIdentity) (hx : xs ⊆ ids) :
    (xs.map idx).mapM (get ids n) = .ok (xs.map (gap ids n)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.cons_subset] at hx
    rw [List.map_cons,List.mapM_cons,h.get_ok hx.1,ih hx.2]
    rfl

theorem Dense.planned (h : Dense ids n) :
    selectorFoldPlan ids n = .ok (plan ids n) := by
  have hg := h.map_ok ids (List.Subset.refl _)
  rw [h.range] at hg
  change ((List.range ids.length).mapM (get ids n) >>= fun gs =>
    Except.ok (SelectorFoldPlan.mk gs (tails ids n) (extent (gs.filterMap id ++ tails ids n)))) = _
  rw [hg]
  rfl

theorem tails_length (ids : List QuotientIdentity) (n : Nat) :
    (plan ids n).tailExponents.length = n := by
  simp [plan,tails,buckets]

theorem gaps_length (ids : List QuotientIdentity) (n : Nat) :
    (plan ids n).gapsByIdentity.length = ids.length := by
  simp [plan,gaps]

theorem Dense.shape (h : Dense ids n) :
    (plan ids n).gapsByIdentity.map Option.isSome = (ids.map slot).map Option.isSome := by
  simp only [plan,gaps,List.map_map]
  exact List.map_congr_left (fun i hi => h.gap_shape hi)

theorem bounded {xs : List Nat} (h : ∀ i ∈ xs, i ≤ n) : extent xs ≤ n := by
  cases hm : xs.maximum with
  | bot => rw [extent,hm]; exact Nat.zero_le _
  | coe i =>
    rw [extent,hm]
    exact h i (List.maximum_mem hm)

theorem candidate {xs : List Nat} (h : i ∈ xs) : i ≤ extent xs := by
  cases hm : xs.maximum with
  | bot =>
    have he : xs = [] := List.maximum_eq_bot.mp hm
    subst xs; contradiction
  | coe j =>
    rw [extent,hm]
    exact List.le_maximum_of_mem h hm

theorem Dense.upper (h : Dense ids n) : (plan ids n).maxPower ≤ ids.length := by
  apply bounded
  intro i hi
  rcases List.mem_append.mp hi with hg | ht
  · obtain ⟨g,hm,he⟩ := List.mem_filterMap.mp hg
    change g = some i at he
    subst g
    obtain ⟨a,ha,hh⟩ := List.mem_map.mp hm
    have hu := h.gap_bound ha
    rw [hh] at hu
    exact hu.le
  · obtain ⟨xs,_,rfl⟩ := List.mem_map.mp ht
    rw [trailing]; split <;> omega

theorem gap_le {g : Option Nat} (hg : g ∈ (plan ids n).gapsByIdentity) :
    g.getD 0 ≤ (plan ids n).maxPower := by
  cases g with
  | none => exact Nat.zero_le _
  | some j =>
    exact candidate (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,hg,rfl⟩))

theorem tail_le (ht : k ∈ (plan ids n).tailExponents) :
    k ≤ (plan ids n).maxPower :=
  candidate (List.mem_append_right _ ht)

theorem Dense.gap_for (h : Dense ids n) (hi : idn ∈ ids) :
    (plan ids n).gapFor idn = gap ids n idn := by
  obtain ⟨i,hx⟩ := List.mem_iff_getElem?.mp hi
  have hk := congrArg (fun xs : List Nat => xs[i]?) h.range
  obtain ⟨hb,hx'⟩ := List.getElem?_eq_some_iff.mp hx
  simp [hb,hx'] at hk
  rw [SelectorFoldPlan.gapFor,plan,gaps,List.getD_eq_getElem?_getD]
  change (List.map _ ids)[idx idn]?.getD none = _
  rw [hk,List.getElem?_map,hx]
  rfl

end Selector

end Qvm

#assert_axioms Qvm.Selector.Dense.get_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.map_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.planned [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.tails_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.gaps_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.bounded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.candidate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.upper [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.gap_le [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.tail_le [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.gap_for [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

