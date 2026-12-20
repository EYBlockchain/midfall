import Midfall.Compiler.Coverage.Vm.Differences

/-! Dense execution indices and bounded selector targets eliminate both panic arms of the sparse fold planner. Its association-list storage can be read exactly even across nonconsecutive visits to a bucket. -/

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

def idx (i : QuotientIdentity) := i.meta_.globalIndex

def slot (i : QuotientIdentity) : Bucket :=
  match i.target with
  | .main => none
  | .selector c => some c

structure Dense (ids : List QuotientIdentity) (n : Nat) : Prop where
  range : ids.map idx = List.range ids.length
  valid : ∀ i ∈ ids, ∀ c, slot i = some c → c < n

def targets (ids : List QuotientIdentity) : List (Nat × QuotientTarget) :=
  ids.map (fun i => (idx i,i.target))

def positions (ids : List QuotientIdentity) (c : Nat) : List Nat :=
  ids.filterMap fun i =>
    match i.target with
    | .selector k => if k == c then some (idx i) else none
    | .main => none

def buckets (ids : List QuotientIdentity) (n : Nat) : List (List Nat) :=
  (List.range n).map (positions ids)

def table (ids : List QuotientIdentity) (n : Nat) : Pairs :=
  ((buckets ids n).map distances).flatten

def gap (ids : List QuotientIdentity) (n : Nat) (i : QuotientIdentity) : Option Nat :=
  match i.target with
  | .main => none
  | .selector _ => (table ids n).lookup (idx i)

variable {ids : List QuotientIdentity} {idn : QuotientIdentity} {c d i n k j : Nat}


theorem Dense.distinct (h : Dense ids n) : (ids.map idx).Nodup := by
  rw [h.range]
  exact List.nodup_range

theorem Dense.target (h : Dense ids n) (hi : idn ∈ ids) :
    (targets ids).lookup (idx idn) = some idn.target := by
  refine exact_key ?_ ?_
  · exact List.mem_map.mpr ⟨idn,hi,rfl⟩
  rw [targets,List.map_map]
  exact h.distinct

theorem at_cons (idn : QuotientIdentity) (ids : List QuotientIdentity) (c : Nat) :
    positions (idn :: ids) c =
      if slot idn = some c then idx idn :: positions ids c else positions ids c := by
  cases h : idn.target with
  | main => simp [positions,slot,h]
  | selector k => by_cases hk : k = c <;> simp [positions,slot,h,hk]

theorem subset (ids : List QuotientIdentity) (c : Nat) :
    List.Sublist (positions ids c) (ids.map idx) := by
  induction ids with
  | nil => exact .slnil
  | cons a ids ih =>
    rw [at_cons,List.map_cons]
    split
    · exact .cons_cons _ ih
    · exact .cons _ ih

theorem hits : i ∈ positions ids c ↔ ∃ a ∈ ids, slot a = some c ∧ idx a = i := by
  induction ids with
  | nil => simp [positions]
  | cons a ids ih =>
    rw [at_cons]
    by_cases h : slot a = some c
    · simp [h,ih,eq_comm]
    · simp [h,ih]

theorem Dense.positions_distinct (h : Dense ids n) (c : Nat) : (positions ids c).Nodup :=
  h.distinct.sublist (subset ids c)

theorem Dense.unique (h : Dense ids n) (hc : i ∈ positions ids c)
    (hk : i ∈ positions ids k) : c = k := by
  obtain ⟨a,ha,ht,he⟩ := hits.mp hc
  obtain ⟨b,hb,hu,hf⟩ := hits.mp hk
  cases List.inj_on_of_nodup_map h.distinct ha hb (he.trans hf.symm)
  exact Option.some.inj (ht.symm.trans hu)

theorem table_mem :
    (i,d) ∈ table ids n ↔ ∃ c < n, (i,d) ∈ distances (positions ids c) := by
  simp only [table,buckets,List.mem_flatten,List.mem_map,List.mem_range]
  constructor
  · rintro ⟨_,⟨_,⟨c,hc,rfl⟩,rfl⟩,hm⟩
    exact ⟨c,hc,hm⟩
  · rintro ⟨c,hc,hm⟩
    exact ⟨_,⟨_,⟨c,hc,rfl⟩,rfl⟩,hm⟩

theorem Dense.lookup (h : Dense ids n) (hc : c < n)
    (hm : (i,d) ∈ distances (positions ids c)) :
    (table ids n).lookup i = some d := by
  obtain ⟨d',he,hm'⟩ := lookup_key (table_mem.mpr ⟨c,hc,hm⟩)
  obtain ⟨c',_,hh⟩ := table_mem.mp hm'
  cases h.unique (member hm).1 (member hh).1
  have hn : ((distances (positions ids c)).map Prod.fst).Nodup := by
    rw [keys_eq]; exact h.positions_distinct c
  cases List.inj_on_of_nodup_map hn hm hh rfl
  exact he

theorem Dense.has_gap (h : Dense ids n) (hi : idn ∈ ids) (hs : slot idn = some c) :
    ∃ d, (table ids n).lookup (idx idn) = some d ∧ d ≤ idx idn := by
  obtain ⟨d,hm⟩ := present (hits.mpr ⟨_,hi,hs,rfl⟩)
  exact ⟨d,h.lookup (h.valid _ hi _ hs) hm,(member hm).2⟩

theorem Dense.gap_bound (h : Dense ids n) (hi : idn ∈ ids) :
    (gap ids n idn).getD 0 < ids.length := by
  have hb : idx idn < ids.length := by
    apply List.mem_range.mp
    rw [← h.range]
    exact List.mem_map.mpr ⟨_,hi,rfl⟩
  cases ht : idn.target with
  | main => exact (show (gap ids n idn).getD 0 ≤ idx idn by simp [gap,ht]).trans_lt hb
  | selector k =>
    obtain ⟨d,he,hd⟩ := h.has_gap hi (show slot idn = some k by simp [slot,ht])
    simpa [gap,ht,he] using hd.trans_lt hb

theorem Dense.gap_shape (h : Dense ids n) (hi : idn ∈ ids) :
    (gap ids n idn).isSome = (slot idn).isSome := by
  cases ht : idn.target with
  | main => simp [gap,slot,ht]
  | selector k =>
    obtain ⟨_,he,_⟩ := h.has_gap hi (show slot idn = some k by simp [slot,ht])
    simp [gap,slot,ht,he]

end Selector

end Qvm

#assert_axioms Qvm.Selector.Dense.distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.target [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.at_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.subset [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.hits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.positions_distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.unique [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.table_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.has_gap [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.gap_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.Dense.gap_shape [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

