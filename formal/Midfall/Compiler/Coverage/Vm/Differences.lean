import Midfall.Compiler.Coverage.Vm.Rows

/-! The selector gap table computes successive distances, including a zero first hit. This proof follows the generator's indexed list arithmetic and discharges its fallback index. -/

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


abbrev Pairs := List (Nat × Nat)

def row (all : List Nat) (v : Nat × Nat) : Nat × Nat :=
  (v.1,match natSubOpt v.2 1 with
    | none => 0
    | some prev => v.1 - all.getD prev v.1)

def distances (xs : List Nat) : Pairs := xs.zipIdx.map (row xs)

def distance (p : Option Nat) (i : Nat) : Nat := i - p.getD i

def successive : Option Nat → List Nat → Pairs
  | _, [] => []
  | p, i :: is => (i,distance p i) :: successive (some i) is

theorem prior (i : Nat) (pre xs : List Nat) :
    row (pre ++ xs) (i,pre.length) = (i,distance pre.getLast? i) := by
  cases pre with
  | nil => simp [row,natSubOpt,distance]
  | cons a as =>
    have hl : 1 ≤ (a :: as).length := Nat.succ_pos _
    simp only [row,natSubOpt,ge_iff_le,hl,ite_true,distance,List.getD_eq_getElem?_getD,
      List.getLast?_eq_getElem?,List.getElem?_append_left (show (a :: as).length - 1 <
        (a :: as).length by omega)]

theorem successive_eq (xs pre : List Nat) :
    (xs.zipIdx pre.length).map (row (pre ++ xs)) = successive pre.getLast? xs := by
  induction xs generalizing pre with
  | nil => rfl
  | cons a xs ih =>
    have h := ih (pre ++ [a])
    rw [List.getLast?_concat,List.length_append,List.append_assoc] at h
    rw [List.zipIdx_cons,List.map_cons,prior,successive]
    exact congrArg (List.cons _) h

theorem distances_eq (xs : List Nat) : distances xs = successive none xs :=
  successive_eq xs []

theorem keys (p : Option Nat) (xs : List Nat) :
    (successive p xs).map Prod.fst = xs := by
  induction xs generalizing p with
  | nil => rfl
  | cons a xs ih => rw [successive,List.map_cons,ih]

theorem keys_eq (xs : List Nat) : (distances xs).map Prod.fst = xs := by
  rw [distances_eq,keys]

theorem bound {p : Option Nat} {xs : List Nat} {i d : Nat}
    (h : (i,d) ∈ successive p xs) : d ≤ i := by
  induction xs generalizing p with
  | nil => contradiction
  | cons a xs ih =>
    rw [successive] at h
    rcases List.mem_cons.mp h with he | hm
    · cases he; exact Nat.sub_le .. 
    · exact ih hm

theorem member {xs : List Nat} {i d : Nat}
    (h : (i,d) ∈ distances xs) : i ∈ xs ∧ d ≤ i := by
  constructor
  · rw [← keys_eq xs]
    exact List.mem_map.mpr ⟨_,h,rfl⟩
  · rw [distances_eq] at h
    exact bound h

theorem present {xs : List Nat} {i : Nat}
    (h : i ∈ xs) : ∃ d, (i,d) ∈ distances xs := by
  have hm := h
  rw [← keys_eq xs] at hm
  obtain ⟨⟨a,b⟩,hx,he⟩ := List.mem_map.mp hm
  cases he
  exact ⟨b,hx⟩

theorem lookup_key {A : Type} {xs : List (Nat × A)} {i : Nat} {a : A}
    (h : (i,a) ∈ xs) : ∃ d, xs.lookup i = some d ∧ (i,d) ∈ xs := by
  cases hx : xs.lookup i with
  | some b => exact ⟨b,rfl,lookup_mem hx⟩
  | none =>
    have hf := List.lookup_eq_none_iff.mp hx _ h
    simp at hf

theorem exact_key {A : Type} {xs : List (Nat × A)} {i : Nat} {a : A}
    (h : (i,a) ∈ xs) (hn : (xs.map Prod.fst).Nodup) :
    xs.lookup i = some a := by
  obtain ⟨b,hb,hm⟩ := lookup_key h
  cases List.inj_on_of_nodup_map hn h hm rfl
  exact hb

end Selector

end Qvm

#assert_axioms Qvm.Selector.prior [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.successive_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.distances_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.keys [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.keys_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.member [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.present [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.lookup_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Selector.exact_key [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

