import Midfall.Compiler.Coverage.Flow.PcsSigned

/-! Closed bounds and traversal order for the emitted positive and negative rotation walks. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

namespace PcsProof

open PlanNew (pn)
open Vm.Execution (selectorSlot resultSlot)
open Direct.Structured (Bindings load)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {δ : Fr r} {o : CertOut}
  {z : Site} {e : Weights.Openings (Fr r)} {i p : Nat}


attribute [local instance] Pcs.ecTest Pcs.ecLaw Allocation.columns_lawful
open Pcs (ref go consume)
open Midfall.LoweringV3 (adviceQueryFn fixedQueryFn instanceQueryFn)
variable {src : PcsQuerySource} {d : Data} {q : Column × Rotation} {j : Nat}


open Pcs (firsts pos keys rows row rot onKey)
open Midfall.LoweringV3 (findIdx?_congr listAt_eq_getElem listReplaceAt_eq_take_append_drop)
open constructIntermediateSets (pass1 pass2 pass3)
open Opening (slotEq)
variable {qs pre : List Generator.Query} {u : Generator.Query} {c c' : EcPoint}
    {rs : List Pcs.Row} {b : Pcs.Row}
noncomputable section


open Opening (Bucket Buckets)
variable {bs bs' : List (List CommitmentEntry)} {es : List CommitmentEntry} {e₀ : CommitmentEntry}
    {init : List (List CommitmentEntry)} {srcSets out : Generator.IntermediateSets}
    {ps : List (List Int)} {ord m : List Nat}

open Vm.Execution (plus times)
open Opening (Point)
variable {lin : Point} {weights : List Vm.Term} {cols : List ColumnData}

variable {x : Int} {xs : List Int}

theorem max_some (xs : List Int) (z : Int) :
    let answer := (xs.foldl (fun acc x => match acc with
      | none => x | some m => max m x) (some z : Option Int)).getD 0
    answer ∈ z::xs ∧ ∀ x ∈ z::xs, x ≤ answer := by
  induction xs generalizing z with
  | nil => simp
  | cons b bs ih =>
    have h := ih (max z b)
    simp only [List.foldl_cons,show max (some z) (some b) = some (max z b) by rfl]
    obtain ⟨hd,ha⟩ := h
    constructor
    · rcases List.mem_cons.mp hd with he|hm
      · rw [he]
        by_cases hz : z ≤ b
        · rw [max_eq_right hz];simp
        · rw [max_eq_left (le_of_not_ge hz)];simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · intro x hx
      have hb := ha _ List.mem_cons_self
      rcases List.mem_cons.mp hx with rfl|hx
      · exact (le_max_left _ _).trans hb
      rcases List.mem_cons.mp hx with rfl|hx
      · exact (le_max_right _ _).trans hb
      · exact ha _ (List.mem_cons_of_mem _ hx)

theorem max_rotation (hx : x ∈ xs) : x ≤ intMaxOr 0 xs := by
  cases xs with
  | nil => contradiction
  | cons y ys => exact (max_some ys y).2 x hx

theorem max_small (h : ∀ x ∈ xs, Small x) : Small (intMaxOr 0 xs) := by
  cases xs with
  | nil => exact show Small 0 by decide
  | cons y ys => exact h _ (max_some ys y).1

theorem min_some (xs : List Int) (z : Int) :
    let answer := (xs.foldl (fun acc x => match acc with
      | none => x | some m => min m x) (some z : Option Int)).getD 0
    answer ∈ z::xs ∧ ∀ x ∈ z::xs, answer ≤ x := by
  induction xs generalizing z with
  | nil => simp
  | cons b bs ih =>
    have h := ih (min z b)
    simp only [List.foldl_cons,show min (some z) (some b) = some (min z b) by rfl]
    obtain ⟨hd,ha⟩ := h
    constructor
    · rcases List.mem_cons.mp hd with he|hm
      · rw [he]
        by_cases hz : z ≤ b
        · rw [min_eq_left hz];simp
        · rw [min_eq_right (le_of_not_ge hz)];simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · intro x hx
      have hb := ha _ List.mem_cons_self
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hb.trans (min_le_left _ _)
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hb.trans (min_le_right _ _)
      · exact ha _ (List.mem_cons_of_mem _ hx)

theorem min_rotation (hx : x ∈ xs) : intMinOr 0 xs ≤ x := by
  cases xs with
  | nil => contradiction
  | cons y ys => exact (min_some ys y).2 x hx

theorem min_small (h : ∀ x ∈ xs, Small x) : Small (intMinOr 0 xs) := by
  cases xs with
  | nil => exact show Small 0 by decide
  | cons y ys => exact h _ (min_some ys y).1

def forward (n : Nat) : Int := 1 + Int.ofNat n

def backward (n : Nat) : Int := -(1 + Int.ofNat n)

theorem positive (x : Int) :
    intRangeInclusive 1 x = (List.range x.toNat).map forward := by
  unfold intRangeInclusive
  split
  · rw [show x.toNat = 0 by omega];rfl
  · rw [show (x-1+1).toNat = x.toNat by omega];rfl

theorem negative (x : Int) :
    (intRange x 0).reverse = (List.range (-x).toNat).map backward := by
  unfold intRange
  split
  · rw [show (-x).toNat = 0 by omega];rfl
  · rw [Int.zero_sub]
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp only [List.length_reverse,List.length_map,List.length_range] at hi
    rw [List.getElem_reverse,List.getElem_map,List.getElem_range,List.getElem_map,List.getElem_range]
    rw [List.length_map,List.length_range,backward]
    change x + (((-x).toNat - 1 - i : Nat) : Int) = -(1 + (i : Int))
    omega

#assert_axioms max_rotation [propext, Classical.choice, Quot.sound] native []
#assert_axioms min_rotation [propext, Classical.choice, Quot.sound] native []
#assert_axioms negative [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
