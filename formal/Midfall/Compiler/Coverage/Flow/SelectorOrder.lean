import Midfall.Compiler.Coverage.Flow.GuardPermutation

/-! Canonical selector-key order, ignoring unreferenced simple selectors. -/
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

open PlanNew (pn)
open Vm (Term)
open Direct (Slot)
open Direct.Structured (Inputs Bindings querySlots queryLayout load image bindings Bound)
open Allocation (tables)


namespace Selectors
open QuotientFold (sortedNats)
open Fold (Bucket insertKey keys active labelsOK)
variable {xs ys : List Bucket} {labels : List Bucket} {indices : List Nat}
  {x y : Bucket} {a n k : Nat} {v : Key} {cs : Array Nat}

def Asc (xs : List Bucket) := xs.Pairwise (fun a b => optionNatLt a b = true)

theorem member : x ∈ insertKey y xs ↔ x = y ∨ x ∈ xs := by
  induction xs with
  | nil => simp [insertKey]
  | cons z zs ih =>
    rw [insertKey]
    by_cases h : z = y
    · subst z
      simp
    · simp only [show (z == y) = false from beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,↓reduceIte]
      split <;> simp only [List.mem_cons,ih]
      tauto

theorem insert_asc (h : Asc xs) : Asc (insertKey y xs) := by
  unfold Asc at *
  induction xs with
  | nil => simp [insertKey]
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp h
    rw [insertKey]
    split
    · exact h
    split
    · rename_i hy
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hy
      · exact optionNatLt_trans _ _ _ hy (hx z hz)
    · rename_i he hy
      refine List.pairwise_cons.mpr ⟨?_,ih ht⟩
      intro z hz
      rcases member.mp hz with rfl | hz
      · exact (optionNatLt_trichotomy _ x).resolve_left hy |>.resolve_left
          (fun h => he (beq_iff_eq.mpr h.symm))
      · exact hx z hz

theorem keys_cons : keys (x :: xs) = insertKey x (keys xs) := by
  rw [keys,List.reverse_cons,List.foldl_append]; rfl

theorem ascending (xs : List Bucket) : Asc (keys xs) := by
  induction xs with
  | nil => simp [Asc,keys]
  | cons x xs ih => rw [keys_cons]; exact insert_asc ih

theorem mem_keys : x ∈ keys xs ↔ x ∈ xs := by
  induction xs with
  | nil => rfl
  | cons y ys ih => rw [keys_cons,member,ih,List.mem_cons]

theorem nodup (xs : List Bucket) : (keys xs).Nodup := by
  apply List.Pairwise.imp _ (ascending xs)
  intro a b hab he
  subst b
  cases a <;> simp [optionNatLt] at hab

theorem ascending_filter (xs : List Bucket) : ((keys xs).filterMap id).Pairwise (· < ·) := by
  apply List.Pairwise.filterMap id _ (ascending xs)
  intro a b hab i hi j hj
  change a = some i at hi
  change b = some j at hj
  subst a b
  simpa only [optionNatLt,decide_eq_true_eq] using hab

theorem filter_active (ho : indices.Pairwise (· < ·))
    (hm : ∀ i, some i ∈ labels → i ∈ indices) :
    (keys labels).filterMap id = Fold.active labels indices := by
  have h₁ := ascending_filter labels
  have h₂ : (Fold.active labels indices).Pairwise (· < ·) := ho.filter _
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ _ _ => by omega) h₁ h₂
  apply (List.perm_ext_iff_of_nodup h₁.nodup h₂.nodup).mpr
  intro i
  simp only [List.mem_filterMap,id_eq,exists_eq_right,Fold.active,List.mem_filter,decide_eq_true_eq,
    mem_keys]
  exact ⟨fun h => ⟨hm _ h,h⟩,And.right⟩

theorem labels_ok (ho : indices.Pairwise (· < ·)) (hw : ∀ i ∈ indices, i < n)
    (hm : ∀ i, some i ∈ labels → i ∈ indices) : labelsOK labels (sortedNats indices) n := by
  rw [sortedNats,List.mergeSort_eq_self (· ≤ ·) (ho.imp (fun h => le_of_lt h))]
  refine ⟨nodup _,filter_active ho hm,hw,List.any_eq_false.mpr ?_⟩
  intro x hx
  cases x with
  | none => exact Bool.false_ne_true
  | some i => simp [Nat.not_le_of_lt (hw i (hm i hx))]

#assert_axioms labels_ok [propext, Classical.choice, Quot.sound] native []

end Selectors

end Midfall.CheckedGenerator.Coverage.Flow
