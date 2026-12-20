import Midfall.Compiler.Coverage.Flow.PcsAligned

/-! The two insertion sorts agree on the ordered index stream, including ties. -/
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


open MultiPrepare (sortById)
variable {xs : List Nat} {ps : List (List Int)}

def sorting (ps : List (List Int)) :=
  insertionSortBy (lenIndexLt (ps.map List.length)) (List.range ps.length)

theorem permutation (ps : List (List Int)) : (sorting ps).Perm (List.range ps.length) :=
  Pcs.sort_perm _ _

theorem insert_pair (lens : List Nat) (i : Nat) (h : ∀ j ∈ xs, i < j) :
    sortById.insert (fun j => (lens.getD j 0,j)) i xs =
      insertionSortBy.insert (lenIndexLt lens) i xs := by
  induction xs with
  | nil => rfl
  | cons j xs ih =>
    have hij := h _ List.mem_cons_self
    have hji : ¬j < i := Nat.not_lt.mpr hij.le
    have hne : (j == i) ≠ true := mt eq_of_beq (Ne.symm (Nat.ne_of_lt hij))
    have he : lenIndexLt lens j i = decide (lens.getD j 0 < lens.getD i 0) := by
      unfold lenIndexLt natCmp
      split_ifs <;> simp_all
    rw [sortById.insert,insertionSortBy.insert,he,ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))]
    by_cases hk : lens.getD i 0 ≤ lens.getD j 0
    · simp only [Prod.le_def,hij.le,and_true,decide_eq_true_eq,ite_eq_left hk,
        ite_eq_right (Nat.not_lt.mpr hk)]
    · simp only [Prod.le_def,hij.le,and_true,decide_eq_true_eq,ite_eq_right hk,
        ite_eq_left (Nat.lt_of_not_le hk)]

/-- Pair order in the native model is componentwise. Every comparison in the
    actual algorithm inserts an earlier index among later indices. -/
theorem sorted_order (lens : List Nat) (h : xs.Pairwise (· < ·)) :
    sortById (fun i => (lens.getD i 0,i)) xs = insertionSortBy (lenIndexLt lens) xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    obtain ⟨hi,hxs⟩ := List.pairwise_cons.mp h
    rw [sortById,insertionSortBy,ih hxs]
    exact insert_pair _ _ fun _ hx => hi _ ((Pcs.sort_perm _ _).mem_iff.mp hx)

theorem point_size (v : Key) (xs : List Int) : (pointArray v xs).size = xs.length := by
  rw [pointArray,List.size_toArray,List.length_map]

theorem getD_size (v : Key) (ps : List (List Int)) (i : Nat) :
    (((ps.map (pointArray v)).toArray).getD i #[]).size = (ps.map List.length).getD i 0 := by
  rw [Array.getD_eq_getD_getElem?,List.getD_eq_getElem?_getD]
  simp only [List.getElem?_toArray,List.getElem?_map]
  cases ps[i]? with
  | none => rfl
  | some xs => exact point_size v xs

theorem native_order (v : Key) (ps : List (List Int)) :
    Opening.order (ps.map (pointArray v)).toArray = sorting ps := by
  unfold Opening.order sorting
  simp only [getD_size,List.size_toArray,List.length_map]
  exact sorted_order _ List.pairwise_lt_range

#assert_axioms native_order [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
