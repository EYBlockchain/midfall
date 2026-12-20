import Midfall.Compiler.Opening.Batch
import Midfall.Compiler.Opening.EvalSets
import Midfall.Compiler.Opening.Residual

/-!
The inversion guard for one point set. In the singleton case only the
difference is inverted. A larger set batches all differences and basis
products. Repeated points force a zero product.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)


def minus (a b : Term) := plus a (.neg b)

@[simp] theorem minus_eval (m : Memory) (a b : Term) :
    (minus a b).eval m = a.eval m - b.eval m := by
  rw [minus,Vm.Execution.plus_eval,Term.eval,sub_eq_add_neg]

structure Row where
  points : Array Term
  evals : Array Term
  proofEval : Term
  inverse : Term

def Row.native (row : Row) (m : Memory) : NativeRow :=
  ((fieldArray m row.points,fieldArray m row.evals),row.proofEval.eval m)

def Row.deltas (row : Row) (z : Term) := row.points.toList.map (minus z)

def Row.basisTerms (row : Row) :=
  (List.range row.points.size).map fun i =>
    product ((peers row.points (.lit 0) i).map (minus (row.points.getD i (.lit 0))))

def Row.factors (row : Row) (z : Term) :=
  if row.points.size = 1 then row.deltas z else row.deltas z ++ row.basisTerms

def Row.guard (row : Row) (z : Term) := product (row.factors z)

variable {row : Row} {m : Memory} {z : Term}

theorem Row.deltas_value (row : Row) (m : Memory) (z : Term) :
    values m (row.deltas z) = (fieldArray m row.points).toList.map (fun p => z.eval m - p) := by
  simp only [values,deltas,List.map_map,Function.comp_def,minus_eval,fieldArray,Array.toList_map]

theorem Row.basis_values (row : Row) (m : Memory) :
    values m row.basisTerms =
      (List.range row.points.size).map (basis (fieldArray m row.points)) := by
  rw [values,basisTerms,List.map_map]
  apply List.map_congr_left
  intro i hi
  rw [Function.comp_apply,product_eval,values,basis,vanishing,fieldArray,
    get_map _ (.lit 0) _ (List.mem_range.mp hi),peers_map _ (.lit 0)]
  simp only [List.map_map,Function.comp_def,minus_eval]

theorem Row.factor_values (row : Row) (m : Memory) (z : Term) :
    values m (row.factors z) =
      (fieldArray m row.points).toList.map (fun p => z.eval m - p) ++
      (if row.points.size = 1 then [] else
        (List.range row.points.size).map (basis (fieldArray m row.points))) := by
  rw [factors]
  split
  · rw [List.append_nil,deltas_value]
  · rw [show values m (row.deltas z ++ row.basisTerms) =
        values m (row.deltas z) ++ values m row.basisTerms from List.map_append,
      deltas_value,basis_values]

theorem Row.guard_iff (row : Row) (m : Memory) (z : Term)
    (h : (fieldArray m row.points).toList.Nodup) :
    (row.guard z).eval m ≠ 0 ↔ vanishing (fieldArray m row.points).toList (z.eval m) ≠ 0 := by
  rw [guard,product_eval,factor_values,List.prod_append,vanishing]
  have hb : ((List.range row.points.size).map (basis (fieldArray m row.points))).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro he
    obtain ⟨i,hi,he⟩ := List.mem_map.mp he
    exact basis_ne h (by rw [fieldArray,Array.size_map]; exact List.mem_range.mp hi) he
  split
  · rw [List.prod_nil,mul_one]
  · exact ⟨left_ne_zero_of_mul,fun hn => mul_ne_zero hn hb⟩

theorem Row.collapsed (row : Row) (m : Memory) (z : Term)
    (h : 1 < row.points.size)
    (hz : ∀ p ∈ row.points.toList, p.eval m = 0) : (row.guard z).eval m = 0 := by
  have h0 : 0 < row.points.size := by omega
  have ha : (fieldArray m row.points).getD 0 0 = (fieldArray m row.points).getD 1 0 := by
    rw [fieldArray,get_map _ (.lit 0) _ h0,get_map _ (.lit 0) _ h,get_at h0,get_at h]
    rw [hz _ (by simp [Array.getElem_mem h0]),hz _ (by simp [Array.getElem_mem h])]
  have hb := basis_zero (i := 1) (j := 0) (by rw [fieldArray,Array.size_map]; exact h)
    (by decide) ha
  rw [guard,product_eval,factor_values,ite_eq_right (by omega),List.prod_eq_zero_iff]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨0,List.mem_range.mpr h0,hb⟩)

#assert_axioms Row.guard_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Row.collapsed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
