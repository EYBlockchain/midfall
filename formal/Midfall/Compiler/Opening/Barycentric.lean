import Midfall.Compiler.Opening.Factors

/-!
One symbolic interpolation block. Its forward pass matches the emitted
multiplication order, and its subtraction loop agrees with the native
interpolation even for evaluations at the zero scalar.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)


def adjust (ds bs ys : List Term) (acc : Term) : Term :=
  ((ds.zip bs).zip ys).foldl
    (fun a e => minus a (times (times e.2 e.1.1) e.1.2)) acc

def Row.value (row : Row) (z : Term) : Term :=
  if row.points.size = 1 then
    times (minus row.proofEval (row.evals.getD 0 (.lit 0))) row.inverse
  else
    let xs := batch (row.factors z) row.inverse
    let ds := xs.take row.points.size
    let bs := xs.drop row.points.size
    adjust ds bs row.evals.toList (times row.proofEval (product ds))

def deduct (e : (FrR × FrR) × FrR) := e.2 * e.1.1 * e.1.2

theorem adjust_eval (m : Memory) (ds bs ys : List Term) (acc : Term) :
    (adjust ds bs ys acc).eval m = acc.eval m -
      ((((values m ds).zip (values m bs)).zip (values m ys)).map deduct).sum := by
  induction ds generalizing bs ys acc with
  | nil => simp [adjust,values]
  | cons d ds ih =>
    cases bs with
    | nil => simp [adjust,values]
    | cons b bs =>
      cases ys with
      | nil => simp [adjust,values]
      | cons y ys =>
        change (adjust ds bs ys (minus acc (times (times y d) b))).eval m = _
        rw [ih,minus_eval,Vm.Execution.times_eval,Vm.Execution.times_eval,sub_sub]
        simp only [values,List.map_cons,List.zip_cons_cons,List.sum_cons,deduct]

theorem inverse_product (xs : List FrR) :
    (xs.map Inv.inv).prod = xs.prod⁻¹ := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons,List.prod_cons,ih,List.prod_cons,mul_inv]

theorem deduct_sum (ps ys : Array FrR) (z : FrR) :
    (((((ps.toList.map fun p => z-p).map Inv.inv).zip
      (((List.range ps.size).map (basis ps)).map Inv.inv)).zip ys.toList).map deduct).sum =
      (((List.range ps.size).zip ys.toList).map (contribution ps z)).sum := by
  rw [← map_range_get ps 0,List.map_map,List.map_map,List.map_map,
    List.zip_map',List.zip_map_left,List.map_map]
  rfl

theorem Row.batch_pair (row : Row) (m : Memory) (z : Term)
    (hi : row.inverse.eval m = ((row.guard z).eval m)⁻¹)
    (hg : (row.guard z).eval m ≠ 0) (hn : row.points.size ≠ 1) :
    let xs := batch (row.factors z) row.inverse
    values m (xs.take row.points.size) =
      ((fieldArray m row.points).toList.map fun p => z.eval m - p).map Inv.inv ∧
    values m (xs.drop row.points.size) =
      (((List.range (fieldArray m row.points).size).map (basis (fieldArray m row.points))).map Inv.inv) := by
  have h := batch_value m (row.factors z) row.inverse hi hg
  rw [factor_values,ite_eq_right hn,List.map_append] at h
  have hl : (((fieldArray m row.points).toList.map fun p => z.eval m - p).map Inv.inv).length =
      row.points.size := by simp [fieldArray]
  dsimp only
  rw [values,List.map_take,values,List.map_drop]
  unfold values at h
  rw [h]
  constructor
  · rw [← hl,List.take_left]
  · rw [← hl,List.drop_left,hl,fieldArray,Array.size_map]

theorem Row.value_eq (row : Row) (m : Memory) (z : Term)
    (hl : row.points.size = row.evals.size)
    (hn : (fieldArray m row.points).toList.Nodup)
    (hi : row.inverse.eval m = ((row.guard z).eval m)⁻¹)
    (hg : (row.guard z).eval m ≠ 0) :
    (row.value z).eval m = residual (fieldArray m row.points) (fieldArray m row.evals)
      (row.proofEval.eval m) (z.eval m) := by
  rw [value]
  split
  next hs =>
    obtain ⟨p,hp⟩ := Array.size_eq_one_iff.mp hs
    obtain ⟨e,he⟩ := Array.size_eq_one_iff.mp (hl.symm.trans hs)
    rw [Vm.Execution.times_eval,minus_eval,hi,guard,product_eval,factor_values,ite_eq_left hs,
      hp,he]
    have hf (a : Term) : fieldArray m #[a] = #[a.eval m] := by simp [fieldArray]
    rw [hf,hf,residual_one]
    simp [Array.getD]
  next hs =>
    obtain ⟨hd,hb⟩ := row.batch_pair m z hi hg hs
    have hz := (row.guard_iff m z hn).mp hg
    dsimp only
    rw [adjust_eval,Vm.Execution.times_eval,product_eval,hd,hb,inverse_product,
      residual_sum _ _ _ _ hz]
    rw [show values m row.evals.toList = (fieldArray m row.evals).toList by
      simp [values,fieldArray],deduct_sum,vanishing]

#assert_axioms Row.value_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
