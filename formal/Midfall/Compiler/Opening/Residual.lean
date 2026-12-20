import Midfall.Compiler.Opening.Interpolation
import Midfall.Assumptions.Pairing

/-!
One exact `fEval` step. The panic at a zero denominator is explicit.
For each interpolation term all factors cancel except the omitted
difference and the basis denominator.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

variable {F : Type} [Field F]


def contribution (ps : Array F) (z : F) (row : Nat × F) : F :=
  row.2 * (z - ps.getD row.1 0)⁻¹ * (basis ps row.1)⁻¹

def residual (ps ys : Array F) (q z : F) : F :=
  (q - interpolation ps ys z) * (vanishing ps.toList z)⁻¹

theorem residual_sum (ps ys : Array F) (q z : F)
    (hz : vanishing ps.toList z ≠ 0) :
    residual ps ys q z = q * (vanishing ps.toList z)⁻¹ -
      (((List.range ps.size).zip ys.toList).map (contribution ps z)).sum := by
  rw [residual,sub_mul,interpolation,← List.sum_map_mul_right]
  congr 2
  apply List.map_congr_left
  intro row hm
  have hj := List.mem_range.mp (List.of_mem_zip (a := row.1) (b := row.2) hm).1
  rw [lagrangeTerm,contribution,← basis_right hz hj]
  ring

theorem residual_one (p e q z : F) :
    residual #[p] #[e] q z = (q-e)*(z-p)⁻¹ := by
  rw [residual,interpolation_one]
  simp [vanishing]

abbrev NativeRow := (Array (Fr r) × Array (Fr r)) × Fr r

def nativeStep (x2 x3 acc : Fr r) (row : NativeRow) : Except Fault (Fr r) := do
  let rPoly ← lagrangeInterpolate row.1.1 row.1.2
  let rEval ← evalPolynomial numThreads rPoly x3
  let den := row.1.1.foldl (init := 1) fun a p => a * (x3 - p)
  match invert den with
  | none => throw (Fault.panic "proofs/src/poly/kzg/mod.rs:479")
  | some denInv => pure (acc * x2 + (row.2 - rEval) * denInv)

theorem fEval_eq (ps ys : Array (Array (Fr r))) (qs : List (Fr r)) (x2 x3 : Fr r) :
    MultiPrepare.fEval ps ys qs x2 x3 =
      (((ps.toList.zip ys.toList).zip qs).reverse.foldlM (nativeStep x2 x3) 0) := by
  unfold MultiPrepare.fEval
  congr 1
  funext acc row
  obtain ⟨⟨a,b⟩,c⟩ := row
  unfold nativeStep
  dsimp only
  congr 1
  funext p
  congr 1
  funext v
  cases invert (a.foldl (fun t x => t*(x3-x)) 1) <;> rfl

theorem vanish_eq (ps : Array F) (z : F) :
    ps.foldl (fun a p => a * (z-p)) 1 = vanishing ps.toList z := by
  rw [vanishing,List.prod_eq_foldl,List.foldl_map,Array.foldl_toList]

theorem nativeStep_eq (ps ys : Array (Fr r)) (q x2 x3 acc : Fr r)
    (hl : ps.size = ys.size) (hn : ps.toList.Nodup) :
    nativeStep x2 x3 acc ((ps,ys),q) =
      if vanishing ps.toList x3 = 0 then .error (.panic "proofs/src/poly/kzg/mod.rs:479")
      else .ok (acc*x2 + residual ps ys q x3) := by
  obtain ⟨poly,hi,he⟩ := interpolate_value ps ys x3 hl hn
  simp only [nativeStep,hi,Bind.bind,Except.bind,he,vanish_eq,invert]
  by_cases h : vanishing ps.toList x3 = 0 <;> simp only [h,↓reduceIte] <;> rfl

#assert_axioms nativeStep_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
