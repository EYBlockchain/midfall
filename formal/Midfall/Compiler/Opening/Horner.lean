import Midfall.LoweringV3.LagrangeAlg
import Midfall.Halo2.Exec.Kzg.MultiOpen
import Midfall.Tools.Done

/-!
Evaluation of the native interpolation recurrence. The single-thread
chunked path, the zero polynomial and the sequential path all compute
the same Horner value.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2

variable {F : Type} [Field F]


def horner (z : F) : List F → F
  | [] => 0
  | c::cs => horner z cs * z + c

theorem evaluate_horner (poly : Array F) (z : F) : evaluate poly z = horner z poly.toList := by
  unfold evaluate
  generalize poly.toList = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.reverse_cons,List.foldl_append,List.foldl_cons,
      List.foldl_nil,ih,horner]

theorem eval_polynomial (poly : Array F) (z : F) :
    evalPolynomial numThreads poly z = .ok (horner z poly.toList) := by
  rw [← evaluate_horner]
  have hn : divCeil poly.size 1 = poly.size := by simp [divCeil]
  by_cases he : poly.size = 0
  · simp only [evalPolynomial,numThreads,he,Nat.zero_mul,Nat.zero_lt_one,↓reduceIte]
    rfl
  have hc : divCeil poly.size poly.size = 1 :=
    Nat.div_eq_of_lt_le (by omega) (by omega)
  have hp : powVartime z 0 = 1 := by simp [powVartime]
  have ht : poly.toList.take poly.size = poly.toList :=
    List.take_of_length_le (by rw [Array.length_toList])
  simp only [evalPolynomial,numThreads,ite_eq_right (by omega : ¬ poly.size * 2 < 1),
    Nat.one_ne_zero,↓reduceIte,hn,hc,show List.range 1 = [0] by rfl,
    List.map_cons,List.map_nil,Nat.zero_mul,List.drop_zero,ht,Array.toArray_toList,hp,
    mul_one,List.foldl_cons,List.foldl_nil,zero_add]
  rfl

theorem horner_zero (z : F) (n : Nat) : horner z (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,horner,ih,zero_mul,zero_add]

theorem horner_tail (z : F) (xs : List F) : horner z (xs ++ [0]) = horner z xs := by
  induction xs with
  | nil => simp [horner]
  | cons x xs ih => rw [List.cons_append,horner,ih,horner]

theorem horner_zip (z a b : F) (xs ys : List F) (hl : xs.length = ys.length) :
    horner z (List.zipWith (fun x y => x*a + y*b) xs ys) =
      horner z xs * a + horner z ys * b := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all [horner]
  | cons x xs ih =>
    cases ys with
    | nil => cases hl
    | cons y ys =>
      rw [List.zipWith_cons_cons,horner,ih ys (Nat.succ.inj hl),horner,horner]
      ring

theorem horner_step (z x t : F) (xs : List F) :
    horner z (lagrangeStep xs x t) = horner z xs * (z-x) * t := by
  rw [lagrangeStep,horner_zip z (-t*x) t _ _ (by simp),horner_tail,horner]
  ring

theorem step_length (xs : List F) (x t : F) :
    (lagrangeStep xs x t).length = xs.length + 1 := by
  simp [lagrangeStep]

def vanishing (xs : List F) (z : F) : F := (xs.map (fun x => z-x)).prod

theorem vanishing_cons (x z : F) (xs : List F) :
    vanishing (x::xs) z = (z-x) * vanishing xs z := by
  rw [vanishing,vanishing,List.map_cons,List.prod_cons]

def buildTerm (xs : List F) (y : F) (acc : List F × List F) :=
  (xs.zip (xs.map (fun x => (y-x)⁻¹))).foldl
    (fun st p => (lagrangeStep st.1 p.1 p.2,st.1)) acc

theorem term_shape (xs : List F) (y : F) (acc : List F × List F)
    (h : acc.1.length = acc.2.length+1) :
    (buildTerm xs y acc).1.length = acc.1.length + xs.length ∧
      (buildTerm xs y acc).2.length = acc.2.length + xs.length := by
  induction xs generalizing acc with
  | nil => simp [buildTerm]
  | cons x xs ih =>
    have he := ih (lagrangeStep acc.1 x (y-x)⁻¹,acc.1) (step_length ..)
    simp only [buildTerm,List.map_cons,List.zip_cons_cons,List.foldl_cons,
      step_length,List.length_cons] at he ⊢
    omega

theorem term_value (xs : List F) (z y : F) (acc : List F × List F) :
    horner z (buildTerm xs y acc).1 =
      horner z acc.1 * vanishing xs z * (vanishing xs y)⁻¹ := by
  induction xs generalizing acc with
  | nil => simp [buildTerm,vanishing]
  | cons x xs ih =>
    have he := ih (lagrangeStep acc.1 x (y-x)⁻¹,acc.1)
    simp only [buildTerm,List.map_cons,List.zip_cons_cons,List.foldl_cons,
      horner_step,vanishing_cons,mul_inv_rev] at he ⊢
    rw [he]
    ring

#assert_axioms eval_polynomial [propext, Classical.choice, Quot.sound] native []
#assert_axioms term_value [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
