import Midfall.Compiler.Opening.Peers

/-!
The native batch-inverted array is reshaped back to the same rows.
Evaluating `lagrangeGo` at z then gives the sum of its Lagrange terms.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2

variable {F : Type} [Field F]


def differences (ps : Array F) (j : Nat) : List F :=
  (peers ps 0 j).map (fun x => ps.getD j 0 - x)

def instruction (ps : Array F) (row : Nat × F) : Nat × List F × F :=
  (row.1,(differences ps row.1).map Inv.inv,row.2)

def lagrangeTerm (ps : Array F) (z : F) (row : Nat × F) : F :=
  row.2 * vanishing (peers ps 0 row.1) z * (basis ps row.1)⁻¹

def interpolation (ps ys : Array F) (z : F) : F :=
  (((List.range ps.size).zip ys.toList).map (lagrangeTerm ps z)).sum

theorem reshape_map (xss : List (List F)) :
    lagrangeReshape xss ((xss.flatMap id).map Inv.inv) = xss.map (List.map Inv.inv) := by
  induction xss with
  | nil => rfl
  | cons xs xss ih =>
    rw [List.flatMap_cons,List.map_append,id_eq,lagrangeReshape,List.splitAt_eq]
    have h : (xs.map Inv.inv).length = xs.length := List.length_map _
    have ht : ((xs.map Inv.inv) ++ (xss.flatMap id).map Inv.inv).take xs.length =
        xs.map Inv.inv := by
      rw [← h,List.take_left]
    have hd : ((xs.map Inv.inv) ++ (xss.flatMap id).map Inv.inv).drop xs.length =
        (xss.flatMap id).map Inv.inv := by
      rw [← h,List.drop_left]
    rw [ht,hd]
    dsimp only
    rw [ih,List.map_cons]

theorem instructions (ps : Array F) (js : List Nat) (ys : List F) :
    (((js.zip ((js.map (differences ps)).map (List.map Inv.inv))).zip ys).map
      (fun p => (p.1.1,p.1.2,p.2))) = (js.zip ys).map (instruction ps) := by
  induction js generalizing ys with
  | nil => rfl
  | cons j js ih =>
    cases ys with
    | nil => rfl
    | cons y ys => rw [List.map_cons,List.map_cons,List.zip_cons_cons,List.zip_cons_cons,
        List.map_cons,List.zip_cons_cons,List.map_cons,ih]; rfl

theorem add_polynomial (z e : F) (xs ys : List F) (h : xs.length = ys.length) :
    horner z (List.zipWith (fun x y => x + y * e) xs ys) =
      horner z xs + horner z ys * e := by
  simpa only [mul_one] using horner_zip z 1 e xs ys h

theorem step_term (ps : Array F) (j : Nat) (e z : F) (poly : Array F)
    (hp : poly.size = ps.size) (hj : j < ps.size) :
    let pair := buildTerm (peers ps 0 j) (ps.getD j 0) ([1],[])
    let q := List.zipWith (fun f t => f + t * e) poly.toList pair.1
    pair.1.length = ps.size ∧ pair.2.length = ps.size-1 ∧ q.length = ps.size ∧
      horner z q = horner z poly.toList + lagrangeTerm ps z (j,e) := by
  obtain ⟨ha,hb⟩ := term_shape (peers ps 0 j) (ps.getD j 0) ([1],[]) rfl
  simp only [List.length_cons,List.length_nil,peers_length 0 hj] at ha hb
  rw [show 0+1+(ps.size-1) = ps.size by omega] at ha
  rw [zero_add] at hb
  dsimp only
  refine ⟨ha,hb,by rw [List.length_zipWith,Array.length_toList,hp,ha,min_self],?_⟩
  rw [add_polynomial _ _ _ _ (by rw [ha,Array.length_toList,hp]),term_value]
  simp only [horner,zero_mul,zero_add,one_mul,lagrangeTerm,basis]
  ring

theorem go_step (ps poly : Array F) (j : Nat) (e : F) (rest : List (Nat × List F × F))
    (hp : poly.size = ps.size) (hj : j < ps.size) :
    lagrangeGo ps ps.size poly (instruction ps (j,e)::rest) =
    lagrangeGo ps ps.size
      (List.zipWith (fun f t => f + t * e) poly.toList
        (buildTerm (peers ps 0 j) (ps.getD j 0) ([1],[])).1).toArray rest := by
  obtain ⟨ha,hb,_,_⟩ := step_term ps j e 0 poly hp hj
  unfold instruction differences
  dsimp only
  rw [lagrangeGo]
  simp only [buildTerm,peers,List.map_map,Function.comp_def] at ha hb ⊢
  rw [ha,hb,beq_self_eq_true,beq_self_eq_true]
  rfl

theorem go_value (ps : Array F) (z : F) (xs : List (Nat × F)) (poly : Array F)
    (hp : poly.size = ps.size) (hx : ∀ p ∈ xs, p.1 < ps.size) :
    ∃ out, lagrangeGo ps ps.size poly (xs.map (instruction ps)) = .ok out ∧
      horner z out.toList = horner z poly.toList + (xs.map (lagrangeTerm ps z)).sum := by
  induction xs generalizing poly with
  | nil => exact ⟨poly,by rw [List.map_nil,lagrangeGo],by simp⟩
  | cons p xs ih =>
    obtain ⟨j,e⟩ := p
    have hj : j < ps.size := hx (j,e) List.mem_cons_self
    obtain ⟨_,_,hl,he⟩ := step_term ps j e z poly hp hj
    rw [List.map_cons,go_step ps poly j e _ hp hj]
    obtain ⟨out,hout,hval⟩ := ih _ (List.size_toArray.trans hl)
      (fun x h => hx _ (List.mem_cons_of_mem _ h))
    refine ⟨out,hout,?_⟩
    rw [hval,List.toList_toArray,he,List.map_cons,List.sum_cons,add_assoc]


theorem interpolation_one (p e z : F) : interpolation #[p] #[e] z = e := by
  simp [interpolation,lagrangeTerm,basis,peers,vanishing]

variable [DecidableEq F]

theorem invert_all (xs : List F) : biInv xs = xs.map Inv.inv := by
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : x = 0 <;> simp [biInv,h,ih]

theorem reshape_inverse (xss : List (List F)) :
    lagrangeReshape xss (batchInvert (xss.flatMap id).toArray).1.toList =
      xss.map (List.map Inv.inv) := by
  rw [batchInvert_toList,invert_all,reshape_map]

theorem interpolate_value (ps ys : Array F) (z : F) (hl : ps.size = ys.size)
    (hn : ps.toList.Nodup) :
    ∃ poly, lagrangeInterpolate ps ys = .ok poly ∧
      evalPolynomial numThreads poly z = .ok (interpolation ps ys z) := by
  have hd : (ps.toList.any fun x => (ps.toList.erase x).contains x) = false := by
    rw [List.any_eq_false]
    exact fun _ _ hx => hn.not_mem_erase (List.contains_iff_mem.mp hx)
  by_cases hs : ps.size = 1
  · obtain ⟨p,rfl⟩ := Array.size_eq_one_iff.mp hs
    obtain ⟨e,rfl⟩ := Array.size_eq_one_iff.mp (hl.symm.trans hs)
    refine ⟨#[e],?_,?_⟩
    · simp only [lagrangeInterpolate,hd]
      rfl
    · rw [eval_polynomial,interpolation_one]
      simp [horner]
  obtain ⟨out,hout,hval⟩ := go_value ps z ((List.range ps.size).zip ys.toList)
    (List.replicate ps.size 0).toArray (by simp) (by
      intro row hm
      exact List.mem_range.mp (List.of_mem_zip (a := row.1) (b := row.2) hm).1)
  refine ⟨out,?_,?_⟩
  · have hdiff : ((List.range ps.size).map fun j =>
        ((List.range ps.size).filter fun k => k ≠ j).map fun k => ps.getD j 0 - ps.getD k 0) =
        (List.range ps.size).map (differences ps) := by
      unfold differences
      simp only [peers,List.map_map,Function.comp_def]
    rw [lagrangeInterpolate]
    simp only [beq_iff_eq,hl.symm,hd,hs,↓reduceIte,hdiff,reshape_inverse,instructions]
    exact hout
  · rw [eval_polynomial,hval,List.toList_toArray,horner_zero,zero_add]
    rfl

#assert_axioms interpolate_value [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
