import Midfall.Compiler.Opening.Horner

/-!
The product polynomial and each Lagrange basis denominator. Removing
one index agrees with the filter used by the verifier, regardless of
the ordering of the points.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2

variable {F : Type} [Field F]


def peers {α : Type} (ps : Array α) (fallback : α) (j : Nat) : List α :=
  ((List.range ps.size).filter (fun k => k ≠ j)).map (fun k => ps.getD k fallback)

variable {α β : Type}

theorem get_at {a : Array α} {i : Nat} (hi : i < a.size) (d : α) :
    a.getD i d = a[i] := by
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hi,Option.getD_some]

theorem map_range_get (a : Array α) (d : α) :
    (List.range a.size).map (fun i => a.getD i d) = a.toList := by
  apply List.ext_getElem
  · simp
  intro i hi _
  simp only [List.length_map,List.length_range] at hi
  simp only [List.getElem_map,List.getElem_range,Array.getElem_toList,get_at hi]

theorem peers_perm {ps : Array α} (d : α) {j : Nat} (hj : j < ps.size) :
    ps.toList.Perm (ps.getD j d :: peers ps d j) := by
  have h := (List.perm_cons_erase (List.mem_range.mpr hj)).map (fun i => ps.getD i d)
  rw [map_range_get,List.map_cons,List.nodup_range.erase_eq_filter] at h
  have he : (fun k => k != j) = (fun k => decide (k ≠ j)) := by
    funext k
    apply Bool.eq_iff_iff.mpr
    simp
  rw [he] at h
  exact h

theorem peers_length {ps : Array α} (d : α) {j : Nat} (hj : j < ps.size) :
    (peers ps d j).length = ps.size-1 := by
  have h := (peers_perm d hj).length_eq
  rw [Array.length_toList,List.length_cons] at h
  omega

theorem peers_map {ps : Array α} (f : α → β) (a : α) (b : β) (j : Nat) :
    peers (ps.map f) b j = (peers ps a j).map f := by
  rw [peers,peers,Array.size_map,List.map_map]
  apply List.map_congr_left
  intro i hi
  have h := List.mem_range.mp (List.mem_filter.mp hi).1
  rw [get_at (by rw [Array.size_map]; exact h),Array.getElem_map,Function.comp_apply,get_at h]

def basis (ps : Array F) (j : Nat) : F :=
  vanishing (peers ps 0 j) (ps.getD j 0)

theorem vanishing_factor {ps : Array F} {j : Nat} (hj : j < ps.size) (z : F) :
    vanishing ps.toList z = (z-ps.getD j 0) * vanishing (peers ps 0 j) z := by
  rw [← vanishing_cons]
  exact ((peers_perm 0 hj).map (fun p => z - p)).prod_eq

theorem zero_vanishing_iff (xs : List F) (z : F) :
    vanishing xs z = 0 ↔ z ∈ xs := by
  rw [vanishing,List.prod_eq_zero_iff]
  simp [sub_eq_zero]

theorem basis_ne {ps : Array F} (hn : ps.toList.Nodup) {j : Nat} (hj : j < ps.size) :
    basis ps j ≠ 0 := by
  have h := ((peers_perm 0 hj).nodup_iff.mp hn)
  rw [basis]
  exact mt (zero_vanishing_iff _ _).mp (List.nodup_cons.mp h).1

theorem basis_zero {ps : Array F} {i j : Nat} (hi : i < ps.size)
    (hne : i ≠ j) (he : ps.getD j 0 = ps.getD i 0) : basis ps j = 0 := by
  rw [basis,zero_vanishing_iff,he]
  exact List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hi,decide_eq_true hne⟩)

theorem get_map {ps : Array α} (f : α → β) (a : α) (b : β)
    {j : Nat} (hj : j < ps.size) :
    (ps.map f).getD j b = f (ps.getD j a) := by
  rw [get_at (by rw [Array.size_map]; exact hj),Array.getElem_map,get_at hj]

theorem basis_right {ps : Array F} {z : F} (hz : vanishing ps.toList z ≠ 0)
    {j : Nat} (hj : j < ps.size) :
    vanishing (peers ps 0 j) z * (vanishing ps.toList z)⁻¹ = (z-ps.getD j 0)⁻¹ := by
  rw [vanishing_factor hj z] at hz ⊢
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel₀ (right_ne_zero_of_mul hz),one_mul]

#assert_axioms basis_ne [propext, Classical.choice, Quot.sound] native []
#assert_axioms basis_right [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
