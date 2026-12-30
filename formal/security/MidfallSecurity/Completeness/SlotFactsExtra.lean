import MidfallSecurity.Completeness.Stages

set_option autoImplicit false

namespace Midfall.Security.Completeness

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security.Abstract Midfall.Security.Assembly
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {C : Circuit (Fr p)} {N : ℕ}

/-- The element of a list found by `findIdx?`, together with its image under a map. -/
theorem getElem?_map_of_findIdx? {α β : Type} (l : List α) (p : α → Bool) (f : α → β) {i : Nat}
    (h : l.findIdx? p = some i) :
    ∃ x, l[i]? = some x ∧ p x = true ∧ (l.map f)[i]? = some (f x) := by
  obtain ⟨hi, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  refine ⟨l[i], List.getElem?_eq_getElem hi, hp, ?_⟩
  rw [List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

/-- Mapping a flatMap is flatMapping the composed map. -/
theorem flatMap_map_eq_map_flatMap {α β γ : Type} (xs : List α) (f : α → List β) (g : β → γ) :
    xs.flatMap (fun x => (f x).map g) = (xs.flatMap f).map g := by
  induction xs with
  | nil => rfl
  | cons x t ih => simp only [List.flatMap_cons, List.map_append, ih]

/-- `adviceCommitOrder` and the verifier's `adviceReadOrder` are the same order. -/
theorem adviceCommitOrder_eq_readOrder (cs : ConstraintSystem (Fr p)) :
    adviceCommitOrder cs = adviceReadOrder cs := rfl

end Midfall.Security.Completeness
