import Midfall.Proofs.Algebra.Stages.OpeningRel

/-!
# Midfall.Proofs.Algebra.Stages.Opening.PairStore: points in the store

## Purpose
The blocks of the pairing move points of four words between named places and small frames. This file
has the few facts about the store that their proofs use again and again: when a slot is in a range
of words, what a copy of a point leaves, and that a point is still there after a change elsewhere.
Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `regionW_mem`, `dataW_mem`, `regionW_sub`: membership of a slot in a range, on numbers.
* `RepPt.frame`, `RepPt.copy`: a point after a change elsewhere, a point just copied.
* `setM_frame`, `set_frame`: what a copy and a store do not change.

## Proof strategy
Unfolding.

## Assumptions
None.

## Not covered
Overlap in bytes between regions: it is the business of the certified check.

## References
`Midfall/Ir/Sem.lean` (`Store.setM`); `Midfall/Ir/Blocks/Opening/Plan.lean` (`OpeningWord.entry`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2
open Midfall.Ir (Store Slot RegionName OpeningWord dataIx)
open Midfall.Gen (Plan)

/-- **Membership of a memory slot in a range of words**, on numbers. -/
theorem regionW_mem (reg reg' : RegionName) (b n i : ℕ) :
    regionW reg b n (.mem reg' i) ↔ reg' = reg ∧ b ≤ i ∧ i < b + n := by
  constructor
  · rintro ⟨j, hj, h⟩
    injection h with h1 h2
    exact ⟨h1, by omega, by omega⟩
  · rintro ⟨rfl, h1, h2⟩
    exact ⟨i - b, by omega, by rw [Nat.add_sub_cancel' h1]⟩

/-- A range of words inside another one. -/
theorem regionW_sub {reg : RegionName} {a b m n : ℕ} {k : Slot} (h : regionW reg b m k)
    (h1 : a ≤ b) (h2 : b + m ≤ a + n) : regionW reg a n k := by
  obtain ⟨j, hj, rfl⟩ := h
  exact (regionW_mem _ _ _ _ _).mpr ⟨rfl, by omega, by omega⟩

/-- Membership of a memory slot in the words after a named word. -/
theorem dataW_mem (p : Plan) (w : OpeningWord) (reg : RegionName) (n i : ℕ) :
    dataW p w n (.mem reg i) ↔ reg = "data" ∧ p.opening.ix w ≤ i ∧ i < p.opening.ix w + n :=
  regionW_mem "data" reg _ n i

/-- What a copy of `w` words does not change. -/
theorem setM_frame (σ : Store) (reg : RegionName) (i : ℕ) (reg' : RegionName) (i' w : ℕ) (k : Slot)
    (h : ¬ regionW reg i w k) : σ.setM reg i reg' i' w k = σ k := by
  cases k with
  | var x => rfl
  | mem q j =>
      refine ite_eq_right fun hc => h ?_
      rw [regionW_mem]
      exact hc

/-- What a store does not change. -/
theorem set_frame (σ : Store) (reg : RegionName) (i : ℕ) (v : U256) (k : Slot)
    (h : ¬ regionW reg i 1 k) : σ.set (.mem reg i) v k = σ k := by
  refine ite_eq_right fun hc => h ?_
  rw [hc, regionW_mem]
  exact ⟨rfl, Nat.le_refl _, Nat.lt_succ_self _⟩

section Points
variable {G : Type} {g1 : G1Codec G}

/-- **A point is still there** after a change of slots that are not its four words. -/
theorem RepPt.frame {reg : RegionName} {i : ℕ} {Q : G} {σ σ' : Store} {W : Slot → Prop}
    (h : RepPt g1 reg i Q σ) (hf : ∀ k, ¬ W k → σ' k = σ k)
    (hd : ∀ j < 4, ¬ W (.mem reg (i + j))) : RepPt g1 reg i Q σ' :=
  fun j hj => (hf _ (hd j hj)).trans (h j hj)

/-- **A point just copied.** The source is read before anything is written, so the two places may
    overlap. -/
theorem RepPt.copy {reg reg' : RegionName} {i i' : ℕ} {Q : G} {σ : Store}
    (h : RepPt g1 reg' i' Q σ) : RepPt g1 reg i Q (σ.setM reg i reg' i' 4) := by
  intro j hj
  have h1 : i ≤ i + j ∧ i + j < i + 4 := by omega
  refine (ite_eq_left ⟨rfl, h1⟩).trans ?_
  rw [Nat.add_sub_cancel_left]
  exact h j hj

end Points

end Midfall.Proofs.Algebra.Stages
