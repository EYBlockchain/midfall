import Midfall.Proofs.Algebra.Schedule.Queries
import Midfall.Proofs.Grouping.Model

/-!
# Midfall.Proofs.Algebra.Schedule.PointSets: the number of point sets is the key's

## Purpose
The opening proof has one scalar per point set. The verifier finds the point sets by grouping its
queries (`constructIntermediateSets`), which happens after most of the proof was read. This file
proves that their number is nevertheless fixed by the key: it is `pointSetsAt vk F x` for the
challenge `x`, and this is `pointSetCount vk F` for every `x ≠ 0`. Algebra layer
(docs/SPEC.md §3).

## Main definitions
None.

## Main statements
* `kzgCommitBeq_slot`: the verifier compares two commitments by their slots.
* `pointSetsAt_of_ok`: when the verifier's grouping of queries of the key's shape succeeds with `n`
  sets, `pointSetsAt vk F x = some n`.
* `pointSetsAt_eq_one`: for `x ≠ 0`, `pointSetsAt vk F x = pointSetsAt vk F 1`.
* `pointSetsAt_eq_count`: under `PointSetsFixed`, or for `x ≠ 0`, that number is `pointSetCount`.

## Proof strategy
The number of groups is a function of the names of the queries, which commitment at which point
(`Midfall/Proofs/Grouping/`). It is used twice.
* From the run to the key: the queries of the run have the names of the key's queries at `x`. The
  verifier compares commitments by slot, and the single linear combination only with itself.
* From the challenge `x` to the challenge 1: the points are `x · ω^i`, and multiplication by a
  non-zero `x` is injective, so it renames the points and changes no group.
At `x = 0` all points are equal, and nothing relates the number of sets to that at 1. This is the
case `PointSetsFixed` is about.

## Assumptions
None.

## References
docs/SPEC.md §2.3; Rust: `proofs/src/poly/kzg/utils.rs:37-133`, `proofs/src/poly/query.rs:117-133`.
-/

set_option autoImplicit false

namespace Midfall.Reference.Schedule

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Proofs Midfall.Proofs.Grouping

/-! ### The number at a challenge -/

variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

/-- **For a challenge other than 0, the number of point sets is the one at 1**: multiplying all
    points by `x` changes no equality between them. -/
theorem pointSetsAt_eq_one (vk : VerifyingKey (Fr p) G) (F : Features) {x : Fr p} (hx : x ≠ 0) :
    pointSetsAt vk F x = pointSetsAt vk F 1 := by
  set Q := shapeNames (queryShape vk F) with hQ
  have hr : rename (rotPoint vk x) Q = rename (x * ·) (rename (rotPoint vk 1) Q) :=
    (congrArg (rename · Q) (funext (rotPoint_mul vk x))).trans
      (rename_rename (Q := Q)).symm
  have hs : Sep (x * ·) (rename (rotPoint vk 1) Q) := fun _ _ _ _ e => mul_left_cancel₀ hx e
  by_cases hn : (rename (rotPoint vk 1) Q).Nodup
  · rw [pointSetsAt_sets vk F 1 hn, pointSetsAt_sets vk F x (hr ▸ rename_nodup hs hn), ← hQ, hr,
      sets_rename hs]
  · have h0 : ∀ y, ¬ (rename (rotPoint vk y) Q).Nodup → pointSetsAt vk F y = none := fun y h => by
      by_contra hc
      exact h (nodup_of_pointSetsAt hc)
    rw [h0 1 hn, h0 x fun h => hn (List.Nodup.of_map _ (hr ▸ h))]

/-- **For the challenge of a run, the number is that of the key**: always if the challenge is not
    0, and under `PointSetsFixed` also if it is. -/
theorem pointSetsAt_eq_count {vk : VerifyingKey (Fr p) G} {F : Features} {x : Fr p}
    (hx : x ≠ 0 ∨ PointSetsFixed vk F) {n : Nat} (h : pointSetsAt vk F x = some n) :
    n = pointSetCount vk F := by
  by_cases h0 : x = 0
  · subst h0
    rcases hx with hx | hx | hx
    · exact absurd rfl hx
    · rw [h] at hx; cases hx
    · rw [h] at hx; exact Option.some.inj hx
  · rw [pointSetsAt_eq_one vk F h0] at h
    simp [pointSetCount, h]

/-! ### The number found by a run -/

variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- A test that holds on every pair `(a, a)` holds on a list paired with itself. -/
theorem all_zip_self {α : Type} {c : α × α → Bool} (h : ∀ a, c (a, a) = true) (l : List α) :
    (l.zip l).all c = true := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.zip_cons_cons, List.all_cons, h a, ih]; rfl

/-- The verifier's comparison finds a linear combination equal to itself. -/
theorem kzgCommitBeq_linear (ps : Array G₁) (ss : Array (Fr p)) (ls : Array CommitmentLabel) :
    kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) (.linear ps ss ls) (.linear ps ss ls) = true := by
  simp only [kzgCommitBeq, beq_self_eq_true, Bool.true_and, Bool.and_eq_true]
  refine ⟨all_zip_self (fun a => ?_) _, all_zip_self (fun a => by simp) _⟩
  show decideBool (P.decEqG₁ a a) = true
  cases P.decEqG₁ a a with
  | isTrue _ => rfl
  | isFalse h => exact absurd rfl h

/-- **The verifier compares two commitments by their slots**, if two linear combinations that it
    compares are the same one. -/
theorem kzgCommitBeq_slot {a b : CommitmentReference (Fr p) G₁}
    (h : slotOf a = none → slotOf b = none → a = b) :
    kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) a b = decide (slotOf a = slotOf b) := by
  cases a with
  | onePiece s _ =>
      cases b with
      | onePiece t _ =>
          show (s == t) = _
          rw [Bool.eq_iff_iff, beq_iff_eq]
          simp [slotOf]
      | linear _ _ _ => rfl
  | linear ps ss ls =>
      cases b with
      | onePiece t _ => rfl
      | linear _ _ _ => rw [← h rfl rfl, kzgCommitBeq_linear]; rfl

/-- **The number of point sets a run finds is `pointSetsAt` at its challenge.** If queries of the
    key's shape (`linearizeVia_queries`) are grouped into point sets, there are as many as the key's
    own queries have at `x`.

    The commitments that occur are the ones with a slot, compared by slot in both groupings, and
    the last one, which is compared with itself only. -/
theorem pointSetsAt_of_ok {vk : VerifyingKey (Fr p) G₁} {F : Features} {x : Fr p}
    {qs : Array (VerifierQuery (Fr p) G₁)}
    (hs : qs.toList.map seen = (queryShape vk F).map (shapeAt vk x))
    (hl : ∃ front lin, qs.toList = front ++ [lin] ∧ ∀ q ∈ front, (slotOf q.commitment).isSome)
    {r : IntermediateSets (Fr p) G₁}
    (h : constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .ok r) :
    pointSetsAt vk F x = some r.2.size := by
  obtain ⟨front, lin, hfl, hfront⟩ := hl
  have hlin : ∀ q ∈ qs.toList, slotOf q.commitment = none → q = lin := fun q hq h0 => by
    rw [hfl] at hq
    rcases List.mem_append.mp hq with hq | hq
    · have := hfront q hq; rw [h0] at this; cases this
    · exact List.mem_singleton.mp hq
  have hb : ∀ a ∈ qs.toList, ∀ b ∈ qs.toList, kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) a.commitment
      b.commitment = decide (slotOf a.commitment = slotOf b.commitment) := fun a ha b hb =>
    kzgCommitBeq_slot fun h1 h2 => by rw [hlin a ha h1, hlin b hb h2]
  -- the names of the run's queries are those of the key's
  have hL : names slotOf qs.toList = rename (rotPoint vk x) (shapeNames (queryShape vk F)) := by
    unfold rename
    rw [List.map_map]
    exact hs
  by_cases hn : (names slotOf qs.toList).Nodup
  · obtain ⟨cm, ps, h1, h2⟩ := grouping_ok hb hn
    rw [h1] at h
    cases h
    rw [pointSetsAt_sets vk F x (hL ▸ hn), h2.size_eq, hL]
  · obtain ⟨e, h1⟩ := grouping_err hb hn
    rw [h1] at h
    cases h

end Midfall.Reference.Schedule
