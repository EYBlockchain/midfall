import Midfall.Proofs.Grouping.Model
import Midfall.Spec.Supported

/-!
# Midfall.Proofs.Coverage.Sections.PointSets: the planner's point sets are the sets of rotations

## Purpose
The planner finds the point sets of the opening argument by running the verifier's grouping on the
key's queries, with the powers of `ω` as points. A reader of `Supported` sees only rotations. This
file connects the two: if different rotations are different points, the planner's point sets are the
different sets of rotations, each with the polynomials opened there. Layer: coverage (SPEC §3,
§11).

## Main definitions
* `SetsOf Q sets`: **`sets` are the point sets of the queries `Q`**, in terms of rotations.

## Main statements
* `pointSets_spec`: **the planner's point sets are `SetsOf`; without a repeated query they exist.**
* `SetsOf.length`, `SetsOf.sum_rots`, `SetsOf.length_coms`: the numbers of point sets, of their
  rotations and of their polynomials, as cardinalities of the sets in `Plain`.

## Proof strategy
The planner's point sets are the groups of the queries (`pointSets_eq`,
`Midfall/Proofs/Grouping/Model.lean`), if a rotation and its point determine each other (`hinj`).
Two polynomials are in one group exactly when they are opened at the same rotations
(`numbers_eq_iff`), so the groups are the different sets of rotations.

## Assumptions
None.

## Not covered
The order of the point sets.

## References
`Midfall/Gen/Plan/Opening.lean` (`pointSets`); Rust `proofs/src/poly/kzg/utils.rs:37-133`,
`proofs/src/poly/kzg/mod.rs:373-424`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall.Halo2 Midfall.Reference Midfall.Reference.Schedule Midfall.Gen Midfall.Assumptions
open Midfall.Spec Midfall.Proofs.Grouping

/-! ### The sets of rotations -/

/-- A polynomial is opened somewhere. -/
theorem mem_polysOf {Q : List OpenQuery} {s : Option CommitSlot} :
    s ∈ polysOf Q ↔ ∃ r, (s, r) ∈ Q := by
  simp [polysOf]

/-- A rotation of a polynomial. -/
theorem mem_rotationsOf {Q : List OpenQuery} {s : Option CommitSlot} {r : Int} :
    r ∈ rotationsOf Q s ↔ (s, r) ∈ Q := by
  simp [rotationsOf]

/-- **`sets` are the point sets of the queries `Q`**: one for each set of rotations, with the
    polynomials that are opened at exactly these rotations. -/
structure SetsOf (Q : List OpenQuery) (sets : List PointSet) : Prop where
  /-- The rotations of a set are those of a polynomial, each once. -/
  rots : ∀ P ∈ sets, P.rots.Nodup ∧ ∃ s ∈ polysOf Q, P.rots.toFinset = rotationsOf Q s
  /-- The polynomials of a set are all those with its rotations, each once. -/
  coms : ∀ P ∈ sets, P.coms.Nodup ∧
    ∀ s, s ∈ P.coms ↔ s ∈ polysOf Q ∧ rotationsOf Q s = P.rots.toFinset
  /-- No two sets have the same rotations. -/
  nodup : (sets.map fun P => P.rots.toFinset).Nodup
  /-- Every polynomial is in a set. -/
  all : ∀ s ∈ polysOf Q, ∃ P ∈ sets, P.rots.toFinset = rotationsOf Q s

namespace SetsOf
variable {Q : List OpenQuery} {sets : List PointSet} (h : SetsOf Q sets)
include h

/-- The point sets, as sets of rotations, are `rotationSets`. -/
theorem toFinset : (sets.map fun P => P.rots.toFinset).toFinset = rotationSets Q := by
  ext R
  simp only [List.mem_toFinset, List.mem_map, rotationSets, Finset.mem_image]
  constructor
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨-, s, hs, he⟩ := h.rots P hP
    exact ⟨s, hs, he.symm⟩
  · rintro ⟨s, hs, rfl⟩
    exact h.all s hs

/-- **The number of point sets.** -/
theorem length : sets.length = (rotationSets Q).card := by
  rw [← h.toFinset, List.toFinset_card_of_nodup h.nodup, List.length_map]

/-- **The number of rotations of all point sets together.** -/
theorem sum_rots : (sets.map fun P => P.rots.length).sum = ∑ R ∈ rotationSets Q, R.card := by
  rw [← h.toFinset, List.sum_toFinset _ h.nodup, List.map_map]
  congr 1
  exact List.map_congr_left fun P hP => (List.toFinset_card_of_nodup (h.rots P hP).1).symm

/-- **The number of polynomials of a point set.** -/
theorem length_coms {P : PointSet} (hP : P ∈ sets) :
    P.coms.length = ((polysOf Q).filter fun s => rotationsOf Q s = P.rots.toFinset).card := by
  rw [← List.toFinset_card_of_nodup (h.coms P hP).1]
  congr 1
  ext s
  simp [(h.coms P hP).2]

end SetsOf

/-! ### The planner's point sets -/

/-- **The groups of queries without repetition are their sets of rotations.** -/
theorem setsOf_groupSets {Q : List OpenQuery} (hn : Q.Nodup) : SetsOf Q (groupSets Q) := by
  -- the rotations of a group are those of each of its polynomials
  have hR : ∀ {i : Nat} {s : Option CommitSlot}, s ∈ groupKeys Q i →
      (groupPoints Q i).Nodup ∧ (groupPoints Q i).toFinset = rotationsOf Q s := fun {i s} hs => by
    obtain ⟨h1, h2⟩ := groupPoints_of_key hn hs
    exact ⟨h1, by ext r; rw [List.mem_toFinset, h2, mem_rotationsOf]⟩
  -- two polynomials with the same rotations have the same number of a group
  have hI : ∀ {s t : Option CommitSlot}, rotationsOf Q s = rotationsOf Q t →
      numbers Q s = numbers Q t := fun h =>
    (numbers_eq_iff hn).2 fun r => by rw [← mem_rotationsOf, h, mem_rotationsOf]
  constructor
  · intro P hP
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hP
    obtain ⟨e, he, h1, -⟩ := group_nonempty hi
    exact ⟨(hR h1).1, e.1, mem_polysOf.2 ⟨e.2, he⟩, (hR h1).2⟩
  · intro P hP
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hP
    obtain ⟨e, he, h1, -⟩ := group_nonempty hi
    refine ⟨groupKeys_nodup _ _, fun s => ⟨fun hs => ?_, fun ⟨hs, h⟩ => ?_⟩⟩
    · obtain ⟨e', he', rfl⟩ := of_mem_keys (mem_groupKeys hs).1
      exact ⟨mem_polysOf.2 ⟨e'.2, he'⟩, (hR hs).2.symm⟩
    · obtain ⟨r, hr⟩ := mem_polysOf.1 hs
      refine List.mem_filter.2 ⟨mem_keys hr, ?_⟩
      rw [hI (h.trans (hR h1).2)]
      exact (List.mem_filter.1 h1).2
  · refine List.Nodup.map_on (fun P hP P' hP' h => ?_) (List.Nodup.map_on (fun i hi j hj h => ?_)
      ((sortById_perm _ _).nodup_iff.2 List.nodup_range))
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hP
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hP'
      obtain ⟨e, -, h1, -⟩ := group_nonempty hi
      obtain ⟨e', -, h2, -⟩ := group_nonempty hj
      have h3 := hI ((hR h1).2.symm.trans (h.trans (hR h2).2))
      have h4 := beq_iff_eq.1 (List.mem_filter.1 h1).2
      have h5 := beq_iff_eq.1 (List.mem_filter.1 h2).2
      rw [← h4, ← h5, h3]
    · obtain ⟨e, -, h1, -⟩ := group_nonempty hi
      have h2 : e.1 ∈ groupKeys Q j := by
        have h0 : groupKeys Q i = groupKeys Q j := congrArg PointSet.coms h
        rwa [← h0]
      exact (beq_iff_eq.1 (List.mem_filter.1 h1).2).symm.trans
        (beq_iff_eq.1 (List.mem_filter.1 h2).2)
  · intro s hs
    obtain ⟨r, hr⟩ := mem_polysOf.1 hs
    obtain ⟨i, hi, h1, -⟩ := group_of_mem hr
    exact ⟨_, List.mem_map_of_mem hi, (hR h1).2⟩

/-- **The planner's point sets are those of the rotations.** Reading guide:
    * `rots` are the rotations of the queries; `hinj`: two of them that are the same point are equal
      (`rotate_inj`, `RotationsApart`).
    * If `pointSets` succeeds, its result is `SetsOf`; if no query occurs twice, it succeeds.
    * Used for the refusals `duplicateQuery` and `window`, and for the opening's schedule. -/
theorem pointSets_spec {p : ℕ} [Fact (Nat.Prime p)] {G : Type} (vk : VerifyingKey (Fr p) G)
    (qs : List QueryShape) (rots : List Int) (hrots : ∀ r, r ∈ rots ↔ ∃ q ∈ qs, q.2.int = r)
    (hinj : ∀ a ∈ qs, ∀ b ∈ qs, vk.domain.rotateOmega 1 a.2 = vk.domain.rotateOmega 1 b.2 →
      a.2.int = b.2.int) :
    (∀ sets, pointSets vk rots qs = .ok sets → SetsOf (qs.map fun q => (q.1, q.2.int)) sets) ∧
      ((qs.map fun q => (q.1, q.2.int)).Nodup → ∃ sets, pointSets vk rots qs = .ok sets) := by
  have h := pointSets_eq (vk := vk) (rots := rots) (qs := qs) (fun q hq => (hrots _).2 ⟨q, hq, rfl⟩)
    fun i hi j hj he => by
      obtain ⟨a, ha, rfl⟩ := (hrots i).1 hi
      obtain ⟨b, hb, rfl⟩ := (hrots j).1 hj
      exact hinj a ha b hb he
  rw [h]
  split_ifs with hn
  · exact ⟨fun sets e => Except.ok.inj e ▸ setsOf_groupSets hn, fun _ => ⟨_, rfl⟩⟩
  · exact ⟨fun sets e => (by cases e), fun h => absurd h hn⟩

end Midfall.Proofs.Coverage
