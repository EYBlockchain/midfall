import Midfall.Proofs.Grouping.Passes

/-!
# Midfall.Proofs.Grouping.Result: the result of the grouping

## Purpose
The three passes put together: when `construct_intermediate_sets` succeeds, and with which result,
in terms of the names of the queries only. Layer: all.

## Main definitions
* `IsGrouping`: two arrays are the result of the grouping: which commitments, which set and which
  evaluations each has, and the points of each set.

## Main statements
* `grouping_ok`: **queries with different names are grouped**, and the result is `IsGrouping`.
* `grouping_err`: **a repeated name is refused.**

## Proof strategy
`pass1_spec` decides between the two. For the first, `pass2_spec`, `pass3_spec` and `fill_spec` are
put together entry by entry.

## Assumptions
The comparison of commitments agrees with the equality of names on the queries at hand.

## Not covered
That the groups are the planner's: `Model` and `Sets` of this folder.

## References
Rust `proofs/src/poly/kzg/utils.rs:37-133` (`construct_intermediate_sets`);
`Midfall/Reference/Exec/Kzg/Utils.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Grouping

open Midfall Midfall.Halo2

section Result
variable {K F C : Type} [DecidableEq K] [Field F] [BEq F] [LawfulBEq F]
  {eqC : CommitmentReference F C → CommitmentReference F C → Bool}
  {key : CommitmentReference F C → K}

/-- **The result of the grouping, from the names `L` of the queries `qs`.** -/
structure IsGrouping (key : CommitmentReference F C → K) (qs : List (VerifierQuery F C))
    (cm : Array (CD F C)) (ps : Array (Array F)) : Prop where
  /-- One entry for each commitment. -/
  keys : cm.toList.map (fun cd => key cd.commitment) = keys (names key qs)
  /-- Each entry has the commitment of a query. -/
  src : ∀ cd ∈ cm.toList, ∃ q ∈ qs, cd.commitment = q.commitment
  /-- The set of an entry. -/
  index : ∀ cd ∈ cm.toList, cd.setIndex =
    (sets (names key qs)).idxOf (numbers (names key qs) (key cd.commitment))
  /-- As many evaluations as points. -/
  size : ∀ cd ∈ cm.toList, cd.evals.size = (numbers (names key qs) (key cd.commitment)).length
  /-- Each evaluation is at the position of its point. -/
  evals : ∀ cd ∈ cm.toList, ∀ q ∈ qs, key q.commitment = key cd.commitment →
    cd.evals[(numbers (names key qs) (key q.commitment)).idxOf
      ((points (names key qs)).idxOf q.point)]? = some q.eval
  /-- The points of the sets. -/
  points : ps = ((sets (names key qs)).map fun s =>
    (s.filterMap fun i => (points (names key qs))[i]?).toArray).toArray

/-- **The grouping refuses the queries when a commitment is opened twice at a point.** -/
theorem grouping_err {qs : Array (VerifierQuery F C)}
    (h : ∀ a ∈ qs.toList, ∀ b ∈ qs.toList, eqC a.commitment b.commitment =
      decide (key a.commitment = key b.commitment)) (hn : ¬ (names key qs.toList).Nodup) :
    ∃ e, constructIntermediateSets eqC qs = .error e := by
  rcases pass1_spec (eqC := eqC) (key := key) qs.toList [] [] [] (by simpa using h)
    ⟨rfl, rfl, by simp⟩ List.nodup_nil with ⟨-, -, -, -, h'⟩ | ⟨e, he, -⟩
  · exact absurd h' hn
  · exact ⟨e, by unfold constructIntermediateSets; rw [he]; rfl⟩

/-- **The grouping of queries with different names.** -/
theorem grouping_ok {qs : Array (VerifierQuery F C)}
    (h : ∀ a ∈ qs.toList, ∀ b ∈ qs.toList, eqC a.commitment b.commitment =
      decide (key a.commitment = key b.commitment)) (hn : (names key qs.toList).Nodup) :
    ∃ cm ps, constructIntermediateSets eqC qs = .ok (cm, ps) ∧
      IsGrouping key qs.toList cm ps := by
  rcases pass1_spec (eqC := eqC) (key := key) qs.toList [] [] [] (by simpa using h)
    ⟨rfl, rfl, by simp⟩ List.nodup_nil with ⟨pts, cms, h1, hI, -⟩ | ⟨-, -, h'⟩
  · rw [List.nil_append] at hI
    set L := names key qs.toList with hL
    have hsort : cms.map (fun cd => (key cd.commitment, natSort cd.pointIndices.toList)) =
        (keys L).map fun k => (k, numbers L k) := by
      have := congrArg (List.map fun e : K × List ℕ => (e.1, natSort e.2)) hI.rows
      rw [List.map_map, List.map_map] at this
      exact this
    have hset : (cms.map fun cd => natSort cd.pointIndices.toList).foldl addNew [] = sets L := by
      have := congrArg (List.map Prod.snd) hsort
      rw [List.map_map, List.map_map] at this
      exact congrArg firsts this
    have hkeys : cms.map (fun cd => key cd.commitment) = keys L := by
      have := congrArg (List.map Prod.fst) hsort
      rw [List.map_map, List.map_map] at this
      refine this.trans ?_
      conv_rhs => rw [← List.map_id (keys L)]
      rfl
    have h2 := pass2_spec cms [] []
    rw [hset] at h2
    simp only [List.zipIdx_nil, List.reverse_nil, List.nil_append] at h2
    set cms1 := cms.map fun cd => { cd with
      evals := arrayReplicate cd.pointIndices.size (0 : F) } with hcms1
    have h3 := pass3_spec (eqC := eqC) (key := key) (L := L)
      (S := fun c => ∃ q ∈ qs.toList, c = q.commitment)
      (fun a b ⟨q, hq, e⟩ ⟨q', hq', e'⟩ => by rw [e, e']; exact h q hq q' hq')
      (csm := cms.map fun cd => (cd.commitment, natSort cd.pointIndices.toList))
      (by rw [List.map_map]; exact hsort)
      (by
        intro e he
        obtain ⟨cd, hcd, rfl⟩ := List.mem_map.mp he
        exact hI.src cd hcd)
      qs.toList cms1 (fun e he => he) (fun q hq => ⟨q, hq, rfl⟩) (by
        intro cd hcd
        obtain ⟨cd', hcd', rfl⟩ := List.mem_map.mp hcd
        exact hI.src cd' hcd')
    -- the entries after the third pass
    have hspec : ∀ cd ∈ cms1.map fun cd => qs.toList.foldl (fill key L) cd,
        ∃ cd0 ∈ cms, cd.commitment = cd0.commitment ∧
          cd.evals.size = (numbers L (key cd.commitment)).length ∧
          cd.setIndex = (sets L).idxOf (numbers L (key cd.commitment)) ∧
          ∀ q ∈ qs.toList, key q.commitment = key cd.commitment →
            cd.evals[(numbers L (key q.commitment)).idxOf ((points L).idxOf q.point)]? =
              some q.eval := by
      intro cd hcd
      obtain ⟨cd1, hcd1, rfl⟩ := List.mem_map.mp hcd
      obtain ⟨cd0, hcd0, rfl⟩ := List.mem_map.mp hcd1
      have hc := fill_commitment (key := key) L qs.toList
        { cd0 with evals := arrayReplicate cd0.pointIndices.size (0 : F) }
      have hm : (key cd0.commitment, natSort cd0.pointIndices.toList) ∈
          (keys L).map fun k => (k, numbers L k) := hsort ▸ List.mem_map_of_mem hcd0
      obtain ⟨k, -, e⟩ := List.mem_map.mp hm
      obtain ⟨rfl, e⟩ := Prod.mk.inj e
      obtain ⟨g1, g2, g3⟩ := fill_spec (key := key) (L := L)
        { cd0 with evals := arrayReplicate cd0.pointIndices.size (0 : F) } (by
          show (arrayReplicate cd0.pointIndices.size (0 : F)).size = _
          rw [e, (natSort_perm _).length_eq]
          simp [arrayReplicate]) qs.toList (fun e he => he) hn
      obtain ⟨q, hq, hqc⟩ := hI.src cd0 hcd0
      refine ⟨cd0, hcd0, hc, ?_, ?_, ?_⟩ <;> rw [hc]
      · exact g1
      · exact g2 ⟨q, hq, congrArg key hqc.symm⟩
      · exact g3
    refine ⟨(cms1.map fun cd => qs.toList.foldl (fill key L) cd).toArray, _, ?_, ?_, ?_, ?_, ?_,
      ?_, rfl⟩
    · unfold constructIntermediateSets
      rw [h1]
      simp only [bind, Except.bind, h2]
      rw [hI.pts, h3]
      simp only [pure, Except.pure]
      refine congrArg Except.ok (Prod.ext rfl (congrArg List.toArray ?_))
      conv_rhs => rw [← List.zipIdx_map_fst 0 (sets L), List.map_map]
      refine List.map_congr_left fun e _ => ?_
      simp only [listAt_eq]
      rfl
    · rw [List.toList_toArray, List.map_map, hcms1, List.map_map, ← hkeys]
      exact List.map_congr_left fun cd _ => congrArg key (fill_commitment _ _ _)
    · intro cd hcd
      obtain ⟨cd0, h0, e, -⟩ := hspec cd (by simpa using hcd)
      rw [e]
      exact hI.src cd0 h0
    · intro cd hcd
      exact (hspec cd (by simpa using hcd)).choose_spec.2.2.2.1
    · intro cd hcd
      exact (hspec cd (by simpa using hcd)).choose_spec.2.2.1
    · intro cd hcd
      exact (hspec cd (by simpa using hcd)).choose_spec.2.2.2.2
  · exact absurd hn h'

end Result

end Midfall.Proofs.Grouping
