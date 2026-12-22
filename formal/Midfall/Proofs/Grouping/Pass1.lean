import Midfall.Proofs.Grouping.Firsts

/-!
# Midfall.Proofs.Grouping.Pass1: the first pass of the grouping

## Purpose
`construct_intermediate_sets` first walks over the queries and numbers the points; for each
commitment it collects the numbers of the points at which it is opened. This file says what the pass
returns, as a function of the *names* of the queries: which commitment, at which point. Names are
of any type `K`, so the result is used twice: for the queries of the verifier, and for the queries
from which the planner makes its point sets. Layer: all.

## Main definitions
* `points`, `keys`, `rowOf`: the points, the commitments, and the numbers of the points of one
  commitment, from a list of names.
* `names`: the names of queries. `Inv1`: what the pass has after some queries.
* `StepOk`: what one step may do.

## Main statements
* `pass1_spec`: **the pass succeeds exactly when no commitment is opened twice at a point**, and
  then it returns `points` and, for each of `keys`, its `rowOf`.
* `idxOf_mem_rowOf`: the number of a point is in the row of a commitment exactly when the query is
  there.

## Proof strategy
Induction on the queries that are left, with `Inv1` as invariant. One step: the commitment is new
(`step_new`), or it was there and either its row gets one number more or the query is a repetition
and the pass fails (`step_old`).

## Assumptions
The comparison of commitments agrees with the equality of names on the queries at hand. For the
verifier's queries this is proved from the matching with the plan (`kzg_beq`,
`Algebra/Stages/OpeningRef/`), for the planner's it is `modelCom_beq` (`Model.lean`).

## Not covered
The other two passes: `Passes` of this folder.

## References
Rust `proofs/src/poly/kzg/utils.rs:37-133` (`construct_intermediate_sets`);
lines 44-66 for this pass; `Midfall/Reference/Exec/Kzg/Utils.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Grouping

open Midfall Midfall.Halo2

/-! ### The groups as functions of the names of the queries -/

section Names
variable {K F : Type} [DecidableEq K] [BEq F] [LawfulBEq F]

/-- The different points. -/
def points (L : List (K × F)) : List F := firsts (L.map (·.2))

/-- The different commitments. -/
def keys (L : List (K × F)) : List K := firsts (L.map (·.1))

/-- The numbers of the points at which the commitment `k` is opened, in the order of the
    queries. -/
def rowOf (L : List (K × F)) (k : K) : List ℕ :=
  (L.filter (·.1 = k)).map fun e => (points L).idxOf e.2

omit [DecidableEq K] in
/-- The points of one query more. -/
theorem points_snoc (L : List (K × F)) (e : K × F) :
    points (L ++ [e]) = addNew (points L) e.2 := by
  unfold points
  rw [List.map_append, List.map_singleton, firsts_snoc]

omit [BEq F] [LawfulBEq F] in
/-- The commitments of one query more. -/
theorem keys_snoc (L : List (K × F)) (e : K × F) : keys (L ++ [e]) = addNew (keys L) e.1 := by
  unfold keys
  rw [List.map_append, List.map_singleton, firsts_snoc]

omit [DecidableEq K] in
/-- The point of a query is among the points. -/
theorem mem_points {L : List (K × F)} {e : K × F} (h : e ∈ L) : e.2 ∈ points L :=
  mem_firsts.mpr (List.mem_map_of_mem h)

omit [BEq F] [LawfulBEq F] in
/-- The commitment of a query is among the commitments. -/
theorem mem_keys {L : List (K × F)} {e : K × F} (h : e ∈ L) : e.1 ∈ keys L :=
  mem_firsts.mpr (List.mem_map_of_mem h)

omit [BEq F] [LawfulBEq F] in
/-- Every commitment is the one of a query. -/
theorem of_mem_keys {L : List (K × F)} {k : K} (h : k ∈ keys L) : ∃ e ∈ L, e.1 = k :=
  List.mem_map.mp (mem_firsts.mp h)

/-- One query more: its commitment has one number more. -/
theorem rowOf_snoc (L : List (K × F)) (e : K × F) (k : K) : rowOf (L ++ [e]) k =
    rowOf L k ++ if e.1 = k then [(points (L ++ [e])).idxOf e.2] else [] := by
  unfold rowOf
  rw [List.filter_append, List.map_append]
  refine congrArg₂ _ (List.map_congr_left fun a ha => ?_) ?_
  · rw [points_snoc, idxOf_addNew (mem_points (List.mem_filter.mp ha).1)]
  · by_cases h : e.1 = k <;> simp [h]

/-- A commitment that is not there has no number. -/
theorem rowOf_eq_nil {L : List (K × F)} {k : K} (h : k ∉ keys L) : rowOf L k = [] := by
  unfold rowOf
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  intro a ha
  simp only [decide_eq_true_eq]
  rintro rfl
  exact h (mem_firsts.mpr (List.mem_map_of_mem ha))

/-- A number is in the row of `k` exactly when the query is there. -/
theorem idxOf_mem_rowOf {L : List (K × F)} {k : K} {x : F} :
    (points L).idxOf x ∈ rowOf L k ↔ (k, x) ∈ L := by
  unfold rowOf
  constructor
  · intro h
    obtain ⟨a, ha, e⟩ := List.mem_map.mp h
    obtain ⟨ha, hk⟩ := List.mem_filter.mp ha
    have : a.2 = x := (List.idxOf_inj (mem_points ha)).mp e
    rw [← this, ← of_decide_eq_true hk]
    exact ha
  · exact fun h => List.mem_map.mpr ⟨(k, x), List.mem_filter.mpr ⟨h, by simp⟩, rfl⟩

end Names

/-! ### The first pass -/

section Pass1
variable {K F C : Type} [DecidableEq K] [BEq F] [LawfulBEq F]
  {eqC : CommitmentReference F C → CommitmentReference F C → Bool}
  {key : CommitmentReference F C → K}

/-- The names of queries: commitment and point. -/
def names (key : CommitmentReference F C → K) (qs : List (VerifierQuery F C)) : List (K × F) :=
  qs.map fun q => (key q.commitment, q.point)

/-- **What the first pass has after the queries `pre`.** -/
structure Inv1 (key : CommitmentReference F C → K) (pre : List (VerifierQuery F C)) (pts : List F)
    (cms : List (CD F C)) : Prop where
  /-- The points. -/
  pts : pts = points (names key pre)
  /-- The commitments, each with the numbers of its points. -/
  rows : cms.map (fun cd => (key cd.commitment, cd.pointIndices.toList)) =
    (keys (names key pre)).map fun k => (k, rowOf (names key pre) k)
  /-- Each commitment is the one of a query. -/
  src : ∀ cd ∈ cms, ∃ q ∈ pre, cd.commitment = q.commitment

/-- One step of the first pass, with the number of the point as a position. -/
theorem pass1_cons (q : VerifierQuery F C) (qs : List (VerifierQuery F C)) (pts : List F)
    (cms : List (CD F C)) : constructIntermediateSets.pass1 eqC (q :: qs) pts cms =
    match cms.findIdx? (fun cd => eqC cd.commitment q.commitment) with
    | some pos =>
      match cms[pos]? with
      | none => .error (Fault.panic "proofs/src/poly/kzg/utils.rs:55")
      | some cd =>
        if cd.pointIndices.toList.contains ((addNew pts q.point).idxOf q.point) then
          .error (Fault.error Error.opening)
        else constructIntermediateSets.pass1 eqC qs (addNew pts q.point) (cms.set pos
          { cd with pointIndices := cd.pointIndices.push ((addNew pts q.point).idxOf q.point) })
    | none => constructIntermediateSets.pass1 eqC qs (addNew pts q.point) (cms ++
        [{ CommitmentData.new q.commitment q.commitmentLabel with
          pointIndices := #[(addNew pts q.point).idxOf q.point] }]) := by
  rw [constructIntermediateSets.pass1, findIdx?_eq]
  by_cases h : q.point ∈ pts
  · simp only [h, ite_true, addNew, listAt_eq, listReplaceAt_eq]
    rfl
  · have : (pts ++ [q.point]).idxOf q.point = pts.length := by
      rw [List.idxOf_append_of_notMem h]; simp
    simp only [h, ite_false, addNew, listAt_eq, listReplaceAt_eq, this]
    rfl

/-- The search for a commitment of a query is the search for its name. -/
theorem findIdx?_key {pre : List (VerifierQuery F C)} {pts : List F} {cms : List (CD F C)}
    (hI : Inv1 key pre pts cms) {q : VerifierQuery F C}
    (h : ∀ a ∈ pre, eqC a.commitment q.commitment =
      decide (key a.commitment = key q.commitment)) :
    cms.findIdx? (fun cd => eqC cd.commitment q.commitment) =
      if key q.commitment ∈ keys (names key pre) then
        some ((keys (names key pre)).idxOf (key q.commitment)) else none := by
  rw [← findIdx?_eq]
  have h1 := congrArg (List.map Prod.fst) hI.rows
  rw [List.map_map, List.map_map] at h1
  have h2 : (keys (names key pre)).map (Prod.fst ∘ fun k => (k, rowOf (names key pre) k)) =
      keys (names key pre) := by
    conv_rhs => rw [← List.map_id (keys (names key pre))]
    rfl
  rw [← h2, ← h1, List.findIdx?_map]
  refine findIdx?_congr fun cd hcd => ?_
  obtain ⟨a, ha, e⟩ := hI.src cd hcd
  simp only [Function.comp_apply]
  rw [e, h a ha]
  rfl

omit [DecidableEq K] [BEq F] [LawfulBEq F] in
/-- The names of one query more. -/
theorem names_snoc (key : CommitmentReference F C → K) (pre : List (VerifierQuery F C))
    (q : VerifierQuery F C) :
    names key (pre ++ [q]) = names key pre ++ [(key q.commitment, q.point)] := by
  simp [names]

omit [DecidableEq K] [BEq F] [LawfulBEq F] in
/-- One query more with a new name: the names are still different. -/
theorem names_nodup_snoc {pre : List (VerifierQuery F C)} {q : VerifierQuery F C}
    (hn : (names key pre).Nodup) (hx : (key q.commitment, q.point) ∉ names key pre) :
    (names key (pre ++ [q])).Nodup := by
  rw [names_snoc]
  exact List.nodup_append.mpr ⟨hn, List.nodup_singleton _, fun a ha b hb e => by
    rw [List.mem_singleton] at hb
    exact hx (hb ▸ e ▸ ha)⟩

/-- **One step of the first pass is right**: either it goes on with the points and rows of one
    query more, whose names are still different, or the query was there and the step fails. -/
def StepOk (eqC : CommitmentReference F C → CommitmentReference F C → Bool)
    (key : CommitmentReference F C → K) (q : VerifierQuery F C)
    (qs pre : List (VerifierQuery F C)) (pts : List F) (cms : List (CD F C)) : Prop :=
  (∃ cms', Inv1 key (pre ++ [q]) (points (names key (pre ++ [q]))) cms' ∧
      (names key (pre ++ [q])).Nodup ∧
      constructIntermediateSets.pass1 eqC (q :: qs) pts cms =
        constructIntermediateSets.pass1 eqC qs (points (names key (pre ++ [q]))) cms') ∨
    ((key q.commitment, q.point) ∈ names key pre ∧
      ∃ e, constructIntermediateSets.pass1 eqC (q :: qs) pts cms = .error e)

/-- The step on a query whose commitment was there: it has one number more, or the query is a
    repetition. -/
theorem step_old {pre : List (VerifierQuery F C)} {pts : List F} {cms : List (CD F C)}
    (hI : Inv1 key pre pts cms) (hn : (names key pre).Nodup) {q : VerifierQuery F C}
    (h : ∀ a ∈ pre, eqC a.commitment q.commitment =
      decide (key a.commitment = key q.commitment)) (qs : List (VerifierQuery F C))
    (hkm : key q.commitment ∈ keys (names key pre)) : StepOk eqC key q qs pre pts cms := by
  have e2 := names_snoc key pre q
  have hpts : addNew pts q.point = points (names key (pre ++ [q])) := by
    rw [e2, points_snoc, hI.pts]
  have hfind := findIdx?_key hI h
  have hrow := rowOf_snoc (names key pre) (key q.commitment, q.point)
  rw [← e2] at hrow
  have hsrc : ∀ cd ∈ cms, ∃ q' ∈ pre ++ [q], cd.commitment = q'.commitment := by
    intro cd hcd
    obtain ⟨q', h1, h2⟩ := hI.src cd hcd
    exact ⟨q', by simp [h1], h2⟩
  unfold StepOk
  rw [pass1_cons, hfind, hpts]
  set k := key q.commitment with hk
  simp only [hkm, ite_true]
  set pos := (keys (names key pre)).idxOf k with hpos
  have hlt : pos < (keys (names key pre)).length := List.idxOf_lt_length_of_mem hkm
  have hget := congrArg (·[pos]?) hI.rows
  simp only [List.getElem?_map, hpos, getElem?_idxOf hkm, Option.map_some] at hget
  rw [← hpos] at hget
  cases hcd : cms[pos]? with
  | none => rw [hcd] at hget; cases hget
  | some cd =>
    rw [hcd] at hget
    obtain ⟨h1, h2⟩ := Prod.mk.inj (Option.some.inj hget)
    have hcont : cd.pointIndices.toList.contains
        ((points (names key (pre ++ [q]))).idxOf q.point) = true ↔
        (k, q.point) ∈ names key pre := by
      rw [List.contains_iff_mem, h2, e2, points_snoc]
      by_cases hx : q.point ∈ points (names key pre)
      · rw [idxOf_addNew hx, idxOf_mem_rowOf]
      · constructor
        · intro hm
          exfalso
          obtain ⟨a, ha, e⟩ := List.mem_map.mp hm
          have ha := mem_points (List.mem_filter.mp ha).1
          have : a.2 ∈ addNew (points (names key pre)) q.point := mem_addNew.mpr (.inl ha)
          rw [← idxOf_addNew ha q.point] at e
          exact hx ((List.idxOf_inj this).mp e ▸ ha)
        · exact fun hm => absurd (mem_points hm) hx
    dsimp only
    split
    · rename_i hc
      exact .inr ⟨hcont.mp hc, _, rfl⟩
    · rename_i hc
      refine .inl ⟨_, ⟨rfl, ?_, ?_⟩, names_nodup_snoc hn fun h => hc (hcont.mpr h), rfl⟩
      · have hks : keys (names key (pre ++ [q])) = keys (names key pre) := by
          rw [e2, keys_snoc, addNew, ite_eq_left hkm]
        rw [List.map_set, hI.rows, hks]
        refine List.ext_getElem? fun j => ?_
        rw [List.getElem?_set, List.length_map, List.getElem?_map, List.getElem?_map]
        split
        · rename_i hj
          subst hj
          rw [hpos, getElem?_idxOf hkm]
          simp [hrow, h1, h2]
        · rename_i hj
          cases hkj : (keys (names key pre))[j]? with
          | none => rfl
          | some k' =>
            have hne : k ≠ k' := by
              rintro rfl
              obtain ⟨hj', e⟩ := List.getElem?_eq_some_iff.mp hkj
              refine hj ?_
              rw [hpos, ← e]
              exact (firsts_nodup _).idxOf_getElem j hj'
            simp [hrow, hne]
      · intro cd' hcd'
        rcases List.mem_or_eq_of_mem_set hcd' with h | rfl
        · exact hsrc cd' h
        · exact hsrc cd (List.mem_of_getElem? hcd)

/-- The step on a query with a new commitment. -/
theorem step_new {pre : List (VerifierQuery F C)} {pts : List F} {cms : List (CD F C)}
    (hI : Inv1 key pre pts cms) (hn : (names key pre).Nodup) {q : VerifierQuery F C}
    (h : ∀ a ∈ pre, eqC a.commitment q.commitment =
      decide (key a.commitment = key q.commitment)) (qs : List (VerifierQuery F C))
    (hkm : key q.commitment ∉ keys (names key pre)) : StepOk eqC key q qs pre pts cms := by
  have e2 := names_snoc key pre q
  have hpts : addNew pts q.point = points (names key (pre ++ [q])) := by
    rw [e2, points_snoc, hI.pts]
  have hfind := findIdx?_key hI h
  have hrow := rowOf_snoc (names key pre) (key q.commitment, q.point)
  rw [← e2] at hrow
  have hsrc : ∀ cd ∈ cms, ∃ q' ∈ pre ++ [q], cd.commitment = q'.commitment := by
    intro cd hcd
    obtain ⟨q', h1, h2⟩ := hI.src cd hcd
    exact ⟨q', by simp [h1], h2⟩
  unfold StepOk
  rw [pass1_cons, hfind, hpts]
  set k := key q.commitment with hk
  simp only [hkm, ite_false]
  have hx : (k, q.point) ∉ names key pre := fun h =>
    hkm (mem_firsts.mpr (List.mem_map_of_mem h))
  refine .inl ⟨_, ⟨rfl, ?_, ?_⟩, names_nodup_snoc hn hx, rfl⟩
  · have hks : keys (names key (pre ++ [q])) = keys (names key pre) ++ [k] := by
      rw [e2, keys_snoc, addNew, ite_eq_right hkm]
    rw [List.map_append, hI.rows, hks, List.map_append]
    refine congrArg₂ _ (List.map_congr_left fun k' hk' => ?_) ?_
    · have hne : k ≠ k' := fun e => hkm (e ▸ hk')
      simp [hrow, hne]
    · simp [hrow, rowOf_eq_nil hkm, CommitmentData.new, ← hk]
  · intro cd hcd
    rcases List.mem_append.mp hcd with h | h
    · exact hsrc cd h
    · rw [List.mem_singleton] at h
      exact ⟨q, by simp, by rw [h]; rfl⟩

/-- **The first pass**: it succeeds exactly when no commitment is opened twice at a point, and then
    it has the points and the rows of all queries. -/
theorem pass1_spec : ∀ (qs pre : List (VerifierQuery F C)) (pts : List F) (cms : List (CD F C)),
    (∀ a ∈ pre ++ qs, ∀ b ∈ pre ++ qs, eqC a.commitment b.commitment =
      decide (key a.commitment = key b.commitment)) →
    Inv1 key pre pts cms → (names key pre).Nodup →
    (∃ pts' cms', constructIntermediateSets.pass1 eqC qs pts cms = .ok (pts', cms') ∧
      Inv1 key (pre ++ qs) pts' cms' ∧ (names key (pre ++ qs)).Nodup) ∨
    ∃ e, constructIntermediateSets.pass1 eqC qs pts cms = .error e ∧
      ¬ (names key (pre ++ qs)).Nodup
  | [], pre, pts, cms, _, hI, hn => .inl ⟨pts, cms, rfl, by simpa using hI, by simpa using hn⟩
  | q :: qs, pre, pts, cms, h, hI, hn => by
    have e1 : pre ++ q :: qs = (pre ++ [q]) ++ qs := by simp
    have hq : ∀ a ∈ pre, eqC a.commitment q.commitment =
        decide (key a.commitment = key q.commitment) :=
      fun a ha => h a (by simp [ha]) q (by simp)
    have H : StepOk eqC key q qs pre pts cms := by
      by_cases hkm : key q.commitment ∈ keys (names key pre)
      · exact step_old hI hn hq qs hkm
      · exact step_new hI hn hq qs hkm
    rcases H with ⟨cms', h1, h2, h3⟩ | ⟨h1, e, h2⟩
    · rw [h3, e1]
      exact pass1_spec qs (pre ++ [q]) _ cms' (e1 ▸ h) h1 h2
    · refine .inr ⟨e, h2, fun hn' => ?_⟩
      have : names key (pre ++ q :: qs) =
          names key pre ++ (key q.commitment, q.point) :: names key qs := by
        simp [names]
      rw [this] at hn'
      exact (List.nodup_append.mp hn').2.2 _ h1 _ (by simp) rfl

end Pass1

end Midfall.Proofs.Grouping
