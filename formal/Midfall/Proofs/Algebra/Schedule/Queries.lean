import Midfall.Proofs.Algebra.Schedule.Walk
import Midfall.Proofs.Lists
import Midfall.Reference.ZeroSafe

/-!
# Midfall.Proofs.Algebra.Schedule.Queries: the opening queries have the key's shape

## Purpose
The multi-open groups the opening queries by commitment and point. This file proves that what the
grouping looks at, the slot of each commitment and the point, is what the key says
(`queryShape`), at the challenge `x` of the run. No value read from the proof enters except `x`.
Algebra layer (docs/SPEC.md §3).

## Main definitions
* `slotOf`: the slot of a commitment, `none` for a linear combination.
* `seen`: slot and point of a query.
* `shapeAt`: the key's queries at a challenge, as the grouping sees them.

## Main statements
* `linearizeVia_queries`: when the verifier's second half builds its list of queries, the list is
  some queries with a slot, followed by the one linearization query, and slot and point of all of
  them are `shapeAt vk F x`; whatever way the partial products of a lookup are computed
  (`Midfall/Reference/ZeroSafe.lean`), so for the Rust verifier too (`linearizeVia_rust`).

## Proof strategy
`collectQueries` is a chain of maps over lists, most of them in the error monad. A successful map
has one result per element, and each result has the slot and the point the element determines
(`mapM_map`), so each block of the list is compared with the matching block of `queryShape`. The
numbers of sets, helpers and trash arguments are those of the evaluations (`AlgebraShape`).

## Assumptions
None.

## References
docs/SPEC.md §2.3; Rust: `proofs/src/plonk/verifier.rs:576-647`,
`proofs/src/plonk/permutation/verifier.rs:144-198`, `proofs/src/plonk/logup/verifier.rs:171-211`.
-/

set_option autoImplicit false

namespace Midfall.Reference.Schedule

open Midfall Midfall.Halo2 Midfall.Lowering
open Midfall.Proofs (bind_ok)

variable {p : ℕ} [Fact (Nat.Prime p)] {G : Type}

/-! ### What the grouping sees -/

/-- The memory slot of a commitment; a linear combination has none. -/
def slotOf {F C : Type} : CommitmentReference F C → Option CommitSlot
  | .onePiece s _ => some s
  | .linear _ _ _ => none

/-- Slot and point of a query. -/
def seen {F C : Type} (q : VerifierQuery F C) : Option CommitSlot × F :=
  (slotOf q.commitment, q.point)

/-- The query shape `s` at the challenge `x`. -/
def shapeAt (vk : VerifyingKey (Fr p) G) (x : Fr p) (s : QueryShape) : Option CommitSlot × Fr p :=
  (s.1, vk.domain.rotateOmega x s.2)

/-- No rotation: the point is the challenge. -/
theorem rotateOmega_cur (d : EvaluationDomain (Fr p)) (x : Fr p) : d.rotateOmega x .cur = x := by
  unfold EvaluationDomain.rotateOmega
  rw [ite_eq_left (by decide)]
  show x * powVartime d.getOmega 0 = x
  simp [powVartime, Nat.toDigits, Nat.toDigitsCore]

/-! ### Lists -/

/-- A successful map in the error monad: if every result has the image `h a`, the images of the
    results are the images of the elements. -/
theorem mapM_map {α β γ : Type} {f : α → Except Fault β} {g : β → γ} {h : α → γ} {l : List α}
    {bs : List β} (hr : l.mapM f = .ok bs) (hf : ∀ a ∈ l, ∀ b, f a = .ok b → g b = h a) :
    bs.map g = l.map h := by
  induction l generalizing bs with
  | nil => rw [List.mapM_nil] at hr; cases hr; rfl
  | cons a l ih =>
      rw [List.mapM_cons] at hr
      cases ha : f a with
      | error e => rw [ha] at hr; cases hr
      | ok b =>
          rw [ha] at hr
          cases hl : l.mapM f with
          | error e => simp only [bind, Except.bind, hl] at hr; cases hr
          | ok bs' =>
              simp only [bind, Except.bind, hl, pure, Except.pure] at hr
              cases hr
              rw [List.map_cons, List.map_cons, hf a List.mem_cons_self b ha,
                ih hl fun a h => hf a (List.mem_cons_of_mem _ h)]

/-- Numbering a list and forgetting the numbers. -/
theorem zip_range_snd {α : Type} (l : List α) : ((List.range l.length).zip l).map Prod.snd = l :=
  List.map_snd_zip (by simp)

/-- A function of the numbers only, over a numbered list. -/
theorem zip_range_num {α β : Type} (l : List α) (h : Nat → β) :
    ((List.range l.length).zip l).map (fun e => h e.1) = (List.range l.length).map h := by
  conv_rhs => rw [← List.map_fst_zip (l₁ := List.range l.length) (l₂ := l) (by simp),
    List.map_map]
  rfl

/-- A function of the elements only, over a numbered list. -/
theorem zip_range_map {α β : Type} (l : List α) (h : α → β) :
    ((List.range l.length).zip l).map (fun e => h e.2) = l.map h := by
  conv_rhs => rw [← zip_range_snd l, List.map_map]
  rfl

/-- The same after a selection that looks at the elements only. -/
theorem zip_range_filter {α β : Type} (l : List α) (c : α → Bool) (h : α → β) :
    (((List.range l.length).zip l).filter fun e => c e.2).map (fun e => h e.2) =
      (l.filter c).map h := by
  conv_rhs => rw [← zip_range_snd l, List.filter_map, List.map_map]
  rfl

/-- Keeping one value for the elements that satisfy a condition. -/
theorem flatten_ite {α β : Type} (l : List α) (c : α → Prop) [DecidablePred c] (h : α → β) :
    (l.map fun a => if c a then [h a] else []).flatten =
      (l.filter fun a => decide (c a)).map h := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      rw [List.map_cons, List.flatten_cons, ih]
      by_cases hc : c a <;> simp [hc]

/-- An array of size one is a singleton. -/
theorem eq_singleton {α : Type} {a : Array α} (h : a.size = 1) : ∃ x, a = #[x] :=
  Array.size_eq_one_iff.mp h

/-- An array whose image is one value is a singleton with that image. -/
theorem eq_singleton_of_map {α β : Type} {a : Array α} {f : α → β} {y : β}
    (h : a.toList.map f = [y]) : ∃ x, a = #[x] ∧ f x = y := by
  obtain ⟨x, rfl⟩ := eq_singleton (a := a) (by simpa using congrArg List.length h)
  exact ⟨x, rfl, by simpa using h⟩

/-! ### The blocks of the query list -/

/-- The queries of the permutation products, for `k` sets of evaluations. -/
theorem permutation_queries {ev : Permutation.Evaluated (Fr p) G} {vk : VerifyingKey (Fr p) G}
    {bf : Nat} {x : Fr p} {qs : Array (VerifierQuery (Fr p) G)}
    (h : ev.queries vk.domain bf x 0 = .ok qs) :
    qs.toList.map seen = (permShape ev.sets.size bf).map (shapeAt vk x) := by
  -- The two maps of the definition, each with `mapM_map`; the images are lists, so the comparison
  -- is after flattening.
  unfold Permutation.Evaluated.queries at h
  obtain ⟨head, hhead, h⟩ := bind_ok h
  obtain ⟨tail, htail, h⟩ := bind_ok h
  cases h
  have h1 := mapM_map (g := List.map seen) (h := fun e : Nat × _ =>
    [(some (CommitSlot.permProduct 0 e.1), x),
      (some (CommitSlot.permProduct 0 e.1), vk.domain.rotateOmega x .next)]) hhead
      fun e _ b hb => by
    obtain ⟨i, set⟩ := e
    obtain ⟨c, _, hb⟩ := bind_ok hb
    obtain ⟨c', _, hb⟩ := bind_ok hb
    cases hb; rfl
  have h2 := mapM_map (g := List.map seen) (h := fun i =>
    [(some (CommitSlot.permProduct 0 i), vk.domain.rotateOmega x
      (.value (Permutation.negI32 (Permutation.asI32 (bf + 1)))))]) htail fun i _ b hb => by
    obtain ⟨set, _, hb⟩ := bind_ok hb
    obtain ⟨c, _, hb⟩ := bind_ok hb
    split at hb
    · cases hb
    · cases hb; simp [seen, slotOf, VerifierQuery.new]
  simp only [permShape, Array.toList_append, List.map_append, List.map_flatten,
    h1, h2, List.map_flatMap, List.map_map]
  congr 1
  · have := zip_range_num ev.sets.toList fun i => [(some (CommitSlot.permProduct 0 i), x),
      (some (CommitSlot.permProduct 0 i), vk.domain.rotateOmega x .next)]
    rw [Array.length_toList] at this
    rw [this, List.flatMap_def]
    simp only [List.map_cons, List.map_nil, shapeAt, rotateOmega_cur]
  · rw [← List.flatMap_def, ← List.map_eq_flatMap]
    rfl

/-- The queries of a lookup with `n` helper commitments and `n` helper evaluations. -/
theorem lookup_queries {ev : Logup.Evaluated (Fr p) G} (vk : VerifyingKey (Fr p) G) (x : Fr p)
    (l : Nat) {n : Nat} (hc : ev.committed.helperPolys.size = n)
    (he : ev.evaluated.helperEvals.size = n) :
    (ev.queries vk.domain x 0 l).toList.map seen = (lookupShape l n).map (shapeAt vk x) := by
  have hz : (ev.committed.helperPolys.toList.zip ev.evaluated.helperEvals.toList).length = n := by
    simp [hc, he]
  unfold Logup.Evaluated.queries lookupShape
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, hc]
  congr 1
  · congr 1
    · simp [seen, slotOf, VerifierQuery.new, shapeAt, rotateOmega_cur]
    · have := zip_range_num (ev.committed.helperPolys.toList.zip ev.evaluated.helperEvals.toList)
        fun j => (some (CommitSlot.lookupHelper 0 l j), x)
      rw [hz] at this
      refine Eq.trans this (List.map_congr_left fun j _ => ?_)
      simp [shapeAt, rotateOmega_cur]
  · simp [seen, slotOf, VerifierQuery.new, shapeAt, rotateOmega_cur]

/-- The queries of all lookups of a proof. -/
theorem lookups_queries {le : Array (Logup.Evaluated (Fr p) G)} (vk : VerifyingKey (Fr p) G)
    (x : Fr p) (hlk : le.toList.map (fun e => (e.committed.helperPolys.size,
      e.evaluated.helperEvals.size)) = (helperCounts vk).map fun n => (n, n)) :
    ((List.zip (List.range le.size) le.toList).flatMap fun e =>
      (e.2.queries vk.domain x 0 e.1).toList).map seen =
      (((List.range vk.cs.lookups.size).zip (helperCounts vk)).flatMap
        fun e => lookupShape e.1 e.2).map (shapeAt vk x) := by
  -- The key's helper counts are the helper sizes of the evaluations, so both sides are maps over
  -- the numbered list of evaluations, compared one by one with `lookup_queries`.
  have hfst : helperCounts vk = le.toList.map fun e => e.committed.helperPolys.size := by
    simpa [Function.comp_def] using (congrArg (List.map Prod.fst) hlk).symm
  have hsame : ∀ e ∈ le.toList, e.evaluated.helperEvals.size = e.committed.helperPolys.size := by
    intro e he
    have : (e.committed.helperPolys.size, e.evaluated.helperEvals.size) ∈
        (helperCounts vk).map fun n => (n, n) := hlk ▸ List.mem_map_of_mem he
    obtain ⟨n, -, hn⟩ := List.mem_map.mp this
    obtain ⟨h1, h2⟩ := Prod.mk.inj hn
    exact h2.symm.trans h1
  have hsize : vk.cs.lookups.size = le.size := by
    simpa [helperCounts] using congrArg List.length hfst
  rw [hfst, hsize, List.zip_map_right, List.flatMap_map, List.map_flatMap, List.map_flatMap]
  refine List.flatMap_congr fun e he => ?_
  exact lookup_queries vk x e.1 rfl (hsame e.2 (List.of_mem_zip he).2)

/-- The queries of the trash arguments of a proof. -/
theorem trash_queries (te : Array (Trash.Evaluated (Fr p) G)) (vk : VerifyingKey (Fr p) G)
    (x : Fr p) :
    ((List.zip (List.range te.size) te.toList).flatMap fun e =>
      (e.2.queries x 0 e.1).toList).map seen =
      ((List.range te.size).map fun i => (some (CommitSlot.trash 0 i), Rotation.cur)).map
        (shapeAt vk x) := by
  have := zip_range_num te.toList fun i => (some (CommitSlot.trash 0 i), x)
  rw [Array.length_toList] at this
  rw [List.map_flatMap, List.map_map]
  simp only [Trash.Evaluated.queries, VerifierQuery.new, List.map_cons, List.map_nil, seen,
    slotOf, ← List.map_eq_flatMap, this]
  exact List.map_congr_left fun i _ => by simp [shapeAt, rotateOmega_cur]

/-- The queries of the permutation polynomials, one evaluation for each. -/
theorem sigma_queries {pc : Permutation.CommonEvaluated (Fr p)} (vk : VerifyingKey (Fr p) G)
    (x : Fr p) (h : pc.permutationEvals.size = vk.permutation.commitments.size) :
    (pc.queries vk.permutation x).toList.map seen =
      ((List.range vk.permutation.commitments.size).map
        fun i => (some (CommitSlot.sigma i), Rotation.cur)).map (shapeAt vk x) := by
  have hz : (vk.permutation.commitments.toList.zip pc.permutationEvals.toList).length =
      vk.permutation.commitments.size := by simp [h]
  have := zip_range_num (vk.permutation.commitments.toList.zip pc.permutationEvals.toList)
    fun i => (some (CommitSlot.sigma i), x)
  unfold Permutation.CommonEvaluated.queries
  simp only [List.map_map]
  rw [hz] at this ⊢
  refine Eq.trans this (List.map_congr_left fun i _ => ?_)
  simp [shapeAt, rotateOmega_cur]

/-- The linearization query is a linear combination, opened at the challenge. -/
theorem linearization_query {es : Array (Option Nat × Fr p)} {vk : VerifyingKey (Fr p) G}
    {x y xn s : Fr p} {limbs : Array G} {q : VerifierQuery (Fr p) G}
    (h : computeLinearizationCommitment es vk x y xn s limbs = .ok q) : seen q = (none, x) := by
  unfold computeLinearizationCommitment at h
  split at h
  · cases h
  obtain ⟨⟨pts, scals, labs, e⟩, -, h⟩ := bind_ok h
  simp only [VerifierQuery.newLinear] at h
  split at h
  · split at h
    · cases h; rfl
    · cases h
  · cases h

/-! ### The whole list -/

/-- **The opening queries of a run have the key's shape.** For evaluations of the sizes the key
    fixes (`AlgebraShape`, one committed instance row and one advice row), if the verifier's
    computation of the queries succeeds, its result is a list of queries whose commitments have a
    slot, then the linearization query, and slots and points are those of `queryShape` at the
    challenge `x`. -/
theorem collectQueries_shape {vk : VerifyingKey (Fr p) G} {F : Features}
    {alg : Verifier.AlgebraRead (Fr p) G} (ha : AlgebraShape vk (committedColumns F) alg)
    {committed advice : Array (Array G)} (hc : committed.size = 1) (hadv : advice.size = 1)
    {lin : VerifierQuery (Fr p) G} (hlin : seen lin = (none, alg.x))
    {qs : Array (VerifierQuery (Fr p) G)}
    (h : Verifier.collectQueries alg.nbCommitted vk alg.x committed advice alg.instanceEvals
      alg.adviceEvals alg.permutationsEvaluated alg.lookupsEvaluated alg.trashcansEvaluated
      alg.fixedEvals alg.permutationsCommon lin = .ok qs) :
    qs.toList.map seen = (queryShape vk F).map (shapeAt vk alg.x) ∧
      ∃ front, qs.toList = front ++ [lin] ∧ ∀ q ∈ front, (slotOf q.commitment).isSome := by
  -- (1) every per-proof vector is a singleton, so the zip has one element
  obtain ⟨ci, rfl⟩ := eq_singleton hc
  obtain ⟨ac, rfl⟩ := eq_singleton hadv
  obtain ⟨ie, hie⟩ := eq_singleton ha.inst
  obtain ⟨ae, hae⟩ := eq_singleton ha.advice
  obtain ⟨pe, hpe, hsets⟩ := eq_singleton_of_map ha.perm
  obtain ⟨le, hle, hlk⟩ := eq_singleton_of_map ha.lookups
  obtain ⟨te, hte, htr⟩ := eq_singleton_of_map ha.trash
  rw [hie, hae, hpe, hle, hte, ha.committed] at h
  unfold Verifier.collectQueries at h
  obtain ⟨perProof, hper, h⟩ := bind_ok h
  obtain ⟨fixed, hfix, h⟩ := bind_ok h
  cases h
  simp only [List.zip_cons_cons, List.zip_nil_right, List.length_cons, List.length_nil,
    zero_add, List.range_one, List.mapM_cons, List.mapM_nil] at hper
  obtain ⟨one, hone, hper⟩ := bind_ok hper
  cases hper
  obtain ⟨adv, hadvq, hone⟩ := bind_ok hone
  obtain ⟨ins, hinsq, hone⟩ := bind_ok hone
  obtain ⟨bf, hbf, hone⟩ := bind_ok hone
  obtain ⟨perm, hperm, hone⟩ := bind_ok hone
  cases hone
  -- (2) slot and point of the five blocks of the proof
  have eadv := mapM_map (g := List.map seen) (h := fun q : Nat × Column × Rotation =>
    [(some (CommitSlot.advice 0 q.2.1.index), vk.domain.rotateOmega alg.x q.2.2)]) hadvq
      fun q _ b hb => by
    obtain ⟨_, _, hb⟩ := bind_ok hb
    obtain ⟨_, _, hb⟩ := bind_ok hb
    cases hb; simp [seen, slotOf, VerifierQuery.new]
  have eins := mapM_map (g := List.map seen) (h := fun q : Nat × Column × Rotation =>
    if q.2.1.index < committedColumns F then
      [(some (CommitSlot.instance_ 0 q.2.1.index), vk.domain.rotateOmega alg.x q.2.2)] else [])
      hinsq fun q _ b hb => by
    split at hb
    · rename_i hq
      obtain ⟨_, _, hb⟩ := bind_ok hb
      obtain ⟨_, _, hb⟩ := bind_ok hb
      cases hb; simp [seen, slotOf, VerifierQuery.new, hq]
    · rename_i hq
      cases hb; simp [hq]
  have eperm := permutation_queries hperm
  have efix := mapM_map (g := seen) (h := fun q : Nat × Column × Rotation =>
    (some (CommitSlot.fixed q.2.1.index), vk.domain.rotateOmega alg.x q.2.2)) hfix
      fun q _ b hb => by
    obtain ⟨_, _, hb⟩ := bind_ok hb
    obtain ⟨_, _, hb⟩ := bind_ok hb
    cases hb; simp [seen, slotOf, VerifierQuery.new]
  have hbl : blinding vk = bf := by simp [blinding, hbf]
  -- (3) the front of the list, block by block
  set front := adv.flatten ++ ins.flatten ++ perm.toList ++
    ((List.zip (List.range le.size) le.toList).flatMap fun e =>
      (e.2.queries vk.domain alg.x 0 e.1).toList) ++
    ((List.zip (List.range te.size) te.toList).flatMap fun e =>
      (e.2.queries alg.x 0 e.1).toList) ++ fixed ++
    (alg.permutationsCommon.queries vk.permutation alg.x).toList with hfront
  obtain ⟨shape, hshape, hsome⟩ : ∃ shape, queryShape vk F = shape ++ [(none, .cur)] ∧
      ∀ s ∈ shape, s.1.isSome := by
    refine ⟨_, rfl, fun s hs => ?_⟩
    simp only [permShape, lookupShape, List.mem_append, List.mem_map, List.mem_flatMap] at hs
    aesop
  have hall : (front ++ [lin]).map seen = (queryShape vk F).map (shapeAt vk alg.x) := by
    unfold queryShape
    rw [List.map_append, hfront]
    simp only [List.map_append, List.map_flatten, eadv, eins, eperm, efix, hsets, hbl,
      lookups_queries vk alg.x hlk, trash_queries te vk alg.x, sigma_queries vk alg.x ha.common]
    have e1 := zip_range_map vk.cs.adviceQueries.toList fun q : Column × Rotation =>
      (some (CommitSlot.advice 0 q.1.index), vk.domain.rotateOmega alg.x q.2)
    have e2 := zip_range_filter vk.cs.instanceQueries.toList
      (fun q : Column × Rotation => decide (q.1.index < committedColumns F)) fun q =>
        (some (CommitSlot.instance_ 0 q.1.index), vk.domain.rotateOmega alg.x q.2)
    have e3 := zip_range_filter vk.cs.fixedQueries.toList
      (fun q : Column × Rotation => !vk.cs.hasSimpleSelectorCol q.1.index) fun q =>
        (some (CommitSlot.fixed q.1.index), vk.domain.rotateOmega alg.x q.2)
    rw [Array.length_toList] at e1 e2 e3
    rw [← List.flatMap_def, ← List.map_eq_flatMap, e1, flatten_ite _
      (fun q : Nat × Column × Rotation => q.2.1.index < committedColumns F)
      (fun q => (some (CommitSlot.instance_ 0 q.2.1.index), vk.domain.rotateOmega alg.x q.2.2)),
      e2, e3, htr]
    simp only [List.map_map, List.map_cons, List.map_nil, hlin, shapeAt, rotateOmega_cur]
    rfl
  have hmap : front.map seen = shape.map (shapeAt vk alg.x) := by
    rw [hshape, List.map_append (l₁ := front), List.map_append (l₁ := shape)] at hall
    exact (List.append_inj' hall rfl).1
  refine ⟨?_, front, ?_, fun q hq => ?_⟩
  · rw [← hall]; simp [hfront]
  · simp [hfront]
  · have : seen q ∈ shape.map (shapeAt vk alg.x) := hmap ▸ List.mem_map_of_mem hq
    obtain ⟨s, hs, e⟩ := List.mem_map.mp this
    have := hsome s hs
    rwa [show s.1 = slotOf q.commitment from congrArg Prod.fst e] at this

/-- **What the multi-open is given**, whatever way the partial products of a lookup are computed.
    For a parsed trace and evaluations of the key's sizes, if `linearizeVia` succeeds, its queries
    have the shape of `queryShape` at the run's challenge, and only the last one, the linearization,
    has no slot.

    * Hypotheses: the sizes that `reads_firstHalf` gives (`TraceShape`, `AlgebraShape`), and one
      row of committed instances, which the contract's shape has. None on `chunkPartials`: the
      identities' values enter the last query only, as values.
    * Not claimed: anything about the values of commitments and evaluations.
    * Used by `Opening.lean`, for the number of point sets, and by `linearizeVia_cases`
      (`Stages/QuotientV/Linearize.lean`). -/
theorem linearizeVia_queries {chunkPartials : ChunkPartials p} {vk : VerifyingKey (Fr p) G}
    {F : Features} {tr : VerifierTrace (Fr p) G} (ht : TraceShape vk tr)
    {alg : Verifier.AlgebraRead (Fr p) G} (ha : AlgebraShape vk (committedColumns F) alg)
    {committed : Array (Array G)} (hc : committed.size = 1)
    {delta y beta gamma theta trash : Fr p} {chal : Array (Fr p)}
    {qs : Array (VerifierQuery (Fr p) G)}
    (h : linearizeVia chunkPartials delta vk tr.adviceCommitments committed y beta gamma theta trash
      chal alg = .ok qs) :
    qs.toList.map seen = (queryShape vk F).map (shapeAt vk alg.x) ∧
      ∃ front lin, qs.toList = front ++ [lin] ∧ ∀ q ∈ front, (slotOf q.commitment).isSome := by
  unfold linearizeVia at h
  obtain ⟨es, -, h⟩ := bind_ok h
  obtain ⟨lin, hlin, h⟩ := bind_ok h
  obtain ⟨h1, front, h2, h3⟩ :=
    collectQueries_shape ha hc ht.advice (linearization_query hlin) h
  exact ⟨h1, front, lin, h2, h3⟩

end Midfall.Reference.Schedule
