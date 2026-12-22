import Midfall.Proofs.Algebra.Stages.QuotientV.Shapes
import Midfall.Proofs.Algebra.Stages.TranscriptVQueries

/-!
# Midfall.Proofs.Algebra.Stages.QuotientV.Collect: the opening queries, with their values

## Purpose
After the linearization the Reference verifier lists all opening queries
(`plonk/verifier.rs:580-647`): for each a commitment, a point and the claimed evaluation. The
library knows the commitments' names and the points of a list that exists (`linearize_queries`).
This file proves that the list exists, and what the evaluations and the commitments of its queries
are: those that the plan's list of queries names. Layer: algebra (SPEC §10), part 2, group V5 of
docs/STAGES.md.

## Main definitions
* `queryVal`: the values of a query, its evaluation and the group value of its commitment.
* `nameVal`: the values that the plan gives to an entry of the key's list of queries.
* `proofShape`: the part of the key's list that belongs to the proof, not to the key.

## Main statements
* `perm_values`, `lookup_values`, `sigma_values`: the queries of one block have the plan's values.
* `queryShape_split`: the key's list of queries in the order of the Reference's code.
* `collect_values`: all loops of `collectQueries` succeed, with the plan's values.
* `collect_ok`: **the other queries exist and have the plan's values.**

## Proof strategy
The same walk as `collectQueries_shape` (`Schedule/Queries.lean`), but forwards: there the result is
given and its parts are derived, here each step is shown to succeed. `bind_image` goes over one step
of the computation and keeps a fact about its result; `mapM_image` does the same for a loop. The
fact is always the list of values. Every read of an array is in range because the array was built
from the same count that the loop runs over (`mem_zip_range`), or by a check of the planner
(`QueryKey`).

The rotation of the last usable row goes through a cast to 32 bits in Rust; `lastRow_int` says that
the cast changes nothing.

## Assumptions
None beside the setting `QRef`.

## Not covered
The points and the names of the queries (`linearize_queries`); their labels, which no later value
depends on; the values of the linearization's own query (`QuotientV/Linear.lean`).

## References
Rust: `proofs/src/plonk/verifier.rs:576-647`, `plonk/permutation/verifier.rs:144-198`,
`plonk/logup/verifier.rs:171-211`, `plonk/trash/verifier.rs:65-74`. Reference:
`Midfall/Reference/Exec/Verifier.lean` (`collectQueries`).
-/

set_option autoImplicit false
namespace Midfall.Proofs.Algebra.Stages
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Reference.Schedule (QueryShape permShape lookupShape)
open Midfall.Gen (Plan ProtocolPlan QuotientBlock)
open Midfall.Reference.Schedule (zip_range_num zip_range_map zip_range_filter flatten_ite)

/-! ### Steps that succeed -/

/-- **A loop whose steps all succeed**, with a fact about the image of each result.

    In words: if for every element `a` the step succeeds, and the image under `g` of its result is
    `h a`, then the loop succeeds, and the image of the list of results is the list of the `h a`.
    `g` is `queryVal` in all uses: the results are queries, and only their values are compared. -/
theorem mapM_image {α β γ : Type} {f : α → Except Fault β} {g : β → γ} {h : α → γ} :
    ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = .ok b ∧ g b = h a) →
      ∃ bs, l.mapM f = .ok bs ∧ bs.map g = l.map h
  | [], _ => ⟨[], rfl, rfl⟩
  | a :: l, H => by
      obtain ⟨⟨b, h1, h2⟩, H⟩ := List.forall_mem_cons.1 H
      obtain ⟨bs, h3, h4⟩ := mapM_image H
      exact ⟨b :: bs, by rw [List.mapM_cons, h1, h3]; rfl, by simp [h2, h4]⟩

/-- **One step after another**: if the first step succeeds with a result that satisfies `R`, and
    from every such result the rest succeeds with `T`, then the whole succeeds with `T`. With this
    lemma a proof goes through a `do` block from its first line to its last. -/
theorem bind_image {α β : Type} {m : Except Fault α} {k : α → Except Fault β} {R : α → Prop}
    {T : β → Prop} (h1 : ∃ a, m = .ok a ∧ R a) (h2 : ∀ a, R a → ∃ b, k a = .ok b ∧ T b) :
    ∃ b, m >>= k = .ok b ∧ T b := by
  obtain ⟨a, rfl, h⟩ := h1
  exact h2 a h

/-- **A loop over a list with one element** is its one step. The Reference loops over the proofs of
    a batch, and the contract verifies one proof. -/
theorem mapM_single {α β : Type} {f : α → Except Fault β} {a : α} {T : β → Prop}
    (h : ∃ b, f a = .ok b ∧ T b) : ∃ l, [a].mapM f = .ok l ∧ ∃ b, l = [b] ∧ T b := by
  obtain ⟨b, h1, h2⟩ := h
  exact ⟨[b], by rw [List.mapM_cons, h1]; rfl, b, rfl, h2⟩

/-- An element of a numbered list is at its number. The loops of `collectQueries` number the queries
    of the key, and read the evaluations at these numbers. -/
theorem mem_zip_range {α : Type} {l : List α} {e : Nat × α}
    (h : e ∈ (List.range l.length).zip l) : l[e.1]? = some e.2 := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  have : i < l.length := by simpa using hi
  simp [this]

/-- The image of an entry is at its number in the image: the evaluations are the image of the
    queries (`algebraOf`), so the read at a query's number is in range and gives its evaluation. -/
theorem getElem?_image {α β : Type} {l : List α} {i : Nat} {a : α} (h : l[i]? = some a)
    (f : α → β) : (l.map f).toArray[i]? = some (f a) := by
  rw [List.getElem?_toArray, List.getElem?_map, h]
  rfl

/-- Reading an entry that exists succeeds; `s` names the line of the Rust source where the read
    would panic otherwise. -/
theorem atIndex_ok {α : Type} {xs : Array α} {i : Nat} {x : α} (h : xs[i]? = some x)
    (s : String) : Permutation.atIndex xs i s = .ok x := by simp [Permutation.atIndex, h]

section
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
  (p : Plan) (vk : VerifyingKey (Fr r) G) (rd : Reads (Fr r) G) (q : Quot (Fr r))
  (lin : Fr r × Fr r)

/-! ### The blocks of the list -/

/-- **The values of a query**: its evaluation, and the group value of its commitment (`none` if a
    linear combination has lists of different lengths). These are the two parts of `QueriesMatch`
    that `linearize_queries` does not say. -/
def queryVal (v : VerifierQuery (Fr r) G) : Fr r × Option G := (v.eval, refValue v.commitment)

/-- **The values that the plan gives to an entry** of the key's list of queries (`queryShape`): the
    evaluation that the contract reads for it (`evalT`), and the point that it reads for its
    commitment (`comT`). `q` and `lin` are the values of the linearized polynomial, which only the
    last entry uses. -/
def nameVal (s : QueryShape) : Fr r × Option G :=
  (evalT p rd q s.1 s.2.int, some (comT p vk rd q lin s.1))

/-- **The queries of the permutation products have the plan's values**
    (`plonk/permutation/verifier.rs:144-182`).

    In words: let `b` be the number of blinding factors, small enough for the cast to 32 bits
    (`hb`), and let the plan's last rotation be `b + 1` (`hr`). Then the Reference's function
    succeeds: for each product a query at `x` and one at `ωx`, then for all products but the last,
    from the last to the first, a query at the last usable row. Their values are the plan's.

    The third evaluation exists for all products but the last (`permEvalsOf`), and the loop leaves
    out exactly that one. Used by `collect_values`. -/
theorem perm_values {b : Nat} (hb : b ≤ 2147483647) (hr : p.protocol.rotationLast = b + 1)
    (x : Fr r) :
    ∃ qs, Permutation.Evaluated.queries ⟨permComsOf p.protocol rd,
        ((List.range p.protocol.permSets).map (permEvalsOf p.protocol rd)).toArray⟩ vk.domain b x 0
          = .ok qs ∧
      qs.toList.map queryVal =
        (permShape p.protocol.permSets b).map (nameVal p vk rd q lin) := by
  have hc : ∀ i < p.protocol.permSets,
      (permComsOf p.protocol rd).permutationProductCommitments[i]? =
        some (rd.ptNamed p.protocol (.com (.permProduct 0 i))) := by
    intro i hi
    simp [permComsOf, hi]
  have hs : ∀ i < p.protocol.permSets, ((List.range p.protocol.permSets).map
      (permEvalsOf p.protocol rd)).toArray[i]? = some (permEvalsOf p.protocol rd i) := by
    intro i hi
    simp [hi]
  set sets := ((List.range p.protocol.permSets).map (permEvalsOf p.protocol rd)).toArray with hS
  have hz : sets.size = p.protocol.permSets := by simp [hS]
  unfold Permutation.Evaluated.queries
  refine bind_image (mapM_image (g := List.map queryVal) (h := fun e =>
    [nameVal p vk rd q lin (some (.permProduct 0 e.1), .cur),
      nameVal p vk rd q lin (some (.permProduct 0 e.1), .next)]) fun e he => ?_) fun head h1 => ?_
  · have h := mem_zip_range (l := sets.toList) (by simpa using he)
    have hi : e.1 < p.protocol.permSets := by
      rw [← hz, ← Array.length_toList]; exact (List.getElem?_eq_some_iff.1 h).1
    have h' : e.2 = permEvalsOf p.protocol rd e.1 := by
      have := hs e.1 hi
      rw [Array.getElem?_toList, this] at h
      exact (Option.some.inj h).symm
    refine ⟨_, by simp only [atIndex_ok (hc e.1 hi)]; rfl, ?_⟩
    rw [h']
    rfl
  refine bind_image (mapM_image (g := List.map queryVal) (h := fun i =>
    [nameVal p vk rd q lin (some (.permProduct 0 i),
      .value (Permutation.negI32 (Permutation.asI32 (b + 1))))]) fun i hi => ?_) fun tail h2 => ?_
  · -- the product before the last one has the third evaluation
    have hi' : i + 1 < p.protocol.permSets := by
      rw [hz] at hi
      cases hn : p.protocol.permSets with
      | zero => simp [hn] at hi
      | succ n =>
        rw [hn, List.range_succ] at hi
        simp at hi
        omega
    have e : (permEvalsOf p.protocol rd i).permutationProductLastEval =
        some (rd.evalNamed p.protocol (.permProduct 0 i) (-(p.protocol.rotationLast : Int))) :=
      ite_eq_left hi'
    refine ⟨_, by
      simp only [atIndex_ok (hc i (by omega)), atIndex_ok (hs i (by omega))]
      dsimp only [bind, Except.bind]
      rw [e]
      rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, nameVal, Rotation.int, lastRow_int hb, hr]
    rfl
  · refine ⟨_, rfl, ?_⟩
    have := zip_range_num sets.toList fun i =>
      [nameVal p vk rd q lin (some (.permProduct 0 i), .cur),
        nameVal p vk rd q lin (some (.permProduct 0 i), .next)]
    rw [Array.length_toList, hz] at this
    simp only [permShape, Array.toList_append, List.map_append, List.map_flatten, h1, h2, hz,
      List.map_map, List.flatMap_def]
    rw [this, ← List.flatMap_def (f := fun i => [_]), ← List.map_eq_flatMap]
    rfl

/-- **The queries of lookup `l` with `n` helpers have the plan's values**
    (`plonk/logup/verifier.rs:171-211`): the multiplicities, each helper, the running sum at `x` and
    at `ωx`. Rust pairs the helpers' commitments with their evaluations; there are `n` of both. Used
    by `collect_values`. -/
theorem lookup_values (x : Fr r) (l n : Nat) :
    ((⟨lookupComsOf p.protocol rd l n, lookupEvalsOf p.protocol rd l n⟩ :
        Logup.Evaluated (Fr r) G).queries vk.domain x 0 l).toList.map queryVal =
      (lookupShape l n).map (nameVal p vk rd q lin) := by
  unfold Logup.Evaluated.queries lookupShape
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 1
  congr 1
  refine List.ext_getElem (by simp [lookupComsOf, lookupEvalsOf]) fun i h1 h2 => ?_
  simp [lookupComsOf, lookupEvalsOf, queryVal, nameVal, VerifierQuery.new, refValue, evalT, comT,
    Rotation.int]

/-- **The queries of the permutation polynomials have the plan's values**
    (`plonk/permutation/verifier.rs:185-198`). The hypothesis: the plan reads one evaluation for
    each commitment of the key; Rust would drop queries without a word if there were fewer. Used by
    `collect_values`. -/
theorem sigma_values (x : Fr r) (h : p.protocol.permColumns = vk.permutation.commitments.size) :
    ((⟨((List.range p.protocol.permColumns).map fun i =>
        rd.evalNamed p.protocol (.sigma i) 0).toArray⟩ :
        Permutation.CommonEvaluated (Fr r)).queries vk.permutation x).toList.map queryVal =
      (List.range vk.permutation.commitments.size).map
        fun i => nameVal p vk rd q lin (some (.sigma i), .cur) := by
  unfold Permutation.CommonEvaluated.queries
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  have hi : i < vk.permutation.commitments.size := by simpa using h2
  simp [queryVal, nameVal, VerifierQuery.new, refValue, evalT, comT, Rotation.int, hi]

/-! ### The whole list -/

/-- **The queries of one proof**, as slots and rotations: the part of `queryShape` that
    `collectQueries` makes in its loop over the proofs (`plonk/verifier.rs:600-626`), with the sizes
    of the plan. -/
def proofShape {G : Type} (vk : VerifyingKey (Fr r) G) (P : ProtocolPlan) (b : Nat) :
    List QueryShape :=
  vk.cs.adviceQueries.toList.map (fun q => (some (.advice 0 q.1.index), q.2)) ++
    (vk.cs.instanceQueries.toList.filter fun q => decide (q.1.index < 1)).map
      (fun q => (some (.instance_ 0 q.1.index), q.2)) ++
    permShape P.permSets b ++
    ((List.range P.helpers.length).zip P.helpers).flatMap (fun e => lookupShape e.1 e.2) ++
    (List.range P.trash).map fun i => (some (.trash 0 i), .cur)

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
/-- **The key's list of queries in the order of the Reference's code**: the block of the proof, the
    fixed queries that are not of a simple selector, the permutation polynomials, the linearization.

    In words: for the plan of the key (`hP`), with one committed row of instances (`hF`) and `b`
    blinding factors (`hb`), `queryShape` is `proofShape` followed by the three blocks of the key.
    Only counts are compared. Used by `collect_values`. -/
theorem queryShape_split {p : Plan} {vk : VerifyingKey (Fr r) G} {F : Features} {b : Nat}
    (hP : p.protocol = ProtocolPlan.ofKey vk F) (hF : Schedule.committedColumns F = 1)
    (hb : vk.cs.blindingFactors = .ok b) :
    Schedule.queryShape vk F = proofShape vk p.protocol b ++
      (vk.cs.fixedQueries.toList.filter fun q => !vk.cs.hasSimpleSelectorCol q.1.index).map
        (fun q => (some (.fixed q.1.index), q.2)) ++
      (List.range vk.permutation.commitments.size).map (fun i => (some (.sigma i), .cur)) ++
      [(none, .cur)] := by
  have h1 : Schedule.blinding vk = b := by simp [Schedule.blinding, hb]
  have h2 : p.protocol.helpers = Schedule.helperCounts vk := by rw [hP]; rfl
  have h3 : p.protocol.trash = vk.cs.trashcans.size := by rw [hP]; rfl
  have h4 : p.protocol.permSets = Schedule.permSets vk := by rw [hP]; rfl
  have h5 : (Schedule.helperCounts vk).length = vk.cs.lookups.size := by
    simp [Schedule.helperCounts]
  unfold Schedule.queryShape proofShape
  rw [h1, h2, h3, h4, h5, hF]

/-- **The loops of `collectQueries`**: each block succeeds, and its queries have the plan's
    values.

    In words: call `collectQueries` on the records that are made from the reads. It succeeds, and
    its result is a list `front` followed by the linearization's query `lc`. The values of `front`,
    followed by those of the last entry, are the plan's values of the key's list `queryShape`.

    Hypotheses: the plan is the key's (`hP`), one row of instances is committed (`hF`), the number
    of blinding factors exists and fits (`hb`, `hb'`), queries are of existing columns (`hadv`,
    `hfix`), one commitment for each permutation column (`hsig`). For a planned key `collect_ok`
    proves all of them.

    Strategy: (1) the block of the proof: advice, instance, permutation, lookups, trash; (2) the
    fixed queries that are not of a simple selector; (3) the permutation polynomials; then the
    blocks are put together in the order of `queryShape` (`queryShape_split`). -/
theorem collect_values {inst : Array (Fr r)} {F : Features} {b : Nat}
    (hP : p.protocol = ProtocolPlan.ofKey vk F) (hF : Schedule.committedColumns F = 1)
    (hb : vk.cs.blindingFactors = .ok b) (hb' : b ≤ 2147483647)
    (hadv : ∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns)
    (hfix : ∀ e ∈ vk.cs.fixedQueries, e.1.index < vk.fixedCommitments.size)
    (hsig : vk.permutation.commitments.size = vk.cs.permutation.columns.size)
    (lc : VerifierQuery (Fr r) G) :
    ∃ qs, Verifier.collectQueries 1 vk rd.x solCommitted
        (traceOf p.protocol vk rd).adviceCommitments
        (algebraOf p.protocol vk inst rd).instanceEvals
        (algebraOf p.protocol vk inst rd).adviceEvals
        (algebraOf p.protocol vk inst rd).permutationsEvaluated
        (algebraOf p.protocol vk inst rd).lookupsEvaluated
        (algebraOf p.protocol vk inst rd).trashcansEvaluated
        (algebraOf p.protocol vk inst rd).fixedEvals
        (algebraOf p.protocol vk inst rd).permutationsCommon lc = .ok qs ∧
      ∃ front, qs = (front ++ [lc]).toArray ∧
        front.map queryVal ++ [nameVal p vk rd q lin (none, .cur)] =
          (Schedule.queryShape vk F).map (nameVal p vk rd q lin) := by
  have hbl : Schedule.blinding vk = b := by simp [Schedule.blinding, hb]
  have hr : p.protocol.rotationLast = b + 1 := by rw [hP, ← hbl]; rfl
  unfold Verifier.collectQueries
  dsimp only [traceOf, algebraOf]
  refine bind_image (mapM_single (T := fun one : List (VerifierQuery (Fr r) G) =>
    one.map queryVal = (proofShape vk p.protocol b).map (nameVal p vk rd q lin)) ?_) ?_
  · -- (1) the block of the proof
    dsimp only
    refine bind_image (mapM_image (g := List.map queryVal) (h := fun e : Nat × Column × Rotation =>
      [nameVal p vk rd q lin (some (.advice 0 e.2.1.index), e.2.2)]) fun e he => ?_)
      fun adv h1 => ?_
    · have h := mem_zip_range (l := vk.cs.adviceQueries.toList) (by simpa using he)
      have hc := hadv _ (Array.mem_def.2 (List.mem_of_getElem? h))
      refine ⟨_, by
        rw [atIndex_ok (x := rd.ptNamed p.protocol (.com (.advice 0 e.2.1.index))) (by simp [hc]),
          atIndex_ok (getElem?_image h _)]
        rfl, rfl⟩
    refine bind_image (mapM_image (g := List.map queryVal) (h := fun e : Nat × Column × Rotation =>
      if e.2.1.index < 1 then
        [nameVal p vk rd q lin (some (.instance_ 0 e.2.1.index), e.2.2)] else []) fun e he => ?_)
      fun ins h2 => ?_
    · have h := mem_zip_range (l := vk.cs.instanceQueries.toList) (by simpa using he)
      by_cases hc : e.2.1.index < 1
      · refine ⟨_, by
          rw [ite_eq_left hc, atIndex_ok (x := (1 : G)) (by
            simp [Nat.lt_one_iff.1 hc]), atIndex_ok (getElem?_image h _)]
          rfl, ?_⟩
        rw [ite_eq_left hc]
        simp only [List.map_cons, List.map_nil, queryVal, VerifierQuery.new, hc, ite_true]
        rfl
      · exact ⟨[], by rw [ite_eq_right hc]; rfl, by rw [ite_eq_right hc]; rfl⟩
    rw [hb]
    refine bind_image (R := fun a => a = b) ⟨b, rfl, rfl⟩ ?_
    rintro _ rfl
    refine bind_image (perm_values p vk rd q lin hb' hr rd.x) fun perm h3 => ?_
    refine ⟨_, rfl, ?_⟩
    have e1 := zip_range_map vk.cs.adviceQueries.toList fun e : Column × Rotation =>
      nameVal p vk rd q lin (some (.advice 0 e.1.index), e.2)
    have e2 := zip_range_filter vk.cs.instanceQueries.toList
      (fun e : Column × Rotation => decide (e.1.index < 1)) fun e =>
        nameVal p vk rd q lin (some (.instance_ 0 e.1.index), e.2)
    rw [Array.length_toList] at e1 e2
    unfold proofShape
    simp only [List.map_append, List.map_flatten, h1, h2, h3, List.map_flatMap, List.map_map]
    rw [← List.flatMap_def, ← List.map_eq_flatMap, e1, flatten_ite _
      (fun e : Nat × Column × Rotation => e.2.1.index < 1)
      (fun e => nameVal p vk rd q lin (some (.instance_ 0 e.2.1.index), e.2.2)), e2]
    congr 1
    · congr 1
      rw [List.flatMap_def, List.flatMap_def]
      refine congrArg List.flatten (List.ext_getElem (by simp) fun i i1 i2 => ?_)
      simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.getElem_mapIdx]
      exact lookup_values p vk rd q lin rd.x i _
    · conv_rhs => rw [List.map_eq_flatMap, List.flatMap_def]
      rw [List.flatMap_def]
      refine congrArg List.flatten (List.ext_getElem (by simp) fun i i1 i2 => ?_)
      simp [Trash.Evaluated.queries, queryVal, nameVal, VerifierQuery.new, refValue, evalT, comT,
        Rotation.int]
  · -- (2) the fixed queries
    rintro _ ⟨one, rfl, hone⟩
    refine bind_image (mapM_image (g := queryVal) (h := fun e : Nat × Column × Rotation =>
      nameVal p vk rd q lin (some (.fixed e.2.1.index), e.2.2)) fun e he => ?_) fun fixed h1 => ?_
    · obtain ⟨he, hs⟩ := List.mem_filter.1 he
      have h := mem_zip_range (l := vk.cs.fixedQueries.toList) (by simpa using he)
      have hc := hfix _ (Array.mem_def.2 (List.mem_of_getElem? h))
      have hs : vk.cs.hasSimpleSelectorCol e.2.1.index = false := by simpa using hs
      refine ⟨_, by
        rw [atIndex_ok (Array.getElem?_eq_getElem hc), atIndex_ok (getElem?_image h _)]
        rfl, ?_⟩
      simp [queryVal, VerifierQuery.new, hs, nameVal, refValue, evalT, comT, hc]
    · -- (3) all blocks in the order of the key's list
      refine ⟨_, rfl, _, rfl, ?_⟩
      have e3 := zip_range_filter vk.cs.fixedQueries.toList
        (fun e : Column × Rotation => !vk.cs.hasSimpleSelectorCol e.1.index) fun e =>
          nameVal p vk rd q lin (some (.fixed e.1.index), e.2)
      rw [Array.length_toList] at e3
      have e4 : p.protocol.permColumns = vk.permutation.commitments.size := by
        rw [hP, hsig]; rfl
      rw [queryShape_split hP hF hb]
      simp only [List.map_append, List.flatten_cons, List.flatten_nil, List.append_nil, hone, h1,
        e3, sigma_values p vk rd q lin rd.x e4, List.map_map]
      rfl
end

/-! ### For a planned key -/

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv r G₁ G₂ Gₜ} {H : Hash} {F : Features} {p : Plan}
  {vk : VerifyingKey (Fr r) G₁} {Q : QuotientBlock} {D : QSteps} {inst : Array (Fr r)}
  {rd : Reads (Fr r) G₁} {lg : Lagr (Fr r)} {tr : VerifierTrace (Fr r) G₁}
  {alg : Verifier.AlgebraRead (Fr r) G₁} {t₁ : Transcript}

/-- **The other queries exist and have the plan's values.**

    In words, for a planned key and a run whose first half agrees with the reads (`QRef`): with any
    query `lc` in the place of the linearization's, `collectQueries` succeeds, and its list `qs` is
    a list `front` followed by `lc`. The plan's list ends with its entry for the linearization,
    `(none, 0)`. The queries of `front` claim the evaluations, and have the commitments, that the
    contract reads for the other entries, in the same order.

    `q` and `lin` occur in the statement only because `evalT` and `comT` take them; the entries of
    `front` do not use them.

    Not said: the points of the queries and the names of their commitments, which
    `linearize_queries` has. Used by `linearize_cases` (`QuotientV/Linearize.lean`). -/
theorem collect_ok
    (S : QRef E H F p vk Q D inst rd lg tr alg t₁)
    (lc : VerifierQuery (Fr r) G₁) (q : Quot (Fr r)) (lin : Fr r × Fr r) :
    ∃ qs front, Verifier.collectQueries alg.nbCommitted vk alg.x
        (committedInstances := solCommitted) (adviceCommitments := tr.adviceCommitments)
        (instanceEvals := alg.instanceEvals) (adviceEvals := alg.adviceEvals)
        (permutationsEvaluated := alg.permutationsEvaluated)
        (lookupsEvaluated := alg.lookupsEvaluated) (trashcansEvaluated := alg.trashcansEvaluated)
        (fixedEvals := alg.fixedEvals) (permutationsCommon := alg.permutationsCommon)
        (linCom := lc) = .ok qs ∧ qs.toList = front ++ [lc] ∧
      p.protocol.queries = p.protocol.queries.dropLast ++ [(none, 0)] ∧
      front.map (·.eval) = p.protocol.queries.dropLast.map (fun s => evalT p rd q s.1 s.2) ∧
      front.map (fun v => refValue v.commitment) =
        p.protocol.queries.dropLast.map fun s => some (comT p vk rd q lin s.1) := by
  have K := S.queryKey
  obtain ⟨b, hb⟩ := K.blinding
  have hF : Schedule.committedColumns F = 1 := by
    unfold Schedule.committedColumns; rw [S.key.committed]; rfl
  obtain ⟨_, h1, front, rfl, h2⟩ := collect_values p vk rd q lin (inst := inst) S.key.plan hF hb
    (blinding_bounds hb).2 K.adviceQueries (fun e he => K.fixed ▸ K.fixedQueries e he)
    S.key.counts.2.1 lc
  obtain ⟨shape, hs⟩ : ∃ shape, Schedule.queryShape vk F = shape ++ [(none, .cur)] := ⟨_, rfl⟩
  have hq : p.protocol.queries = shape.map (fun s => (s.1, s.2.int)) ++ [(none, 0)] := by
    rw [S.key.plan]
    change (Schedule.queryShape vk F).map _ = _
    rw [hs, List.map_append]
    rfl
  have hd : p.protocol.queries.dropLast = shape.map fun s => (s.1, s.2.int) := by
    rw [hq, List.dropLast_concat]
  rw [hs, List.map_append] at h2
  have h3 := (List.append_inj' h2 rfl).1
  rw [S.first.trace, S.first.algebra]
  refine ⟨_, front, h1, rfl, by rw [hd]; exact hq, ?_, ?_⟩
  · have := congrArg (List.map Prod.fst) h3
    simpa [hd, queryVal, nameVal, Function.comp_def] using this
  · have := congrArg (List.map Prod.snd) h3
    simpa [hd, queryVal, nameVal, Function.comp_def] using this
end
end Midfall.Proofs.Algebra.Stages
