import Midfall.Proofs.Grouping.Sets
import Midfall.Proofs.Coverage.Sections.PointSets
import Midfall.Proofs.Coverage.Sections.OfBuild

/-!
# Midfall.Proofs.Coverage.Sections.PlanOk: the planner refuses no supported key, before the quotient

## Purpose
Tasks P1 to P4 of `docs/COVERAGE.md`. `Plan.of` reads the lists off a key and refuses a key that
does not fit. This file proves, refusal by refusal, that the conditions of `Supported` exclude it.
The two conditions on the opening argument are the plain ones of `Midfall.Spec.Supported`
(`OpeningFits`, `AdviceOpened`); the planner's own tests are on its point sets, and the file shows
that the plain ones imply them. Layer: coverage (SPEC §3, §11), half C1.

## Main definitions
* `listsOf I`: the lists read off the key, with no refusal.

## Main statements
* `checkInput_ok`, `checkCounts_ok`: no refusal of the input, none of the counts.
* `rotationsDiffer_iff`, `permQueried_iff`: the planner's tests of the rotations and of the
  permutation columns are `RotationsApart` and `PermutationRead`, **equivalences**.
* `protocol_ok`: **`ProtocolPlan.of` returns the lists.**
* `openingSets_ok`: **the opening's planner refuses nothing** (`duplicateQuery`, `pointSetsFixed`,
  `window`, `uncoveredPoint`), and there are at most eight point sets. The plain conditions
  `OpeningFits` and `AdviceOpened` imply the planner's tests; the converse is not claimed.
* `plan_ok`: **`Plan.of` returns a plan**, for any sizes of the quotient; `accTail_zero`: it has no
  scalar for a fixed base.
* `planSets_spec`: what the point sets of the planner are.

## Proof strategy
The refusals are tests in a row, so each hypothesis removes one. For the opening, `pointSets_spec`
says what the point sets are; then the sizes of the tables are cardinalities of the sets in
`Plain`, and every commitment of the proof is found in the point set of its polynomial.

## Assumptions
None.

## Not covered
The refusals of the quotient's compiler and of the key contract (`QuotientPlan.lean`).

## References
`Midfall/Gen/Plan/Protocol.lean`, `Midfall/Gen/Plan/Opening.lean`, `Midfall/Gen/Plan/Blocks.lean`;
`docs/COVERAGE.md` §3, §6.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Halo2 Midfall.Reference Midfall.Reference.Schedule Midfall.Gen Midfall.Spec

/-! ### The lists and the rotations -/

/-- The lists read off the key of an input (a function of the key and the options, no refusal). -/
abbrev listsOf (I : GenInput) : ProtocolPlan := ProtocolPlan.ofKey I.vk (Features.of I.render)

/-- The queries in the lists are the opening queries of `Plain`. -/
theorem listsOf_queries (I : GenInput) : (listsOf I).queries = openingQueries I := rfl

/-- Removing repetitions leaves none. By induction on a bound for the length, because the recursion
    is on a filtered list. -/
theorem eraseDups_nodup : ∀ (n : Nat) (l : List Int), l.length ≤ n → l.eraseDups.Nodup
  | 0, l, h => by
      have : l = [] := List.length_eq_zero_iff.1 (by omega)
      subst this; simp
  | n + 1, [], _ => by simp
  | n + 1, a :: l, h => by
      rw [List.eraseDups_cons]
      refine List.nodup_cons.2 ⟨by simp [List.mem_eraseDups], ?_⟩
      refine eraseDups_nodup n _ ?_
      have := List.length_filter_le (fun b => !b == a) l
      simp only [List.length_cons] at h; omega

/-- No rotation twice. -/
theorem rotations_nodup (P : ProtocolPlan) : P.rotations.Nodup := eraseDups_nodup _ _ le_rfl

/-- **The planner's test of the rotations is the plain condition**, in both directions. -/
theorem rotationsDiffer_iff {P : ProtocolPlan} :
    rotationsDiffer P = true ↔ RotationsApart P.k P.queries := by
  have hn := rotations_nodup P
  have hz : (0 : Int) < 2 ^ P.k := by positivity
  simp only [rotationsDiffer, decide_eq_true_eq, RotationsApart]
  rw [List.nodup_map_iff_inj_on hn]
  have h1 : ∀ a b : Int, a % 2 ^ P.k = b % 2 ^ P.k ↔ (2 ^ P.k : Int) ∣ a - b := fun a b => by
    rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, Int.dvd_iff_emod_eq_zero]
  constructor
  · intro h a ha b hb hd
    exact h _ (mem_rotations.2 ⟨a, ha, rfl⟩) _ (mem_rotations.2 ⟨b, hb, rfl⟩) ((h1 _ _).2 hd)
  · intro h a ha b hb he
    obtain ⟨q, hq, rfl⟩ := mem_rotations.1 ha
    obtain ⟨q', hq', rfl⟩ := mem_rotations.1 hb
    exact h q hq q' hq' ((h1 _ _).1 he)

/-! ### The opening argument -/

/-- **The planner's point sets for a key** are those of its opening queries, and exist if no query
    occurs twice (`pointSets_spec` for the key's own queries). -/
theorem planSets_spec {I : GenInput} (hd : domainOk I.vk.domain = true)
    (hr : RotationsApart I.vk.domain.k (openingQueries I)) :
    (∀ sets, pointSets I.vk (listsOf I).rotations (queryShape I.vk (Features.of I.render)) =
      .ok sets → SetsOf (openingQueries I) sets) ∧
    ((openingQueries I).Nodup → ∃ sets, pointSets I.vk (listsOf I).rotations
      (queryShape I.vk (Features.of I.render)) = .ok sets) := by
  refine pointSets_spec I.vk _ _ (fun r => ?_) fun a ha b hb he => ?_
  · rw [mem_rotations, listsOf_queries]
    simp [openingQueries]
  · exact hr (a.1, a.2.int) (List.mem_map_of_mem (f := fun q => (q.1, q.2.int)) ha)
      (b.1, b.2.int) (List.mem_map_of_mem (f := fun q => (q.1, q.2.int)) hb) (rotate_inj hd he)

/-- **No refusal `window`**: the three tables have room. -/
theorem window_ok {P : ProtocolPlan} {sets : List PointSet} (h : SetsOf P.queries sets)
    (hf : OpeningFits P.queries) :
    (windowNeeds P sets).find? (fun n => decide (windowRoom n.1 < n.2)) = none := by
  rw [List.find?_eq_none]
  intro n hn
  simp only [windowNeeds, List.mem_cons, List.not_mem_nil, or_false] at hn
  rw [decide_eq_true_eq, Nat.not_lt]
  rcases hn with rfl | rfl | rfl
  · show P.rotations.length ≤ 28
    have hr : P.rotations.toFinset = (P.queries.map (·.2)).toFinset := by
      ext r; rw [List.mem_toFinset, List.mem_toFinset, mem_rotations, List.mem_map]
    rw [← List.toFinset_card_of_nodup (rotations_nodup P), hr]
    exact hf.rotations
  · show (sets.map fun s => s.coms.length).foldl max 0 ≤ 65
    refine foldl_max_le (Nat.zero_le _) fun x hx => ?_
    obtain ⟨S, hS, rfl⟩ := List.mem_map.1 hx
    rw [h.length_coms hS]
    refine hf.polys _ ?_
    rw [← h.toFinset]
    exact List.mem_toFinset.2 (List.mem_map_of_mem hS)
  · show (sets.map fun s => s.rots.length).sum ≤ 56
    rw [h.sum_rots]; exact hf.evals

/-- An opened commitment is an input of a precompile, except a committed instance. -/
theorem consumed_com {P : ProtocolPlan} {sets : List PointSet} (h : SetsOf P.queries sets)
    {s : CommitSlot} (hs : some s ∈ polysOf P.queries) (hi : ∀ i c, s ≠ .instance_ i c) :
    ProofPoint.com s ∈ consumed P sets := by
  obtain ⟨S, hS, he⟩ := h.all _ hs
  refine List.mem_append_left _ (List.mem_flatMap.2 ⟨some s,
    List.mem_flatMap.2 ⟨S, hS, ((h.coms S hS).2 _).2 ⟨hs, he.symm⟩⟩, ?_⟩)
  cases s <;> first | exact absurd rfl (hi _ _) | simp

/-- The limbs of the quotient are inputs of a precompile when the linearized polynomial is
    opened. -/
theorem consumed_limb {P : ProtocolPlan} {sets : List PointSet} (h : SetsOf P.queries sets)
    (hs : none ∈ polysOf P.queries) {i : Nat} (hi : i < P.limbs) :
    ProofPoint.limb i ∈ consumed P sets := by
  obtain ⟨S, hS, he⟩ := h.all _ hs
  exact List.mem_append_left _ (List.mem_flatMap.2 ⟨none,
    List.mem_flatMap.2 ⟨S, hS, ((h.coms S hS).2 _).2 ⟨hs, he.symm⟩⟩, by simpa using hi⟩)

/-- **Every commitment of the proof is opened**, if every advice column is. The other kinds are
    opened for every key: the verifier's list of queries has them. -/
theorem commitments_opened {I : GenInput} (ha : AdviceOpened I.vk.cs) :
    ∀ s ∈ (listsOf I).commitments, some s ∈ polysOf (openingQueries I) ∧
      ∀ i c, s ≠ .instance_ i c := by
  have key : ∀ (s : CommitSlot) (r : Rotation),
      (some s, r) ∈ queryShape I.vk (Features.of I.render) → some s ∈ polysOf (openingQueries I) :=
    fun s r h => mem_polysOf.2 ⟨r.int, List.mem_map_of_mem (f := fun q => (q.1, q.2.int)) h⟩
  have hlook : ∀ i n, (helperCounts I.vk)[i]? = some n →
      ∀ q ∈ lookupShape i n, q ∈ queryShape I.vk (Features.of I.render) := by
    intro i n hi q hq
    have hlt : i < I.vk.cs.lookups.size := by
      have := (List.getElem?_eq_some_iff.1 hi).1
      simpa [helperCounts] using this
    have hz : (i, n) ∈ (List.range I.vk.cs.lookups.size).zip (helperCounts I.vk) := by
      refine List.mem_of_getElem? (i := i) ?_
      rw [List.getElem?_zip_eq_some]
      exact ⟨by simp [hlt], hi⟩
    simp only [queryShape, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inr (List.mem_flatMap.2 ⟨_, hz, hq⟩)))))
  intro s hs
  simp only [ProtocolPlan.commitments, List.mem_append, List.mem_map, List.mem_range] at hs
  rcases hs with (((⟨c, hc, rfl⟩ | ⟨l, hl, rfl⟩) | ⟨i, hi, rfl⟩) | hs) | ⟨i, hi, rfl⟩
  · refine ⟨?_, by simp⟩
    obtain ⟨l, hl, hc⟩ := List.mem_flatten.1 hc
    obtain ⟨ph, -, rfl⟩ := List.mem_map.1 hl
    have hlt : c < I.vk.cs.numAdviceColumns := by
      obtain ⟨i, hi, h⟩ := List.mem_filterMap.1 hc
      split at h
      · cases h; exact List.mem_range.1 hi
      · cases h
    obtain ⟨q, hq, rfl⟩ := ha c hlt
    refine key _ q.2 ?_
    simp only [queryShape, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inl (.inl
      (List.mem_map_of_mem (f := fun q => (some (CommitSlot.advice 0 q.1.index), q.2)) hq)))))))
  · refine ⟨?_, by simp⟩
    obtain ⟨n, hn⟩ : ∃ n, (helperCounts I.vk)[l]? = some n := ⟨_, List.getElem?_eq_getElem hl⟩
    exact key _ .cur (hlook l n hn _ (by simp [lookupShape]))
  · refine ⟨key _ .cur ?_, by simp⟩
    simp only [queryShape, permShape, List.mem_append]
    exact .inl (.inl (.inl (.inl (.inl (.inr (.inl
      (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by simp⟩)))))))
  · obtain ⟨i, hi, h⟩ := mem_lookupComs hs
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] at h
    have hi := hlook i _ (List.getElem?_eq_getElem hi)
    rcases h with ⟨j, hj, rfl⟩ | rfl
    · exact ⟨key _ .cur (hi _ (by simp [lookupShape, hj])), by simp⟩
    · exact ⟨key _ .cur (hi _ (by simp [lookupShape])), by simp⟩
  · refine ⟨key _ .cur ?_, by simp⟩
    simp only [queryShape, List.mem_append]
    exact .inl (.inl (.inl (.inr (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))))

/-- The linearized polynomial is opened, for every key. -/
theorem linearized_opened (I : GenInput) : none ∈ polysOf (openingQueries I) :=
  mem_polysOf.2 ⟨0, List.mem_map.2 ⟨(none, .cur), by simp [queryShape], rfl⟩⟩

/-- **No refusal `uncoveredPoint`**: every point of the proof is an input of a precompile. -/
theorem covered_ok {P : ProtocolPlan} {sets : List PointSet} (h : SetsOf P.queries sets)
    (hc : ∀ s ∈ P.commitments, some s ∈ polysOf P.queries ∧ ∀ i c, s ≠ .instance_ i c)
    (hl : none ∈ polysOf P.queries) :
    P.points.find? (fun p => !(consumed P sets).contains p) = none := by
  rw [List.find?_eq_none]
  intro q hq
  have : q ∈ consumed P sets := by
    simp only [ProtocolPlan.points, List.mem_append, List.mem_map, List.mem_range, List.mem_cons,
      List.not_mem_nil, or_false] at hq
    rcases hq with (⟨s, hs, rfl⟩ | ⟨i, hi, rfl⟩) | hq
    · obtain ⟨h1, h2⟩ := hc s hs
      exact consumed_com h h1 h2
    · exact consumed_limb h hl hi
    · refine List.mem_append_right _ ?_
      simpa using hq
  simpa using this

/-- **The opening's planner returns its point sets**, at most eight. Reading guide:
    * `hd`: the test of the domain; `hr`: different rotations are different rows. Together they make
      a point stand for one rotation.
    * `hf`: the opening fits the contract's tables; `ha`: every advice column is opened; `hp`: the
      number of point sets does not depend on the challenge.
    * Used for `Plan.of` (`plan_ok`) and for the bound on the point sets in `assemble_ok`. -/
theorem openingSets_ok {I : GenInput} (hd : domainOk I.vk.domain = true)
    (hr : RotationsApart I.vk.domain.k (openingQueries I))
    (hf : OpeningFits (openingQueries I)) (ha : AdviceOpened I.vk.cs)
    (hp : PointSetsFixed I.vk (Features.of I.render)) :
    ∃ sets, openingSets I (listsOf I) = .ok sets ∧ sets.length ≤ 8 := by
  obtain ⟨h1, h2⟩ := planSets_spec hd hr
  obtain ⟨sets, hs⟩ := h2 hf.once
  have h := h1 sets hs
  refine ⟨sets, ?_, h.length ▸ hf.sets⟩
  unfold openingSets
  simp only [hs, bind, Except.bind, hp, not_true_eq_false, ite_false,
    window_ok (P := listsOf I) h hf,
    covered_ok (P := listsOf I) h (commitments_opened ha) (linearized_opened I)]
  rfl

/-! ### The other refusals -/

/-- **The planner's test of the permutation columns is the plain condition**, in both directions. -/
theorem permQueried_iff {F : Type} {cs : ConstraintSystem F} :
    permQueried cs = true ↔ PermutationRead cs := by
  have key : ∀ (l : List (Column × Rotation)) (c : Column) (s : String),
      (match l.findIdx? (fun q => q == (c, Rotation.cur)) with
        | some i => Except.ok i
        | none => .error (Fault.panic s) : Except Fault Nat).toOption.isSome =
      l.any (· == (c, Rotation.cur)) := by
    intro l c s
    rw [← List.findIdx?_isSome]
    cases l.findIdx? (fun q => q == (c, Rotation.cur)) <;> rfl
  unfold permQueried PermutationRead
  rw [← Array.all_toList, List.all_eq_true]
  refine forall₂_congr fun c _ => Eq.congr_left ?_
  unfold ConstraintSystem.getAnyQueryIndex queriesOf
  cases c.columnType <;> exact key _ _ _

/-- The key's blinding factors, when they can be computed. -/
theorem blinding_eq {p : ℕ} [Fact (Nat.Prime p)] {G : Type} {vk : VerifyingKey (Fr p) G} {b : Nat}
    (h : vk.cs.blindingFactors.toOption = some b) : blinding vk = b := by
  unfold blinding
  cases hb : vk.cs.blindingFactors with
  | error e => rw [hb] at h; cases h
  | ok b' => rw [hb] at h; exact Option.some.inj h

/-- **No refusal of the input**: one hypothesis per test, in the order of the tests. The last one
    says that the table of the Lagrange section has room: `175` is `lagrangeRoom`. -/
theorem checkInput_ok {I : GenInput} (h1 : I.render.inV1 = true)
    (h2 : I.vk.cs.numAdviceColumns ≠ 0) (h3 : I.vk.cs.numInstanceColumns = 2)
    (h4 : I.vk.cs.instanceQueries.any (·.2.int ≠ 0) = false)
    (h5 : ∀ enc ∈ I.config.accumulator, AccSupported enc I.ni I.vk.fixedCommitments.size
      I.vk.permutation.commitments.size)
    (h6 : ∀ c ∈ keyChecks I, c.2 = true) (h7 : domainOk I.vk.domain = true)
    (h8 : I.vk.cs.challengePhase.any (fun ph => ¬ ph.val < I.vk.cs.phases.length) = false)
    (h9 : PermutationRead I.vk.cs)
    (h10 : ∃ b, I.vk.cs.blindingFactors.toOption = some b ∧ max I.ni 1 + b + 2 ≤ 175) :
    checkInput I = .ok () := by
  have h10' : ¬ lagrangeRoom < lagrangeWords I.vk I.ni := by
    obtain ⟨b, hb, h⟩ := h10
    rw [lagrangeWords, blinding_eq hb]
    show ¬ 175 < _
    omega
  have h6' : (keyChecks I).find? (!·.2) = none :=
    List.find?_eq_none.2 fun c hc => by simp [h6 c hc]
  unfold checkInput
  simp only [h1, h2, h3, h4, h6', h7, h8, permQueried_iff.2 h9, h10', Bool.true_eq_false,
    Bool.false_eq_true, ite_false,
    ne_eq, not_true_eq_false, bind, Except.bind]
  simp only [show (¬ ∀ enc ∈ I.config.accumulator, AccSupported enc I.ni I.vk.fixedCommitments.size
    I.vk.permutation.commitments.size) = False from eq_false (not_not.2 h5), ite_false]
  rfl

/-- **No refusal of the counts**: one hypothesis per test, in the order of the tests. -/
theorem checkCounts_ok {p : ℕ} [Fact (Nat.Prime p)] {G : Type} {vk : VerifyingKey (Fr p) G}
    {F : Features} (h1 : vk.cs.degree.toOption = some vk.csDegree)
    (h2 : vk.cs.lookups.toList.all (fun l => (l.chunkByDegree vk.csDegree).toOption.isSome) = true)
    (h3 : vk.cs.blindingFactors.toOption.isSome = true) (h4 : CountsAgree vk F) :
    checkCounts vk F = .ok () := by
  have h2' : (vk.cs.lookups.toList.findIdx? fun l =>
      (l.chunkByDegree vk.csDegree).toOption.isNone) = none := by
    rw [List.findIdx?_eq_none_iff]
    intro l hl
    have := List.all_eq_true.1 h2 l hl
    simpa using this
  have h3' : vk.cs.blindingFactors.toOption ≠ none := by
    intro h; rw [h] at h3; cases h3
  unfold checkCounts
  simp only [h1, h2', h3', h4, ne_eq, not_true_eq_false, ite_false, bind, Except.bind]
  rfl

/-- **`ProtocolPlan.of` returns the lists of the key.** -/
theorem protocol_ok {I : GenInput} (h1 : checkInput I = .ok ())
    (h2 : checkCounts I.vk (Features.of I.render) = .ok ())
    (h3 : RotationsApart I.vk.domain.k (openingQueries I)) :
    ProtocolPlan.of I = .ok (listsOf I) := by
  have h3' : rotationsDiffer (listsOf I) = true := rotationsDiffer_iff.2 h3
  unfold ProtocolPlan.of
  simp only [h1, h2, bind, Except.bind]
  rw [ite_eq_right (by rw [h3']; simp)]
  rfl

/-- **`Plan.of` returns a plan**, for any sizes `q` of the quotient. -/
theorem plan_ok {I : GenInput} (q : QuotientSizes) {sets : List PointSet}
    (h1 : ProtocolPlan.of I = .ok (listsOf I)) (h2 : openingSets I (listsOf I) = .ok sets) :
    Plan.of I q = .ok { input := I, protocol := listsOf I, sets, quotient := q } := by
  unfold Plan.of
  simp only [h1, h2, bind, Except.bind]
  rfl

/-- **No refusal `accumulatorTail`**: an accumulator that ends the public inputs leaves no
    scalar. -/
theorem accTail_zero {p : Plan}
    (h : ∀ enc ∈ p.input.config.accumulator, p.ni = enc.offset + accPayloadWords enc.kind) :
    p.accTail = 0 := by
  unfold Plan.accTail
  cases he : p.input.config.accumulator with
  | none => rfl
  | some e => simp only [h e (by rw [he]; rfl)]; omega

end Midfall.Proofs.Coverage
