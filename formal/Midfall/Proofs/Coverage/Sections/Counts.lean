import Midfall.Proofs.Coverage.Sections.QuotientSize

/-!
# Midfall.Proofs.Coverage.Sections.Counts: how long the lists of a plan are

## Purpose
The memory map places commitments, evaluations and challenges one after the other. This file bounds
their numbers by the size of the key (`keySize`), for the bound on memory (`docs/COVERAGE.md` §3).
Layer: coverage (SPEC §3, §11).

## Main definitions
* `CountsLe P S`: the counts of the lists `P` are at most `S`, or a small multiple of it.

## Main statements
* `counts_ofKey`: **the lists of an accepted key have counts bounded by the key's size.**

## Proof strategy
Each list is a map, a filter or a cut of a list of the constraint system. Two need an argument. The
columns by phase are different blocks of the same columns, so together they are not more
(`blocks_le`); and a cut of a list into chunks has at most as many chunks as elements.

## Assumptions
None.

## Not covered
The point sets and the tables of the opening: `Midfall.Proofs.Coverage.Sections.Facts`.

## References
`Midfall/Gen/Plan/Protocol.lean` (`ProtocolPlan.ofKey`), `Midfall/Gen/Plan/Schedule.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall.Ir Midfall.Halo2 Midfall.Reference Midfall.Reference.Schedule Midfall.Gen Midfall.Spec

/-! ### Columns and challenges by phase -/

/-- **Blocks by phase have together at most `n` numbers**, if block `a` has only numbers below `n`
    whose phase is `a`, each once. -/
theorem blocks_le {n : Nat} {f : Nat → Option Nat} {g : Phase → List Nat}
    (h1 : ∀ a, (g a).Nodup) (h2 : ∀ a, ∀ i ∈ g a, i < n ∧ f i = some a.val) {L : List Phase}
    (hL : (L.map (·.val)).Nodup) : (L.map g).flatten.length ≤ n := by
  rw [← List.length_range (n := n), ← List.flatMap_def]
  refine (List.Nodup.subperm (List.nodup_flatMap.2 ⟨fun a _ => h1 a, ?_⟩) fun i hi => ?_).length_le
  · refine (List.pairwise_map.1 hL).imp fun {a b} hab => ?_
    intro i ha hb
    exact hab (Option.some.inj ((h2 a i ha).2.symm.trans (h2 b i hb).2))
  · obtain ⟨a, -, hi⟩ := List.mem_flatMap.1 hi
    exact List.mem_range.2 (h2 a i hi).1

/-- The phases are different. -/
theorem phases_nodup {F : Type} (cs : ConstraintSystem F) : (cs.phases.map (·.val)).Nodup := by
  have : cs.phases.map (·.val) =
      List.range (cs.adviceColumnPhase.foldl (fun acc p => max acc p.val) 0 + 1) := by
    simp only [ConstraintSystem.phases, List.map_map]
    exact List.map_id _
  rw [this]; exact List.nodup_range

/-- The advice columns of all phases are at most the advice columns. -/
theorem phaseColumns_le {F : Type} (cs : ConstraintSystem F) :
    (cs.phases.map (phaseColumns cs)).flatten.length ≤ cs.numAdviceColumns := by
  refine blocks_le (f := fun i => cs.adviceColumnPhase[i]?.map (·.val)) (fun a => ?_)
    (fun a i hi => ?_) (phases_nodup cs)
  · refine List.nodup_range.filterMap fun i j k hi hj => ?_
    simp only [Option.mem_def, Option.ite_none_right_eq_some, Option.some.injEq] at hi hj
    exact hi.2.trans hj.2.symm
  · obtain ⟨j, hj, h⟩ := List.mem_filterMap.1 hi
    simp only [Option.ite_none_right_eq_some, Option.some.injEq, beq_iff_eq] at h
    obtain ⟨h, rfl⟩ := h
    exact ⟨List.mem_range.1 hj, h⟩

/-- The challenges of all phases are at most the challenges. -/
theorem phaseChallenges_le {F : Type} (cs : ConstraintSystem F) :
    (cs.phases.map (phaseChallenges cs)).flatten.length ≤ cs.numChallenges := by
  refine blocks_le (f := fun i => cs.challengePhase[i]?.map (·.val)) (fun a => ?_)
    (fun a i hi => ?_) (phases_nodup cs)
  · exact List.nodup_range.filter _
  · obtain ⟨hj, h⟩ := List.mem_filter.1 hi
    exact ⟨List.mem_range.1 hj, beq_iff_eq.1 h⟩

/-! ### Evaluations -/

/-- At most three evaluations for each permutation product. -/
theorem permEvals_length (P : ProtocolPlan) : ∀ n i, (P.permEvals i n).length ≤ 3 * n
  | 0, _ => by simp [ProtocolPlan.permEvals]
  | n + 1, i => by
      have := permEvals_length P n (i + 1)
      simp only [ProtocolPlan.permEvals, List.length_append, List.length_cons, List.length_nil]
      split <;> simp <;> omega

/-- For each lookup, one evaluation for each helper and three more. -/
theorem lookupEvals_length : ∀ (ns : List Nat) (l : Nat),
    (ProtocolPlan.lookupEvals l ns).length = ns.sum + 3 * ns.length
  | [], _ => by simp [ProtocolPlan.lookupEvals]
  | n :: ns, l => by
      have := lookupEvals_length ns (l + 1)
      simp only [ProtocolPlan.lookupEvals, List.length_append, List.length_cons, List.length_nil,
        List.length_map, List.length_range, List.sum_cons, this]
      omega

/-- There are at most as many chunks as elements, because a chunk is not empty. -/
theorem chunks_go_len {α : Type} {n : Nat} (hn : 0 < n) : ∀ (fuel : Nat) (xs : Array α)
    (acc : Array (Array α)), (rustChunks.go fuel n xs acc).size ≤ acc.size + xs.size
  | 0, xs, acc => by simp [rustChunks.go]
  | fuel + 1, xs, acc => by
      simp only [rustChunks.go]
      split
      · omega
      · next h =>
        have h0 : xs.size ≠ 0 := by simpa using h
        refine (chunks_go_len hn fuel _ _).trans ?_
        simp only [Array.size_push, Array.size_extract]
        omega

/-! ### The lists of a key -/

section
variable {p : ℕ} {G : Type} {vk : VerifyingKey (Fr p) G}

/-- The helpers of all lookups are at most their input expressions. -/
theorem helpers_le : (helperCounts vk).sum ≤
    (vk.cs.lookups.toList.map (·.inputExpressions.size)).sum := by
  refine List.sum_le_sum fun l _ => ?_
  unfold helperCount
  cases h : l.chunkByDegree vk.csDegree with
  | error e => exact Nat.zero_le _
  | ok c =>
      obtain ⟨nb, -, h⟩ := bind_ok h
      obtain ⟨cs, h1, h⟩ := bind_ok h
      cases h
      unfold rustChunks at h1
      split at h1
      · cases h1
      · next hn =>
        cases h1
        simpa [LogupChunkedArgument.numChunks] using
          chunks_go_len (Nat.pos_of_ne_zero (by simpa using hn)) _ l.inputExpressions #[]

/-- The permutation products are at most the columns of the permutation argument. -/
theorem permSets_le : permSets vk ≤ vk.cs.permutation.columns.size := by
  unfold permSets Permutation.numChunksOf divCeil
  rcases Nat.eq_zero_or_pos (vk.csDegree - 2) with h | h
  · rw [h]; simp
  · exact ceil_le h

variable [Fact (Nat.Prime p)]

omit [Fact (Nat.Prime p)] in
/-- The limbs of the quotient: the planner refused a key whose domain and degree disagree
    (`CountsAgree`). -/
theorem limbs_le {F : Features} (h : CountsAgree vk F) : quotientLimbs vk F ≤ vk.csDegree + 1 := by
  rw [h.2.2]; split <;> omega

/-- **The counts of a plan, bounded by the size of its key.** -/
structure CountsLe (P : ProtocolPlan) (S : Nat) : Prop where
  /-- The advice columns of all phases. -/
  advice : P.advicePhases.flatten.length ≤ S
  /-- The challenges of all phases. -/
  challenges : P.challengePhases.flatten.length ≤ S
  /-- The commitments of the proof before the opening (`LayoutPlan.commitmentG1s`). -/
  coms : P.advicePhases.flatten.length + 2 * P.helpers.length + P.helpers.sum + P.permSets +
    P.trash + P.limbs ≤ 2 * S + 1
  /-- The evaluations of the proof. -/
  evals : P.evals.length ≤ 4 * S
  /-- The terms of the linearized commitment: limbs and simple selectors. -/
  lin : P.limbs + P.selectors.length ≤ S + 1
  /-- The commitments in the key. -/
  key : P.fixedColumns + P.permColumns ≤ S

/-- **The counts of the lists of a key are at most its size, or a small multiple.** `h`: the planner
    accepted the counts. Used for the end of memory (`MapSizes.of_plan`). -/
theorem counts_ofKey {F : Features} (h : CountsAgree vk F) :
    CountsLe (ProtocolPlan.ofKey vk F) (keySize vk) := by
  have h1 := phaseColumns_le vk.cs
  have h2 := phaseChallenges_le vk.cs
  have h3 := helpers_le (vk := vk)
  have h4 := permSets_le (vk := vk)
  have h5 := limbs_le h
  have h6 : (helperCounts vk).length = vk.cs.lookups.size := by simp [helperCounts]
  have h7 : (Quotient.selectorCols vk.cs).length ≤ vk.cs.numFixedColumns := by
    refine (List.length_filter_le _ _).trans ?_
    rw [List.length_range]
  have e : ∀ (f : Nat × Int → Bool) (qs : Array (Column × Rotation)),
      ((queryKeys qs).filter f).length ≤ qs.size := fun f qs => by
    refine (List.length_filter_le _ _).trans ?_
    simp [queryKeys]
  have e' : (queryKeys vk.cs.adviceQueries).length = vk.cs.adviceQueries.size := by
    simp [queryKeys]
  constructor
  · exact h1.trans (by simp only [keySize]; omega)
  · exact h2.trans (by simp only [keySize]; omega)
  · simp only [ProtocolPlan.ofKey, keySize, keyTerms, h6]; omega
  · have h8 := permEvals_length (ProtocolPlan.ofKey vk F) (permSets vk) 0
    have h9 := e (fun q => q.1 < committedColumns F) vk.cs.instanceQueries
    have h10 := e (fun q => !vk.cs.hasSimpleSelectorCol q.1) vk.cs.fixedQueries
    simp only [ProtocolPlan.evals, List.length_append, List.length_map, List.length_range,
      lookupEvals_length]
    simp only [ProtocolPlan.ofKey, keySize, keyTerms, h6, e'] at h8 ⊢
    omega
  · simp only [ProtocolPlan.ofKey, keySize]; omega
  · simp only [ProtocolPlan.ofKey, keySize, keyTerms]; omega

end

end Midfall.Proofs.Coverage
