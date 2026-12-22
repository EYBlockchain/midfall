import Midfall.Gen.Plan.Build
import Midfall.Proofs.Lists

/-!
# Midfall.Proofs.Planned: what the planner's success says

## Purpose
The planner refuses a key that does not fit together. This file turns "the planner accepts the
input" (`Plan.of I z = .ok p`) into facts about the key and the plan, all of them in one structure
and without the order in which the planner makes its tests. `Coverage/` and `Algebra/` both start
from it. Layer: all; docs/STAGES.md §5 lists who uses which fact.

## Main definitions
* `KeyShape`: the parts of the key fit together (`keyChecks`).
* `Checked`: **everything that the planner's tests say**, about the raw key and the plan.

## Main statements
* `plan_eq`, `plan_input`, `plan_sizes`: a plan has the lists and the input it was made from, and
  the plan with other sizes is a plan too.
* `checked_of_plan`: **an accepted input has passed all tests.**
* `degree_ge`: the degree of a constraint system is at least 3. `blinding_bounds`: the number of
  blinding factors is at least 3 and fits in 31 bits.
* `wordsOf_length`, `size_g2NegEip`: the sizes of two parts of the key contract.

## Proof strategy
The planner is a chain of tests, each of which throws. A chain that succeeds has passed its first
test and is a shorter chain that succeeds (`guard_ok`, `bind_ok`).

## Assumptions
None.

## Not covered
What the test of the domain means (`domainOk_facts`, `Midfall/Proofs/Domain.lean`), and that the
planner succeeds (`Coverage/Sections/PlanOk.lean`).

## References
`Midfall/Gen/Plan/Protocol.lean` (`checkInput`, `checkCounts`), `Midfall/Gen/Plan/Opening.lean`
(`openingSets`), `Midfall/Gen/Plan/Build.lean`; docs/PLAN.md §3, decision 37.
-/

set_option autoImplicit false

namespace Midfall.Proofs

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Gen

/-! ### The plan of a key -/

/-- **A plan is its input's lists with the sizes.** -/
theorem plan_eq {I : GenInput} {z : QuotientSizes} {p : Plan} (h : Plan.of I z = .ok p) :
    ∃ P S, ProtocolPlan.of I = .ok P ∧ openingSets I P = .ok S ∧
      p = { input := I, protocol := P, sets := S, quotient := z } := by
  obtain ⟨P, h1, h⟩ := bind_ok h
  obtain ⟨S, h2, h⟩ := bind_ok h
  cases h
  exact ⟨P, S, h1, h2, rfl⟩

/-- **A plan holds the input it was made from.** -/
theorem plan_input {I : GenInput} {z : QuotientSizes} {p : Plan} (h : Plan.of I z = .ok p) :
    p.input = I := by
  obtain ⟨P, S, -, -, rfl⟩ := plan_eq h; rfl

/-- **No refusal depends on the sizes**: with other sizes there is a plan too. The final plan of
    `Plan.build` is of this form (`Plan.withSizes`). -/
theorem plan_sizes {I : GenInput} {z : QuotientSizes} {p : Plan} (h : Plan.of I z = .ok p)
    (z' : QuotientSizes) : Plan.of I z' = .ok { p with quotient := z' } := by
  obtain ⟨P, S, h1, h2, rfl⟩ := plan_eq h
  simp only [Plan.of, h1, h2, bind, Except.bind]
  rfl

/-! ### The names of the commitments -/

-- The derived comparison of names is equality.
deriving instance ReflBEq, LawfulBEq for CommitSlot

/-- **The names of the lookups' points**: helper `j` of the `i`-th lookup, or its running sum. The
    first lookup has the number `m`. -/
theorem mem_lookupComs : ∀ {ns : List ℕ} {m : ℕ} {c : CommitSlot},
    c ∈ ProtocolPlan.lookupComs m ns → ∃ i < ns.length,
      (∃ j < ns.getD i 0, c = .lookupHelper 0 (m + i) j) ∨ c = .lookupAcc 0 (m + i)
  | [], m, c, h => by cases h
  | n :: ns, m, c, h => by
      simp only [ProtocolPlan.lookupComs, List.mem_append, List.mem_map, List.mem_range,
        List.mem_singleton] at h
      rcases h with (⟨j, hj, rfl⟩ | rfl) | h
      · exact ⟨0, by simp, .inl ⟨j, hj, rfl⟩⟩
      · exact ⟨0, by simp, .inr rfl⟩
      · obtain ⟨i, hi, h⟩ := mem_lookupComs h
        refine ⟨i + 1, by simpa using hi, ?_⟩
        rwa [show m + (i + 1) = m + 1 + i by omega, List.getD_cons_succ]

/-! ### The tests -/

/-- **The parts of the key fit together** (`keyChecks`, `PlanError.keyShape`). -/
structure KeyShape (I : GenInput) : Prop where
  /-- The number of rows is a power of two. -/
  rows : I.vk.domain.n = 2 ^ I.vk.domain.k
  /-- One commitment for each fixed column. -/
  fixed : I.vk.fixedCommitments.size = I.vk.cs.numFixedColumns
  /-- A commitment of a fixed column has 128 bytes. -/
  fixedSize : ∀ c ∈ I.vk.fixedCommitments, c.size = 128
  /-- A commitment of the permutation has 128 bytes. -/
  permSize : ∀ c ∈ I.vk.permutation.commitments, c.size = 128
  /-- The two points of the setup have 256 bytes each. -/
  srs : I.srs.g2.size = 256 ∧ I.srs.sG2.size = 256
  /-- Every advice column has a phase. -/
  advicePhases : I.vk.cs.adviceColumnPhase.size = I.vk.cs.numAdviceColumns
  /-- Every challenge has a phase. -/
  challengePhases : I.vk.cs.challengePhase.size = I.vk.cs.numChallenges
  /-- The number of simple selectors is that of their columns. -/
  selectors : I.vk.cs.numSimpleSelectors = (Quotient.selectorCols I.vk.cs).length
  /-- An advice query is of an existing column. -/
  adviceQueries : ∀ q ∈ I.vk.cs.adviceQueries, q.1.index < I.vk.cs.numAdviceColumns
  /-- So is an instance query. -/
  instanceQueries : ∀ q ∈ I.vk.cs.instanceQueries, q.1.index < I.vk.cs.numInstanceColumns
  /-- So is a fixed query. -/
  fixedQueries : ∀ q ∈ I.vk.cs.fixedQueries, q.1.index < I.vk.cs.numFixedColumns
  /-- There is a commitment. -/
  commitment : 0 < (I.vk.fixedCommitments ++ I.vk.permutation.commitments).size

/-- Every commitment of the key has 128 bytes. -/
theorem KeyShape.comSize {I : GenInput} (h : KeyShape I) :
    ∀ c ∈ I.vk.fixedCommitments ++ I.vk.permutation.commitments, c.size = 128 := fun c hc =>
  (Array.mem_append.1 hc).elim (h.fixedSize c) (h.permSize c)

/-- **What the planner's tests say about the input `I`, the quotient's sizes `z` and the plan `p`.**
    Every field but the first three is one test, about the raw key `I.vk`. -/
structure Checked (I : GenInput) (z : QuotientSizes) (p : Plan) : Prop where
  /-- The plan keeps its input. -/
  input : p.input = I
  /-- The plan's lists are those of the key. -/
  protocol : p.protocol = ProtocolPlan.ofKey I.vk (Features.of I.render)
  /-- The plan has the sizes it was given. -/
  quotient : p.quotient = z
  /-- The options are those of version 1. -/
  profile : I.render.inV1 = true
  /-- There is an advice column. -/
  advice : I.vk.cs.numAdviceColumns ≠ 0
  /-- There are two instance columns, one of them committed. -/
  columns : I.vk.cs.numInstanceColumns = 2
  /-- The instance columns are read at the current row only. -/
  instances : ∀ q ∈ I.vk.cs.instanceQueries, q.2.int = 0
  /-- The accumulator's encoding fits the public inputs. -/
  accumulator : ∀ enc ∈ I.config.accumulator, AccSupported enc I.ni I.vk.fixedCommitments.size
    I.vk.permutation.commitments.size
  /-- The parts of the key fit together. -/
  key : KeyShape I
  /-- The roots of unity and the barycentric weight are right. -/
  domain : domainOk I.vk.domain = true
  /-- The phase of a challenge exists. -/
  challenges : ∀ ph ∈ I.vk.cs.challengePhase, ph.val < I.vk.cs.phases.length
  /-- The permutation's columns have their queries. -/
  permutation : permQueried I.vk.cs = true
  /-- The Lagrange table fits. -/
  table : lagrangeWords I.vk I.ni ≤ lagrangeRoom
  /-- The key's degree is that of its constraint system. -/
  degree : I.vk.cs.degree = .ok I.vk.csDegree
  /-- Every lookup can be cut into chunks. -/
  chunks : ∀ l ∈ I.vk.cs.lookups.toList, ∃ c, l.chunkByDegree I.vk.csDegree = .ok c
  /-- The key has a number of blinding factors. -/
  blinding : ∃ b, I.vk.cs.blindingFactors = .ok b
  /-- The verifier and the generator count alike. -/
  counts : CountsAgree I.vk (Features.of I.render)
  /-- Different rotations are different rows. -/
  rotations : (p.protocol.rotations.map (· % (2 ^ I.vk.domain.k : Int))).Nodup
  /-- The point sets are those of the key's queries. -/
  sets : pointSets I.vk p.protocol.rotations
    (Schedule.queryShape I.vk (Features.of I.render)) = .ok p.sets
  /-- The number of point sets at the challenge 0. -/
  fixed : PointSetsFixed I.vk (Features.of I.render)
  /-- The tables of the opening fit. -/
  room : ∀ n ∈ windowNeeds p.protocol p.sets, n.2 ≤ windowRoom n.1
  /-- Every point of the proof is an input of a checked multiplication. -/
  covered : ∀ q ∈ p.protocol.points, q ∈ consumed p.protocol p.sets

/-- The list of tests `keyChecks`, read as facts. -/
theorem keyShape_of_checks {I : GenInput} (h : ∀ c ∈ keyChecks I, c.2 = true) : KeyShape I := by
  simp only [keyChecks, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
    decide_eq_true_eq, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at h
  obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

/-- An option that is not empty comes from a success. -/
theorem ok_of_toOption {ε A : Type} {x : Except ε A} {a : A} (h : x.toOption = some a) :
    x = .ok a := by
  cases x with
  | error e => cases h
  | ok b => cases h; rfl

/-- **An accepted input has passed all tests.** One line per test, in the order of `checkInput`,
    `checkCounts`, `ProtocolPlan.of` and `openingSets`. -/
theorem checked_of_plan {I : GenInput} {z : QuotientSizes} {p : Plan} (hp : Plan.of I z = .ok p) :
    Checked I z p := by
  obtain ⟨P, S, hP, hS, rfl⟩ := plan_eq hp
  unfold ProtocolPlan.of at hP
  obtain ⟨⟨⟩, hI, hP⟩ := bind_ok hP
  obtain ⟨⟨⟩, hC, hP⟩ := bind_ok hP
  obtain ⟨hrot, hP⟩ := guard_ok hP
  cases hP
  -- `checkInput`
  unfold checkInput at hI
  obtain ⟨a1, hI⟩ := guard_ok hI
  obtain ⟨a0, hI⟩ := guard_ok hI
  obtain ⟨a2, hI⟩ := guard_ok hI
  obtain ⟨a3, hI⟩ := guard_ok hI
  obtain ⟨a4, hI⟩ := guard_ok hI
  cases hk : (keyChecks I).find? (fun x => !x.2) with
  | some c => simp only [hk] at hI; cases hI
  | none =>
  simp only [hk] at hI
  obtain ⟨a5, hI⟩ := guard_ok hI
  obtain ⟨a6, hI⟩ := guard_ok hI
  obtain ⟨a7, hI⟩ := guard_ok hI
  obtain ⟨a8, -⟩ := guard_ok hI
  -- `checkCounts`
  unfold checkCounts at hC
  obtain ⟨b1, hC⟩ := guard_ok hC
  cases hl : I.vk.cs.lookups.toList.findIdx? fun l =>
      (l.chunkByDegree I.vk.csDegree).toOption.isNone with
  | some c => simp only [hl] at hC; cases hC
  | none =>
  simp only [hl] at hC
  obtain ⟨b2, hC⟩ := guard_ok hC
  obtain ⟨b3, -⟩ := guard_ok hC
  -- `openingSets`
  unfold openingSets at hS
  obtain ⟨S', hS1, hS⟩ := bind_ok hS
  obtain ⟨c1, hS⟩ := guard_ok hS
  cases hw : (windowNeeds (ProtocolPlan.ofKey I.vk (Features.of I.render)) S').find?
      (fun n => decide (windowRoom n.1 < n.2)) with
  | some c => simp only [hw] at hS; cases hS
  | none =>
  simp only [hw] at hS
  cases hu : (ProtocolPlan.ofKey I.vk (Features.of I.render)).points.find? fun q =>
      !(consumed (ProtocolPlan.ofKey I.vk (Features.of I.render)) S').contains q with
  | some c => simp only [hu] at hS; cases hS
  | none =>
  simp only [hu] at hS
  obtain rfl : S' = S := Except.ok.inj hS
  exact
    { input := rfl
      protocol := rfl
      quotient := rfl
      profile := by simpa using a1
      advice := a0
      columns := not_not.mp a2
      instances := fun e he => by
        by_contra hc
        exact a3 (Array.any_eq_true'.mpr ⟨e, he, by simpa using hc⟩)
      accumulator := not_not.mp a4
      key := keyShape_of_checks fun c hc => by simpa using List.find?_eq_none.mp hk c hc
      domain := by simpa using a5
      challenges := fun e he => by
        by_contra hc
        exact a6 (Array.any_eq_true'.mpr ⟨e, he, by simpa using hc⟩)
      permutation := by simpa using a7
      table := not_lt.mp a8
      degree := ok_of_toOption (not_not.mp b1)
      chunks := fun l hm => by
        have := List.findIdx?_eq_none_iff.mp hl l hm
        cases hc : l.chunkByDegree I.vk.csDegree with
        | ok c => exact ⟨c, rfl⟩
        | error e => rw [hc] at this; cases this
      blinding := by
        cases hb : I.vk.cs.blindingFactors with
        | ok b => exact ⟨b, rfl⟩
        | error e => rw [hb] at b2; exact absurd rfl b2
      counts := not_not.mp b3
      rotations := of_decide_eq_true (Bool.eq_true_of_not_eq_false hrot)
      sets := hS1
      fixed := not_not.mp c1
      room := fun n hn => by simpa using List.find?_eq_none.mp hw n hn
      covered := fun q hq => by simpa using List.find?_eq_none.mp hu q hq }

/-! ### The degree and the blinding factors -/

/-- **The degree of a constraint system is at least 3**, the degree of its permutation argument. -/
theorem degree_ge {F : Type} {cs : ConstraintSystem F} {d : ℕ} (h : cs.degree = .ok d) :
    3 ≤ d := by
  unfold ConstraintSystem.degree at h
  obtain ⟨l, -, h⟩ := bind_ok h
  cases h
  refine Nat.le_trans ?_ (Nat.le_max_left _ _)
  rw [List.filterMap_cons]
  exact (le_foldl_max _ _).1

/-- The number of blinding factors is at least 3, and it fits in 31 bits. -/
theorem blinding_bounds {F : Type} {cs : ConstraintSystem F} {b : ℕ}
    (h : cs.blindingFactors = .ok b) : 3 ≤ b ∧ b ≤ 2147483647 := by
  unfold ConstraintSystem.blindingFactors at h
  obtain ⟨d, -, h⟩ := bind_ok h
  obtain ⟨c, -, h⟩ := bind_ok h
  dsimp only at h
  split at h
  · cases h
  · cases h; omega

/-- The number of blinding factors as the schedule has it fits in 31 bits. -/
theorem blinding_le {q : ℕ} [Fact (Nat.Prime q)] {G : Type} (vk : VerifyingKey (Fr q) G) :
    Schedule.blinding vk ≤ 2147483647 := by
  unfold Schedule.blinding
  cases hb : vk.cs.blindingFactors with
  | ok b => exact (blinding_bounds hb).2
  | error e => exact Nat.zero_le _

/-! ### The sizes of parts of the key contract -/

/-- The number of words of a string of bytes, the last one filled up. -/
theorem wordsOf_length (b : Bytes) : (wordsOf b).length = (b.size + 31) / 32 := by
  simp [wordsOf]

/-- **The negated point has 256 bytes**, as the point has: either it is written anew from four
    coordinates, or it is the string itself. -/
theorem size_g2NegEip {b : Bytes} (h : b.size = 256) : (g2NegEip b).size = 256 := by
  have ha : ∀ a b : Bytes, (Yul.bytesAppend a b).size = a.size + b.size := fun a b => by
    change (a.data ++ b.data).size = _
    rw [Array.size_append]; rfl
  have h1 : ∀ x, (Yul.fpCoordBytes x).size = 64 := fun x => by
    rw [Yul.fpCoordBytes, ha, bytesNatBE_size]; rfl
  unfold g2NegEip
  split
  · simp only [Yul.g2PointBytes, List.foldl_cons, List.foldl_nil, ha, h1]; rfl
  · exact h

end Midfall.Proofs
