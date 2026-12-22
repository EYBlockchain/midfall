import Midfall.Proofs.Algebra.Stages.TranscriptVNames
import Midfall.Proofs.Planned

/-!
# Midfall.Proofs.Algebra.Stages.TranscriptVPoints: different values have different names

## Purpose
A value of the proof is looked up by its name in the plan's lists (`Reads.ptNamed`, `.evalNamed`,
`.userNamed`). That gives the value at the right position only if no name occurs twice. Layer:
algebra (SPEC §10), part 2, group V1 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `advice_nodup`, `challenges_nodup`: no column and no challenge is in two phases.
* `mem_advice`, `mem_challenges`: each is in one.
* `commitments_nodup`, `points_nodup`: **the points have different names**, for every plan made from
  a key.
* `evals_named`, `points_named`, `prefix_named`, `user_named`: the lists by name are the lists read.

## Proof strategy
A column knows its phase, so the lists of two phases have no element in common. The other parts of
`ProtocolPlan.commitments` differ in the constructor or in a number.

## Assumptions
None. That the evaluations have different names needs a check of the planner:
`evals_nodup` (TranscriptVQueries.lean).

## Not covered
The code of the contract (`Stages/Transcript/`).

## References
`Midfall/Gen/Plan/Protocol.lean` (`commitments`, `points`); Rust
`proofs/src/plonk/circuit.rs:2423-2432` (phases).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (ProtocolPlan ProofPoint)

/-! ### Phases -/

section Phases
variable {F : Type} (cs : ConstraintSystem F)

/-- The columns of a phase are the columns whose recorded phase it is. -/
theorem mem_phaseColumns {ph : Phase} {i : ℕ} : i ∈ Schedule.phaseColumns cs ph ↔
    i < cs.numAdviceColumns ∧ (cs.adviceColumnPhase[i]?.map (·.val)) = some ph.val := by
  simp [Schedule.phaseColumns, List.mem_filterMap]

/-- The same for the challenges. -/
theorem mem_phaseChallenges {ph : Phase} {i : ℕ} : i ∈ Midfall.Gen.phaseChallenges cs ph ↔
    i < cs.numChallenges ∧ (cs.challengePhase[i]?.map (·.val)) = some ph.val := by
  simp [Midfall.Gen.phaseChallenges]

/-- A phase has no column twice. -/
theorem phaseColumns_nodup (ph : Phase) : (Schedule.phaseColumns cs ph).Nodup := by
  have : Schedule.phaseColumns cs ph = (List.range cs.numAdviceColumns).filter fun i =>
      (cs.adviceColumnPhase[i]?.map (fun q => q.val)) == some ph.val := by
    unfold Schedule.phaseColumns
    induction List.range cs.numAdviceColumns with
    | nil => rfl
    | cons i l ih =>
      rw [List.filterMap_cons, List.filter_cons, ← ih]
      by_cases h : ((cs.adviceColumnPhase[i]?.map (fun q => q.val)) == some ph.val) = true
      · rw [ite_eq_left h, ite_eq_left h]
      · rw [ite_eq_right h, ite_eq_right h]
  rw [this]
  exact List.nodup_range.filter _

/-- Lists cut by phase have no element twice, if an element knows its phase. -/
theorem flatten_phases_nodup (f : Phase → List ℕ) (g : ℕ → Option ℕ) (h1 : ∀ ph, (f ph).Nodup)
    (h2 : ∀ ph i, i ∈ f ph → g i = some ph.val) : (cs.phases.map f).flatten.Nodup := by
  refine List.nodup_flatten.mpr ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨ph, -, rfl⟩ := List.mem_map.mp hl
    exact h1 ph
  · unfold ConstraintSystem.phases
    rw [List.map_map, List.pairwise_map]
    refine List.nodup_range.imp fun {a b} hab i hi hj => hab ?_
    exact Option.some.inj ((h2 _ _ hi).symm.trans (h2 _ _ hj))

/-- **Every advice column is in one phase only.** -/
theorem advice_nodup : (cs.phases.map (Schedule.phaseColumns cs)).flatten.Nodup :=
  flatten_phases_nodup cs _ (fun i => cs.adviceColumnPhase[i]?.map (·.val))
    (phaseColumns_nodup cs) fun _ _ h => ((mem_phaseColumns cs).mp h).2

/-- **Every challenge is in one phase only.** -/
theorem challenges_nodup : (cs.phases.map (Midfall.Gen.phaseChallenges cs)).flatten.Nodup :=
  flatten_phases_nodup cs _ (fun i => cs.challengePhase[i]?.map (·.val))
    (fun _ => List.nodup_range.filter _) fun _ _ h => ((mem_phaseChallenges cs).mp h).2

/-- A number below that of the phases is a phase. -/
theorem mem_phases {ph : Phase} : ph ∈ cs.phases ↔ ph.val < cs.phases.length := by
  obtain ⟨v⟩ := ph
  simp [ConstraintSystem.phases]

/-- **Every advice column is in a phase**: the phases go up to the largest recorded one. -/
theorem mem_advice (hs : cs.adviceColumnPhase.size = cs.numAdviceColumns) {i : ℕ}
    (hi : i < cs.numAdviceColumns) : i ∈ (cs.phases.map (Schedule.phaseColumns cs)).flatten := by
  have hi' : i < cs.adviceColumnPhase.size := hs ▸ hi
  refine List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (a := cs.adviceColumnPhase[i]) ?_,
    (mem_phaseColumns cs).mpr ⟨hi, by simp [hi']⟩⟩
  rw [mem_phases]
  unfold ConstraintSystem.phases
  rw [List.length_map, List.length_range, ← Array.foldl_toList]
  have key : ∀ (l : List Phase) (m : ℕ), m ≤ l.foldl (fun acc p => max acc p.val) m ∧
      ∀ ph ∈ l, ph.val ≤ l.foldl (fun acc p => max acc p.val) m := by
    intro l
    induction l with
    | nil => intro m; simp
    | cons a l ih =>
      intro m
      obtain ⟨h1, h2⟩ := ih (max m a.val)
      refine ⟨(le_max_left _ _).trans h1, fun ph hph => ?_⟩
      rcases List.mem_cons.mp hph with rfl | hph
      · exact (le_max_right _ _).trans h1
      · exact h2 ph hph
  exact Nat.lt_succ_of_le ((key _ 0).2 _ (by simp))

/-- **Every challenge is in a phase**, if its phase is not after the last one with an advice
    column. -/
theorem mem_challenges (hs : cs.challengePhase.size = cs.numChallenges)
    (hp : ∀ ph ∈ cs.challengePhase.toList, ph.val < cs.phases.length) {i : ℕ}
    (hi : i < cs.numChallenges) :
    i ∈ (cs.phases.map (Midfall.Gen.phaseChallenges cs)).flatten := by
  have hi' : i < cs.challengePhase.size := hs ▸ hi
  exact List.mem_flatten.mpr ⟨_, List.mem_map_of_mem (a := cs.challengePhase[i])
    ((mem_phases cs).mpr (hp _ (by simp))), (mem_phaseChallenges cs).mpr ⟨hi, by simp [hi']⟩⟩

end Phases

/-! ### The names of the points are different -/

/-- The commitments of the lookups have different names. -/
theorem lookupComs_nodup : ∀ (ns : List ℕ) (l : ℕ), (ProtocolPlan.lookupComs l ns).Nodup
  | [], _ => List.nodup_nil
  | n :: ns, l => by
    rw [ProtocolPlan.lookupComs]
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr
      ⟨List.nodup_range.map fun a b h => by cases h; rfl, List.nodup_singleton _, ?_⟩,
      lookupComs_nodup ns (l + 1), ?_⟩
    · rintro a ha b hb rfl
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
      simp at hb
    · rintro a ha b hb rfl
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨j, -, rfl⟩ := List.mem_map.mp ha
        obtain ⟨i, -, ⟨j', -, he⟩ | he⟩ := mem_lookupComs hb
        · injection he; omega
        · cases he
      · rw [List.mem_singleton] at ha
        subst ha
        obtain ⟨i, -, ⟨j', -, he⟩ | he⟩ := mem_lookupComs hb
        · cases he
        · injection he; omega

/-- **The commitments of the proof have different names**, for every plan made from a key. -/
theorem commitments_nodup {q : ℕ} [Fact (Nat.Prime q)] {G : Type} (vk : VerifyingKey (Fr q) G)
    (F : Features) : (ProtocolPlan.ofKey vk F).commitments.Nodup := by
  have inj : ∀ {A : Type} (f : ℕ → A) (_ : ∀ a b, f a = f b → a = b) (n : ℕ),
      ((List.range n).map f).Nodup := fun f h n => List.nodup_range.map fun a b => h a b
  unfold ProtocolPlan.commitments
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨(advice_nodup vk.cs).map fun a b h => ?_, inj _ ?_ _, ?_⟩,
      inj _ ?_ _, ?_⟩, lookupComs_nodup _ _, ?_⟩, inj _ ?_ _, ?_⟩
  all_goals try first
    | (intro a b h; cases h; rfl)
    | (cases h; rfl)
  all_goals
    rintro a ha b hb rfl
    simp only [List.mem_append, List.mem_map] at ha hb
  · obtain ⟨_, -, rfl⟩ := ha
    obtain ⟨_, -, h⟩ := hb
    cases h
  · obtain ⟨_, -, rfl⟩ := hb
    rcases ha with ⟨_, -, h⟩ | ⟨_, -, h⟩ <;> cases h
  · obtain ⟨i, -, ⟨j, -, rfl⟩ | rfl⟩ := mem_lookupComs hb <;>
      rcases ha with (⟨_, -, h⟩ | ⟨_, -, h⟩) | ⟨_, -, h⟩ <;> cases h
  · obtain ⟨_, -, rfl⟩ := hb
    rcases ha with ((⟨_, -, h⟩ | ⟨_, -, h⟩) | ⟨_, -, h⟩) | h
    · cases h
    · cases h
    · cases h
    · obtain ⟨i, -, ⟨j, -, h⟩ | h⟩ := mem_lookupComs h <;> cases h

/-- **The points of the proof have different names.** -/
theorem points_nodup {P : ProtocolPlan} (h : P.commitments.Nodup) : P.points.Nodup := by
  unfold ProtocolPlan.points
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨h.map fun a b h => by cases h; rfl,
    List.nodup_range.map fun a b h => by cases h; rfl, ?_⟩, by simp, ?_⟩
  · rintro a ha b hb rfl
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
    simp at hb
  · rintro a ha b hb rfl
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at ha hb
    rcases ha with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp at hb

/-! ### The reads by name -/

section Reads
variable {q : ℕ} {G : Type}

/-- **All evaluations by name**: the list of the values that the plan's names give is the list of
    the evaluations. -/
theorem evals_named {P : ProtocolPlan} (h : P.evals.Nodup) {rd : Reads (Fr q) G}
    (hl : rd.evals.length = P.evals.length) :
    P.evals.map (fun e => rd.evalNamed P e.1 e.2) = rd.evals := map_getD_idxOf h hl 0

/-- **All points by name.** -/
theorem points_named [One G] {P : ProtocolPlan} (h : P.points.Nodup) {rd : Reads (Fr q) G}
    (hl : rd.pts.length = P.points.length) : P.points.map (rd.ptNamed P) = rd.pts :=
  map_getD_idxOf h hl 1

/-- The commitments and the limbs by name, if `rd` starts with the points `pts`. -/
theorem prefix_named [One G] {P : ProtocolPlan} (h : P.points.Nodup) {rd : Reads (Fr q) G}
    (hl : rd.pts.length = P.points.length) {pts : List G} (hp : pts <+: rd.pts)
    {ns : List ProofPoint} (hn : ns <+: P.points) (he : pts.length = ns.length) :
    ns.map (rd.ptNamed P) = pts := by
  have h1 := points_named h hl
  obtain ⟨t, ht⟩ := hp
  obtain ⟨u, hu⟩ := hn
  rw [← hu, List.map_append, ← ht] at h1
  exact (List.append_inj h1 (by rw [List.length_map, he])).1

/-- **All user challenges by name.** -/
theorem user_named {P : ProtocolPlan} (h : P.challengePhases.flatten.Nodup) {rd : Reads (Fr q) G}
    (hl : rd.user.length = P.challengePhases.flatten.length) :
    P.challengePhases.flatten.map (rd.userNamed P) = rd.user := map_getD_idxOf h hl 0

end Reads

end Midfall.Proofs.Algebra.Stages
