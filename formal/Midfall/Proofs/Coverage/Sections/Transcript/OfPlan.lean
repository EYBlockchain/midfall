import Midfall.Gen.Plan.Blocks
import Midfall.Proofs.Coverage.Sections.Transcript

/-!
# Midfall.Proofs.Coverage.Sections.Transcript.OfPlan: the transcript's facts hold for a plan

## Purpose
`TrFacts` is what the transcript section needs of its record and of the memory map. This file proves
it for the records that the planner computes (`Plan.transcript`, `Plan.layout`), under two
conditions on the plan. Layer: coverage (SPEC §3, §11).

## Main definitions
* `FirstRunFits p`: **what is absorbed before the first challenge fits the buffer.** A decidable
  condition on the counts, which the planner does not test.

## Main statements
* `TrFacts.of_plan`: **the facts hold for every plan** whose first run fits and whose calldata is
  shorter than `2^64` bytes.
* `FirstRunFits.of_ni`: the first run fits if there are at most 67 public inputs.
* `FirstRunFits.of_head`: it fits if there is one advice phase or a challenge after the first.
* `FirstRunFits.of_input`: **both, as a condition on the input**, for a conjunct of `Supported`.
* `transcriptWords_total`, `transcriptWords_initial`: two of the planner's bounds, in words.

## Proof strategy
Addresses by `rfl` on the closed forms of `LayoutPlan`; sizes by linear arithmetic. The phases of
the record come from pairing two lists of counts, so their sums are at most those of the lists.

## Assumptions
None beyond the hypotheses of the statements.

## Not covered
That the planner refuses a key whose first run does not fit: it does not. The last stage does, since
the check then finds a copy past the end of the buffer.

## References
`Midfall/Gen/MemoryMap.lean` (`LayoutPlan`), `Midfall/Gen/Plan/Blocks.lean` (`Plan.transcript`).
Rust:
`proofs/solidity-verifier/src/lowering/abi/proof.rs:310-342`
(`TranscriptBufferLayout::from_proof_layout`). `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

/-- **The first run fits the transcript buffer**: the digest, the identity, the count of the public
    inputs, the public inputs, and all advice commitments before the first challenge.

    The planner does not test it, nor does the Rust generator: their bound for this run
    (`LayoutPlan.transcriptWords`, `initial`) counts the advice commitments of the first phase only.
    If the first phase has no challenge, the run goes on through the next one. Example, a circuit of
    the corpus (`shape-3-second-phase-lookup`) with 12 more advice columns in the second phase and
    160 public inputs: phases of 3 and 13 commitments and no challenge, a first run of 230 words, a
    buffer of 210. The run then overwrites the key's payload, and `gen` refuses the contract. -/
def FirstRunFits (p : Plan) : Prop :=
  firstRun (6 + p.ni) p.transcript.userPhases ≤ p.layout.transcriptWords

instance (p : Plan) : Decidable (FirstRunFits p) := inferInstanceAs (Decidable (_ ≤ _))

/-- The advice commitments of the phases built from pairs of counts. -/
theorem advSum_phasesFrom : ∀ (l : List (Nat × Nat)) (n : Nat),
    advSum (Plan.phasesFrom n l) = (l.map Prod.fst).sum
  | [], _ => rfl
  | (a, c) :: l, n => by
      have := advSum_phasesFrom l (n + c)
      simp only [advSum] at this
      simp [advSum, Plan.phasesFrom, this]

/-- Pairing two lists drops no more than it should: the first components add up to at most the sum
    of the first list. -/
theorem sum_zip_fst : ∀ (as cs : List Nat), ((as.zip cs).map Prod.fst).sum ≤ as.sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, c :: cs => by
      have := sum_zip_fst as cs
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]; omega

/-- The same for the second list. -/
theorem sum_zip_snd : ∀ (as cs : List Nat), ((as.zip cs).map Prod.snd).sum ≤ cs.sum
  | [], _ => by simp
  | _ :: _, [] => by simp
  | a :: as, c :: cs => by
      have := sum_zip_snd as cs
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]; omega

/-- The challenges of every phase are among the first ones, `n` and all those of the list. -/
theorem phasesFrom_le : ∀ (l : List (Nat × Nat)) (n : Nat), ∀ u ∈ Plan.phasesFrom n l,
    u.challengeOffset + u.numChallenges ≤ n + (l.map Prod.snd).sum
  | [], _, u, hu => by simp [Plan.phasesFrom] at hu
  | (a, c) :: l, n, u, hu => by
      simp only [Plan.phasesFrom, List.mem_cons, List.map_cons, List.sum_cons] at hu ⊢
      rcases hu with rfl | hu
      · dsimp only; omega
      · have := phasesFrom_le l (n + c) u hu; omega

variable (p : Plan)

/-- The transcript has at most the plan's advice commitments. -/
theorem trAdvices_le : p.transcript.totalAdvices ≤ p.layout.totalAdvices := by
  show advSum (Plan.phasesFrom 0 _) ≤ _
  rw [advSum_phasesFrom]
  exact sum_zip_fst _ _

/-- Every user challenge is below `THETA_MPTR`. -/
theorem trChallenges_le : ∀ u ∈ p.transcript.userPhases,
    u.challengeOffset + u.numChallenges ≤ p.layout.userChallenges := by
  intro u hu
  have h1 := phasesFrom_le _ _ u hu
  have h2 := sum_zip_snd (p.protocol.advicePhases.map List.length)
    (p.protocol.challengePhases.map List.length)
  have h3 : p.layout.userChallenges = (p.protocol.challengePhases.map List.length).sum :=
    List.length_flatten
  omega

/-- The buffer holds any other run: the bound for the whole proof at once. -/
theorem transcriptWords_total (q : LayoutPlan) :
    73 + 4 * q.commitmentG1s + q.numEvals + q.numPointSets ≤ q.transcriptWords := by
  simp only [LayoutPlan.transcriptWords, g1Bytes]; omega

/-- The buffer holds the instances with the first phase. -/
theorem transcriptWords_initial (q : LayoutPlan) :
    38 + q.numInstances + 4 * q.userAdvices.headD 0 ≤ q.transcriptWords := by
  simp only [LayoutPlan.transcriptWords, g1Bytes]; omega

/-- `VK_MPTR` is after the buffer. -/
theorem transcriptEnd_le (q : LayoutPlan) : q.low + 32 * q.transcriptWords ≤ q.vkMptr := by
  simp only [LayoutPlan.vkMptr, List.foldl, LayoutPlan.transcriptEnd]; omega

/-- **With at most 67 public inputs the first run fits**, whatever the phases: the bound for the
    whole proof has 64 words to spare and counts the opening's two points. No circuit of the corpus
    has more than 37. -/
theorem FirstRunFits.of_ni (h : p.ni ≤ 67) : FirstRunFits p := by
  have h1 := firstRun_le p.transcript.userPhases (6 + p.ni)
  have h2 : advSum p.transcript.userPhases ≤ _ := trAdvices_le p
  have h3 := transcriptWords_total p.layout
  simp only [LayoutPlan.commitmentG1s] at h3
  simp only [FirstRunFits]; omega

/-- **With one advice phase, or a challenge after the first, the first run fits**, whatever the
    number of public inputs: the planner's bound for this run is then right. -/
theorem FirstRunFits.of_head (h : p.protocol.advicePhases.length ≤ 1 ∨
    ∃ c cs, p.protocol.challengePhases = c :: cs ∧ c ≠ []) : FirstRunFits p := by
  have h2 := transcriptWords_initial p.layout
  have hni : p.layout.numInstances = p.ni := rfl
  have hu : p.layout.userAdvices = p.protocol.advicePhases.map List.length := rfl
  rw [hni, hu] at h2
  simp only [FirstRunFits, Plan.transcript]
  generalize p.protocol.advicePhases = as at *
  generalize p.protocol.challengePhases = cs at *
  match as, cs with
  | [], _ => simp only [List.map_nil, List.zip_nil_left, Plan.phasesFrom, firstRun]; omega
  | _ :: _, [] => simp only [List.map_nil, List.zip_nil_right, Plan.phasesFrom, firstRun]; omega
  | a :: as, c :: cs =>
      simp only [List.map_cons, List.headD_cons] at h2
      simp only [List.map_cons, List.zip_cons_cons, Plan.phasesFrom, firstRun]
      split
      · next h0 =>
        have h0' : c = [] := List.length_eq_zero_iff.mp h0
        rcases h with h | ⟨c', cs', he, hc⟩
        · have : as = [] := List.length_eq_zero_iff.mp (by simpa using h)
          subst this
          simp only [List.map_nil, List.zip_nil_left, Plan.phasesFrom, firstRun]; omega
        · cases he; exact absurd h0' hc
      · omega

/-- What a plan was built from: its input, and the lists of the input's key. -/
theorem Plan.of_ok {I : GenInput} {q : QuotientSizes} {p : Plan} (h : Plan.of I q = .ok p) :
    p.input = I ∧ p.protocol = ProtocolPlan.ofKey I.vk (Halo2.Features.of I.render) := by
  simp only [Plan.of, bind, Except.bind] at h
  split at h
  · cases h
  · next P hP =>
    split at h
    · cases h
    · cases h
      refine ⟨rfl, ?_⟩
      simp only [ProtocolPlan.of, bind, Except.bind] at hP
      split at hP
      · cases hP
      · split at hP
        · cases hP
        · split at hP
          · cases hP
          · cases hP; rfl

/-- **The same as a condition on the input**: the conjunct that `Supported` needs. A plan's first
    run fits if there are at most 67 public inputs, or a single advice phase, or a challenge of the
    first phase. -/
theorem FirstRunFits.of_input {I : GenInput} {q : QuotientSizes} (hp : Plan.of I q = .ok p)
    (h : I.ni ≤ 67 ∨ I.vk.cs.phases.length ≤ 1 ∨ phaseChallenges I.vk.cs ⟨0⟩ ≠ []) :
    FirstRunFits p := by
  obtain ⟨rfl, h2⟩ := Plan.of_ok hp
  rcases h with h | h | h
  · exact FirstRunFits.of_ni p h
  · exact FirstRunFits.of_head p (Or.inl (by rw [h2]; simpa [ProtocolPlan.ofKey] using h))
  · refine FirstRunFits.of_head p (Or.inr ?_)
    rw [h2]
    simp only [ProtocolPlan.ofKey, Halo2.ConstraintSystem.phases, List.range_succ_eq_map,
      List.map_cons]
    exact ⟨_, _, rfl, h⟩

/-- **The facts of the transcript hold for a plan.**
    * `hf`: the first run fits the buffer (see `FirstRunFits`; it follows from `FirstRunFits.of_ni`
      or `FirstRunFits.of_head`).
    * `hc`: the calldata is shorter than `2^64` bytes (`Sized.calldata`). -/
theorem TrFacts.of_plan (hf : FirstRunFits p)
    (hc : 0x84 + p.layout.proofLen + 32 * p.ni < 2 ^ 64) :
    TrFacts p.layout.mainMap p.transcript := by
  have a1 := trAdvices_le p
  have a2 := trChallenges_le p
  have a3 := transcriptWords_total p.layout
  have a4 := transcriptEnd_le p.layout
  have a5 : 32 ≤ p.layout.payloadWords := by
    show 32 ≤ vkHeaderWords + _ + _ + _ + _
    simp only [vkHeaderWords]; omega
  have hb : trComs p.transcript ≤ p.layout.commitmentG1s := by
    show p.transcript.totalAdvices + p.layout.numLookups + p.layout.numPermutationZs +
      p.layout.totalHelpers + p.layout.numLookups + p.layout.numTrashcans +
      p.layout.numQuotients ≤ _
    simp only [LayoutPlan.commitmentG1s]; omega
  have hl : p.transcript.proofLen ≤ p.layout.proofLen := by
    show 128 * trComs p.transcript + 32 * p.layout.numEvals + 128 +
      32 * p.layout.numPointSets + 128 ≤ _
    simp only [LayoutPlan.proofLen, g1Bytes]; omega
  have b1 : p.layout.mainMap.sel = p.layout.challengeMptr + 32 * p.layout.userChallenges +
      32 * 220 + 32 * p.layout.numEvals + 128 * p.layout.commitmentG1s := rfl
  have b2 : p.layout.challengeMptr = p.layout.vkMptr + 32 * p.layout.payloadWords := rfl
  have hin : ∀ i n, 32 * i + 32 * n ≤ 32 * p.layout.userChallenges + 32 * 220 +
      32 * p.layout.numEvals + 128 * p.layout.commitmentG1s →
      InData p.layout.mainMap (p.layout.challengeMptr + 32 * i) n := by
    intro i n h
    refine ⟨Nat.le_add_right _ _, ?_, by rw [b1]; omega⟩
    show (p.layout.challengeMptr + 32 * i - p.layout.challengeMptr) % 32 = 0
    omega
  have hin' : ∀ a i n, a = p.layout.challengeMptr + 32 * i → 32 * i + 32 * n ≤
      32 * p.layout.userChallenges + 32 * 220 + 32 * p.layout.numEvals +
      128 * p.layout.commitmentG1s → InData p.layout.mainMap a n := fun a i n e h => e ▸ hin i n h
  have t (w : Nat) : p.layout.thetaMptr + 32 * w =
      p.layout.challengeMptr + 32 * (p.layout.userChallenges + w) := by
    simp only [LayoutPlan.thetaMptr]; omega
  exact
    { tm := rfl
      ch := rfl
      digest := ⟨rfl, by show p.layout.vkMptr + 32 ≤ p.layout.challengeMptr; omega⟩
      first := by
        show p.layout.low + 32 * firstRun (6 + p.ni) p.transcript.userPhases ≤ p.layout.vkMptr
        simp only [FirstRunFits] at hf; omega
      buf := by
        show p.layout.low + 32 * (1 + 4 * trComs p.transcript + p.layout.numEvals +
          p.layout.numPointSets) ≤ p.layout.vkMptr
        omega
      user := fun u hu => by
        have := a2 u hu
        rw [b1]; show p.layout.challengeMptr + _ ≤ _; omega
      theta := hin' _ _ _ (t 0) (by omega)
      comms := hin' p.layout.commsBase (p.layout.userChallenges + 220 + p.layout.numEvals) _
        (by show p.layout.challengeMptr + 32 * p.layout.userChallenges + 32 * 220 +
              32 * p.layout.numEvals = _; omega) (by omega)
      evals := hin' _ _ _ (t 220) (by show _ + 32 * p.layout.numEvals ≤ _; omega)
      fCom := hin' _ _ _ (t 10) (by omega)
      pi := hin' _ _ _ (t 14) (by omega)
      qCptr := hin' _ _ _ (t 201) (by omega)
      inst := by
        show proofCptr + p.layout.proofLen + 32 + 32 * p.ni < 2 ^ 256
        simp only [proofCptr]; omega
      proof := by
        show proofCptr + p.transcript.proofLen < 2 ^ 256
        simp only [proofCptr]; omega }

end Midfall.Proofs.Coverage
