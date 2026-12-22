import Midfall.Proofs.Algebra.Stages.Transcript.Lists

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Shape: where the transcript section writes

## Purpose
The parts of the transcript section write places that do not overlap. This file has the positions of
all places as linear expressions in the counts of the plan, so that every such fact is a linear
inequality. Layer: algebra (SPEC §10), part 1.

## Main definitions
* `TpShape tp u`: **the positions of a transcript plan** whose circuit has `u` user challenges.
* The tactic `slots`: closes "this part does not write that word of `data`".

## Main statements
* `shape_of`: every plan has these positions.
* `transcript_challenges`, `transcript_advices`: the counts of the phases, when the phases fit.
* `phasesFrom_map`: the plan's phases have the sizes that the typed walk uses.
* `TraceAt.keep`, `BodyAt.keep`: what the first two large parts left stays, when the words of
  `data` stay where these parts wrote.

## Proof strategy
The addresses of `Midfall.Gen.LayoutPlan` are sums; the word of an address is their difference to
`CHALLENGE_MPTR`, divided by 32.

## Assumptions
None. `PhasesFit` is a hypothesis: the two lists of phases of the plan have the same length.

## Not covered
Overlaps of the regions in memory: they are a check of the block, not a fact of the plan.

## References
`Midfall/Gen/MemoryMap.lean`; `Midfall/Gen/Plan/Blocks.lean` (`Plan.transcript`); Rust
`proofs/solidity-verifier/src/lowering/layout/memory.rs:667-756`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir
open Midfall.Gen (Plan ThetaSlot)

/-! ### Words of `data` in the sets of slots -/

/-- No word of `data` is in the buffer. -/
theorem trW_data (t q : ℕ) : TrW t (.mem "data" q) ↔ False := by
  refine iff_false_intro ?_
  rintro ⟨j, -, e⟩
  simp at e

/-- The words of `data` in a stretch of it. -/
theorem dataW_data (i n q : ℕ) : DataW i n (.mem "data" q) ↔ i ≤ q ∧ q < i + n := by
  constructor
  · rintro ⟨j, hj, e⟩
    simp only [Slot.mem.injEq, true_and] at e
    omega
  · exact fun h => ⟨q - i, by omega, by congr 1; omega⟩

/-- **"This part does not write that word of `data`"**: the sets of slots become linear
    inequalities. The positions must be in the context (`TpShape`). -/
macro "slots" : tactic => `(tactic| (
  simp only [trW_data, dataW_data, and_false, exists_false, false_or, or_false, not_false_eq_true];
  try omega))

/-! ### The positions -/

/-- **The positions of a transcript plan**, in words of `data`; `u` is the number of the circuit's
    challenges, which are the first words. After them the ten named challenges, `f_com`, `pi`; at
    word 201 from there the position of the evaluations at `x3`; from word 220 the evaluations and
    the commitments, section by section. -/
structure TpShape (tp : TranscriptPlan) (u : ℕ) : Prop where
  /-- The named challenges. -/
  ch : ∀ k, tp.chIdx k = u + k
  /-- The offsets of the phases' challenges. -/
  offs : OffsetsFrom 0 tp.userPhases
  /-- `f_com`. -/
  fCom : tp.dIx tp.fComMptr = u + 10
  /-- `pi`. -/
  pi : tp.dIx tp.piMptr = u + 14
  /-- The position of the evaluations at `x3`. -/
  qCptr : tp.dIx tp.qEvalCptrMptr = u + 201
  /-- The evaluations. -/
  evals : tp.dIx tp.reversedEvalsMptr = u + 220
  /-- The advice commitments. -/
  adv : tp.dIx tp.commsMptrBase = u + 220 + tp.numEvals
  /-- The multiplicities. -/
  ms : tp.dIx tp.lookupMBase = tp.dIx tp.commsMptrBase + 4 * tp.totalAdvices
  /-- The permutation products. -/
  zs : tp.dIx tp.permZBase = tp.dIx tp.lookupMBase + 4 * tp.numLookups
  /-- The helpers. -/
  hs : tp.dIx tp.lookupHelperBase = tp.dIx tp.permZBase + 4 * tp.numPermutationZs
  /-- The running sums. -/
  sums : tp.dIx tp.lookupZBase = tp.dIx tp.lookupHelperBase + 4 * tp.totalHelpers
  /-- The trash commitments. -/
  trash : tp.dIx tp.trashcanBase = tp.dIx tp.lookupZBase + 4 * tp.numLookups
  /-- The limbs. -/
  limbs : tp.dIx tp.quotientBase = tp.dIx tp.trashcanBase + 4 * tp.numTrashcans

/-- The offsets of the plan's phases are the numbers of challenges before them. -/
theorem offsetsFrom_phases : ∀ (n : ℕ) (l : List (ℕ × ℕ)), OffsetsFrom n (Plan.phasesFrom n l)
  | _, [] => trivial
  | n, (_, c) :: l => ⟨rfl, offsetsFrom_phases (n + c) l⟩

/-- **The plan's phases have the sizes of the typed walk.** -/
theorem phasesFrom_map : ∀ (n : ℕ) (l : List (ℕ × ℕ)),
    (Plan.phasesFrom n l).map (fun u => (u.adviceCount, u.numChallenges)) = l
  | _, [] => rfl
  | n, (a, c) :: l => congrArg ((a, c) :: ·) (phasesFrom_map (n + c) l)

/-- The sum of the second components of the plan's phases: when there is one list of challenges for
    each list of advice columns, all challenges. -/
theorem phases_challenges {as cs : List ℕ} (h : cs.length ≤ as.length) (n : ℕ) :
    ((Plan.phasesFrom n (as.zip cs)).map UserPhase.numChallenges).sum = cs.sum := by
  have := congrArg (List.map Prod.snd) (phasesFrom_map n (as.zip cs))
  rw [List.map_map, List.map_snd_zip h] at this
  exact congrArg List.sum this

/-- The same for the first components and the advice columns. -/
theorem phases_advices {as cs : List ℕ} (h : as.length ≤ cs.length) (n : ℕ) :
    ((Plan.phasesFrom n (as.zip cs)).map UserPhase.adviceCount).sum = as.sum := by
  have := congrArg (List.map Prod.fst) (phasesFrom_map n (as.zip cs))
  rw [List.map_map, List.map_fst_zip h] at this
  exact congrArg List.sum this

/-- The transcript plan has as many user challenges as the memory map. -/
theorem transcript_challenges {p : Plan} (hp : PhasesFit p) :
    p.transcript.numUserChallenges = p.layout.userChallenges := by
  have h := phases_challenges (as := p.protocol.advicePhases.map List.length)
    (cs := p.protocol.challengePhases.map List.length)
    (by rw [List.length_map, List.length_map]; exact hp.ge) 0
  exact h.trans List.length_flatten.symm

/-- The transcript plan has as many advice commitments as the memory map. -/
theorem transcript_advices {p : Plan} (hp : PhasesFit p) :
    p.transcript.totalAdvices = p.protocol.advicePhases.flatten.length := by
  have h := phases_advices (as := p.protocol.advicePhases.map List.length)
    (cs := p.protocol.challengePhases.map List.length)
    (by rw [List.length_map, List.length_map]; exact hp.le) 0
  exact h.trans List.length_flatten.symm

/-- **Every plan has these positions.** Used by the three large parts. That the plan's `u` is also
    the number of challenges of its phases is `transcript_challenges`. -/
theorem shape_of (p : Plan) : TpShape p.transcript p.layout.userChallenges := by
  -- the word of an address counted from `CHALLENGE_MPTR`
  have hw : ∀ a w, a = p.layout.challengeMptr + 32 * w → p.transcript.dIx a = w := by
    rintro _ w rfl
    show (p.layout.challengeMptr + 32 * w - p.layout.challengeMptr) / 32 = w
    omega
  have hθ : p.transcript.thetaMptr = p.layout.challengeMptr + 32 * p.layout.userChallenges := rfl
  have hE : p.transcript.reversedEvalsMptr = p.transcript.thetaMptr + 32 * 220 := rfl
  have hA : p.transcript.commsMptrBase = p.transcript.reversedEvalsMptr +
    32 * p.transcript.numEvals := rfl
  have b1 : p.transcript.lookupMBase = p.transcript.commsMptrBase +
    128 * p.transcript.totalAdvices := rfl
  have b2 : p.transcript.permZBase = p.transcript.lookupMBase + 128 * p.transcript.numLookups := rfl
  have b3 : p.transcript.lookupHelperBase = p.transcript.permZBase +
    128 * p.transcript.numPermutationZs := rfl
  have b4 : p.transcript.lookupZBase = p.transcript.lookupHelperBase +
    128 * p.transcript.totalHelpers := rfl
  have b5 : p.transcript.trashcanBase = p.transcript.lookupZBase +
    128 * p.transcript.numLookups := rfl
  have b6 : p.transcript.quotientBase = p.transcript.trashcanBase +
    128 * p.transcript.numTrashcans := rfl
  have cA := hw p.transcript.commsMptrBase
    (p.layout.userChallenges + 220 + p.transcript.numEvals) (by omega)
  have c1 := hw p.transcript.lookupMBase (p.layout.userChallenges + 220 + p.transcript.numEvals +
    4 * p.transcript.totalAdvices) (by omega)
  have c2 := hw p.transcript.permZBase (p.layout.userChallenges + 220 + p.transcript.numEvals +
    4 * p.transcript.totalAdvices + 4 * p.transcript.numLookups) (by omega)
  have c3 := hw p.transcript.lookupHelperBase (p.layout.userChallenges + 220 +
    p.transcript.numEvals + 4 * p.transcript.totalAdvices + 4 * p.transcript.numLookups +
    4 * p.transcript.numPermutationZs) (by omega)
  have c4 := hw p.transcript.lookupZBase (p.layout.userChallenges + 220 +
    p.transcript.numEvals + 4 * p.transcript.totalAdvices + 4 * p.transcript.numLookups +
    4 * p.transcript.numPermutationZs + 4 * p.transcript.totalHelpers) (by omega)
  have c5 := hw p.transcript.trashcanBase (p.layout.userChallenges + 220 +
    p.transcript.numEvals + 4 * p.transcript.totalAdvices + 4 * p.transcript.numLookups +
    4 * p.transcript.numPermutationZs + 4 * p.transcript.totalHelpers +
    4 * p.transcript.numLookups) (by omega)
  have c6 := hw p.transcript.quotientBase (p.layout.userChallenges + 220 +
    p.transcript.numEvals + 4 * p.transcript.totalAdvices + 4 * p.transcript.numLookups +
    4 * p.transcript.numPermutationZs + 4 * p.transcript.totalHelpers +
    4 * p.transcript.numLookups + 4 * p.transcript.numTrashcans) (by omega)
  exact
    { ch := fun k => by
        show (p.layout.challengeMptr + 32 * p.layout.userChallenges - p.layout.challengeMptr) / 32 +
          k = _
        omega
      offs := offsetsFrom_phases 0 _
      fCom := datIx_theta p 10
      pi := datIx_theta p 14
      qCptr := datIx_theta p 201
      evals := datIx_theta p 220
      adv := cA
      ms := by omega
      zs := by omega
      hs := by omega
      sums := by omega
      trash := by omega
      limbs := by omega }

/-! ### What the parts left stays -/

section Keep
variable {G : Type} [One G] {g1 : G1Codec G} {tp : TranscriptPlan} {u : ℕ} {σ σ' : Store}

/-- **What the walk up to `y` left stays** when the user challenges, the first five named ones and
    the commitments before the limbs stay. -/
theorem TraceAt.keep (hs : TpShape tp u) (eu : tp.numUserChallenges = u)
    {a : FirstReads (Fr r) G} (h : TraceAt g1 tp a σ)
    (hk : ∀ q, q < u + 5 ∨ (u + 220 + tp.numEvals ≤ q ∧ q < tp.dIx tp.quotientBase) →
      σ' (.mem "data" q) = σ (.mem "data" q)) : TraceAt g1 tp a σ' := by
  obtain ⟨adv, ms, zs, lk, ts, e, l1, l2, l3, l4, l5, l6, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have := hs.ch 0
  have := hs.adv
  have := hs.ms
  have := hs.zs
  have := hs.hs
  have := hs.sums
  have := hs.trash
  have := hs.limbs
  refine ⟨adv, ms, zs, lk, ts, e, l1, l2, l3, l4, l5, l6, h1.keep fun j hj => hk _ (by omega),
    h2.keep fun j hj => hk _ (by omega), h3.keep fun j hj => hk _ (by omega),
    h4.keep (fun j hj => hk _ (by
      have : tp.lookupHelpers.sum = tp.totalHelpers := rfl
      omega)) (fun j hj => hk _ (by
      have : tp.lookupHelpers.length = tp.numLookups := rfl
      omega)), h5.keep fun j hj => hk _ (by omega), h6.keep fun j hj => hk _ (by omega),
    h7.keep fun j hj => hk _ (by simp only [List.length_cons, List.length_nil] at hj; omega)⟩

/-- **What the first half left stays** when also `x`, the limbs and the evaluations stay. -/
theorem BodyAt.keep (hs : TpShape tp u) (eu : tp.numUserChallenges = u)
    {a : FirstReads (Fr r) G} (h : BodyAt g1 tp a σ)
    (hk : ∀ q, q < u + 6 ∨ u + 220 ≤ q → σ' (.mem "data" q) = σ (.mem "data" q)) :
    BodyAt g1 tp a σ' := by
  obtain ⟨t, limbs, h1, e, l1, l2, h2, h3, h4⟩ := h
  have := hs.ch 5
  have := hs.evals
  have := hs.adv
  have := hs.ms
  have := hs.zs
  have := hs.hs
  have := hs.sums
  have := hs.trash
  have := hs.limbs
  exact ⟨t, limbs, h1.keep hs eu fun q hq => hk q (by omega), e, l1, l2,
    h2.keep fun j hj => hk _ (by omega), (hk _ (by omega)).trans h3,
    h4.keep fun j hj => hk _ (by omega)⟩

end Keep

end Midfall.Proofs.Algebra.Stages
