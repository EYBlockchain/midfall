import Midfall.Proofs.Algebra.Stages.Entry.Key
import Midfall.Proofs.Algebra.Stages.Transcript.Names

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Frames: the transcript and its neighbours

## Purpose
The transcript is the second section. It must keep the key and the accumulator's points, which are
in memory before it. What the Lagrange block, which comes next, must keep is where the transcript
left it: this file has the two facts about addresses for it, and shows that the planner's bound on
the length of the Lagrange table is sharp. Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `transcriptW_key`: the transcript keeps the key.
* `transcriptW_acc`: the transcript keeps the accumulator's points.
* `comRef_ge`, `datIx_ge`: the commitments and evaluations of the proof are at word 220 after
  `THETA_MPTR` or later.
* `lagrange_reaches_qEvalCptr`: **with 175 denominators the Lagrange table destroys a word that the
  transcript left.** With fewer it does not (`chainFrames`, `Stages/Glue/ChainFrames.lean`).

## Proof strategy
Every slot of a relation against every part of the set of slots written: the regions differ, or the
positions in `data` do (`datIx_theta`, `slotIx_word`).

## Assumptions
None.

## Not covered
The sections after the Lagrange block.

## References
docs/STAGES.md §3; docs/contract-improvements.md (F1).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Gen (Plan ProtocolPlan ThetaSlot)

variable {G : Type} [Group G] {g1 : G1Codec G} {env : ExecEnv} {p : Plan}

omit [Group G] in
/-- **The transcript keeps the key.** Every slot of `RepKey` is in the region `vk`, and
    the section writes `tr` and `data` only. No check of the planner is needed: the names differ.
    That the regions do not overlap in memory is the check of the block. It is needed: the memory
    map can leave too little room for the buffer, and then the check refuses the block (evaluated on
    24 advice columns, 23 of them in a phase after one without challenges, and 300 inputs). -/
theorem transcriptW_key {G₂ : Type} [Inv G₂] (c₂ : G2Enc G₂) (gen : G)
    (params : ParamsVerifierKZG G G₂) (vk : VerifyingKey (Fr r) G) (c : Midfall.Gen.QuotientCode) :
    Stable (transcriptW p) (RepKey g1 c₂ gen params p vk c) := fun σ σ' h hk =>
  hk.of_vk fun i => h _ (by
    rintro (⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | h | ⟨_, _, h⟩) <;>
      exact absurd (Slot.mem.inj h).1 (by decide))

omit [Group G] in
/-- **The transcript keeps the accumulator's points** (words 18 to 25 after
    `THETA_MPTR`; it writes the words 0 to 17, 201, and from 220 on). Arithmetic, no check of the
    planner. -/
theorem transcriptW_acc (o : Option (G × G)) : Stable (transcriptW p) (RepAcc g1 p o) := by
  intro σ σ' h hk
  rcases o with _ | ⟨L, R⟩
  · trivial
  have e : ∀ w, 18 ≤ w → w < 26 → σ' (.mem "data" (p.layout.userChallenges + w)) =
      σ (.mem "data" (p.layout.userChallenges + w)) := fun w h1 h2 => h _ (by
    have hE : datIx p p.layout.evalsMptr = p.layout.userChallenges + 220 := datIx_theta p 220
    have hQ : datIx p (p.layout.window .qEvalCptr) = p.layout.userChallenges + 201 :=
      datIx_theta p 201
    have hF : slotIx p .fCom = p.layout.userChallenges + ThetaSlot.word .fCom := slotIx_word p _
    have hP : slotIx p .pi = p.layout.userChallenges + ThetaSlot.word .pi := slotIx_word p _
    have hf : ThetaSlot.word .fCom + 4 ≤ 18 := by decide
    have hp : ThetaSlot.word .pi + 4 ≤ 18 := by decide
    rintro (⟨_, _, _, _, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | ⟨i, hi, h⟩ | h | ⟨i, hi, h⟩)
    · exact absurd (Slot.mem.inj h).1 (by decide)
    all_goals
      have h := (Slot.mem.inj h).2
      omega)
  have hl : slotIx p .accLhs = p.layout.userChallenges + 18 := slotIx_word p _
  have hr : slotIx p .accRhs = p.layout.userChallenges + 22 := slotIx_word p _
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · have := hk.1 j hj
    rw [hl, Nat.add_assoc] at this ⊢
    exact (e _ (by omega) (by omega)).trans this
  · have := hk.2 j hj
    rw [hr, Nat.add_assoc] at this ⊢
    exact (e _ (by omega) (by omega)).trans this

/-- **Every commitment of the proof is stored after the evaluations.** The two kinds that `comRef`
    puts into the key are not commitments of the proof. -/
theorem comRef_ge {c : CommitSlot} (hc : c ∈ p.protocol.commitments) {a : ℕ}
    (ha : Midfall.Gen.comRef p.layout p.protocol (some c) = .point a) :
    p.layout.evalsMptr ≤ a := by
  have key : ∀ {b : ℕ}, ComRef.point b = .point a → p.layout.evalsMptr ≤ b →
      p.layout.evalsMptr ≤ a := fun h h' => by cases h; exact h'
  have h0 : p.layout.evalsMptr ≤ p.layout.commsBase := Nat.le_add_right _ _
  have h1 : p.layout.commsBase ≤ p.layout.lookupMBase := Nat.le_add_right _ _
  have h2 : p.layout.lookupMBase ≤ p.layout.permZBase := Nat.le_add_right _ _
  have h3 : p.layout.permZBase ≤ p.layout.lookupHelperBase := Nat.le_add_right _ _
  have h4 : p.layout.lookupHelperBase ≤ p.layout.lookupZBase := Nat.le_add_right _ _
  have h5 : p.layout.lookupZBase ≤ p.layout.trashcanBase := Nat.le_add_right _ _
  simp only [ProtocolPlan.commitments, List.mem_append, List.mem_map] at hc
  rcases hc with (((⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) | ⟨i, _, rfl⟩) | h) | ⟨i, _, rfl⟩
  · exact key ha (by omega)
  · exact key ha (by omega)
  · exact key ha (by omega)
  · obtain ⟨_, _, ⟨_, _, rfl⟩ | rfl⟩ := mem_lookupComs h
    · exact key ha (by omega)
    · exact key ha (by omega)
  · exact key ha (by omega)

/-- An address after the evaluations' is a word from 220 after `THETA_MPTR` on. -/
theorem datIx_ge {a : ℕ} (h : p.layout.evalsMptr ≤ a) :
    p.layout.userChallenges + 220 ≤ datIx p a := by
  have h : p.layout.challengeMptr + 32 * p.layout.userChallenges + 32 * 220 ≤ a := h
  show _ ≤ (a - p.layout.challengeMptr) / 32
  omega

/-- **With 175 denominators the Lagrange table has the word of `Q_EVAL_CPTR_MPTR`**, where the
    transcript left the position of the evaluations at `x3`. For every plan. So the bound of the
    planner (`PlanError.lagrangeTable`, `LagrFits`) is sharp: without it the third frame of
    `chainFrames` (`Stages/Glue/ChainFrames.lean`) is false (docs/contract-improvements.md, F1). -/
theorem lagrange_reaches_qEvalCptr (h : 175 ≤ p.lagrange.den) :
    lagrangeW p (.mem "data" (datIx p (p.layout.window .qEvalCptr))) := by
  refine .inl ⟨175, le_max_of_le_left h, ?_⟩
  have h1 : datIx p (p.layout.window .qEvalCptr) = p.layout.userChallenges + 201 := by
    show (p.layout.challengeMptr + 32 * p.layout.userChallenges + 32 * 201 -
      p.layout.challengeMptr) / 32 = _
    omega
  have h2 : p.lagrange.tab 175 = p.layout.userChallenges + 201 := by
    show (p.layout.challengeMptr + 32 * p.layout.userChallenges + 32 * 26 -
      p.layout.challengeMptr) / 32 + 175 = _
    omega
  rw [h1, h2]

end Midfall.Proofs.Algebra.Stages
