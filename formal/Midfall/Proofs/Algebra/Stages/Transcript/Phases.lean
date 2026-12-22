import Midfall.Proofs.Algebra.Stages.Transcript.Steps
import Midfall.Proofs.Algebra.Stages.Transcript.Lists

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Phases: the user phases

## Purpose
Each user phase of the circuit has advice commitments, then challenges. The code prints a loop for
the commitments of each phase and one squeeze for each challenge. This file proves that together
they do the typed step `phasesT`, for every list of phases. Layer: algebra (SPEC §10), part 1.

## Main definitions
None.

## Main statements
* `squeezes_step`: the challenges of one phase.
* `phases_step`: the phases from any point on.
* `phases_walk`: **the user phases**: the commitments of all phases are together from
  `ADVICE_COMMS_MPTR_BASE` on, the challenges of all phases from `CHALLENGE_MPTR` on.

## Proof strategy
Induction on the list of phases. The variable `advice_walk` stays bound (`Done.keeps`); its value is
not used, because the slot of each write is in the code. Inside a phase, a second induction on the
number of challenges: only the first squeeze hashes the commitments. A phase without challenges
leaves the buffer as it is (`phaseTops`).

## Assumptions
None. `TrCtx`, the offsets of the phases and "the challenges end before the commitments" are
hypotheses; both are proved from the plan in `Transcript/Parts.lean`.

## Not covered
Nothing of this part.

## References
`Midfall/Ir/Blocks/Transcript/Segment.lean` (`phasesPC`); template
`templates/partials/verifier/TranscriptProofParser.yul:105-129`; Rust
`proofs/src/plonk/verifier.rs:105-150`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra

variable {G : Type} [Group G] {g1 : G1Codec G} {H : Halo2.Hash} {C : Ctx} {env : ExecEnv}
  {tp : TranscriptPlan}

/-- **The `c` challenges of one phase**, in the words from `o` on. `a j` is the address of the
    `j`-th. The first squeeze hashes `w` words, each other one hashes the digest before it. -/
theorem squeezes_step (cx : TrCtx g1 H C env tp) (ω : Oracle) : ∀ (c : ℕ) (a : ℕ → PExpr)
    (o w : ℕ) {s s' : Sponge (Fr r) G} {V : Vars} {σ : Store} {l : List (Fr r)},
    AtWalk g1 env tp s w V σ → (timesT (squeezeT H) c).run s = some (l, s') →
    ∃ V' σ', semL C env ω ((List.range c).map fun j =>
        (sqCallPC (a j) tp.transcriptMptr (if j = 0 then w else 1) (o + j) "data").toACode) V σ =
          .next V' σ' ∧
      Done g1 env tp (fun k => TrW 1 k ∨ DataW o c k) s' (if c = 0 then w else 1) V σ V' σ' ∧
      l.length = c ∧ WordsAt o l σ'
  | 0, a, o, w, s, s', V, σ, l, h, hr => by
      cases hr
      exact ⟨V, σ, rfl, ⟨h, fun _ h => h, fun _ _ => rfl⟩, rfl, fun k hk => absurd hk (by simp)⟩
  | c + 1, a, o, w, s, s', V, σ, l, h, hr => by
      rw [timesT, StateT.run_bind] at hr
      obtain ⟨⟨x, s₁⟩, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
      rw [StateT.run_bind] at hr
      obtain ⟨⟨l', s₂⟩, h2, hr⟩ := Option.bind_eq_some_iff.mp hr
      cases hr
      obtain ⟨V₁, σ₁, m₁, d₁, e₁⟩ := squeeze_step cx ω (a 0) o h h1
      obtain ⟨V₂, σ₂, m₂, d₂, hl, hw⟩ := squeezes_step cx ω c (fun j => a (j + 1)) (o + 1) 1
        d₁.at_ h2
      refine ⟨V₂, σ₂, ?_, ?_, congrArg (· + 1) hl, .cons ?_ hw⟩
      · rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine (semL_cons_next _ m₁).trans ?_
        rw [← m₂]
        congr 1
        refine List.map_congr_left fun j _ => ?_
        simp only [Function.comp, ite_self, Nat.succ_ne_zero, ite_false, Nat.succ_eq_add_one]
        rw [show o + (j + 1) = o + 1 + j by omega]
      · rw [ite_self] at d₂
        refine d₁.trans d₂ ?_
        rintro k ((h | ⟨j, hj, e⟩) | (h | ⟨j, hj, e⟩))
        · exact .inl h
        · exact .inr ⟨j, by omega, e⟩
        · exact .inl h
        · exact .inr ⟨j + 1, by omega, by rw [e]; congr 1; omega⟩
      · rw [d₂.frame, e₁]
        rintro (⟨j, -, e⟩ | ⟨j, -, e⟩)
        · simp at e
        · simp only [Slot.mem.injEq, true_and] at e; omega

/-- **The phases from any point on**: the buffer is filled up to word `tw`, the next commitment goes
    to word `a` of `data` and the next challenge to word `o`. -/
theorem phases_step (cx : TrCtx g1 H C env tp) (ω : Oracle) : ∀ (us : List UserPhase)
    (i tw a o : ℕ) {s s' : Sponge (Fr r) G} {V : Vars} {σ : Store} {res : List G × List (Fr r)},
    1 ≤ tw → OffsetsFrom o us → o + (us.map UserPhase.numChallenges).sum ≤ a →
    AtWalk g1 env tp s tw V σ → (look V "advice_walk").isSome →
    (phasesT g1 H (us.map fun u => (u.adviceCount, u.numChallenges))).run s = some (res, s') →
    ∃ V' σ', semL C env ω (toACodeL (phasesPC tp i tw a us)) V σ = .next V' σ' ∧
      Done g1 env tp (fun k => (∃ t ∈ phaseTops tw us, TrW t k) ∨
        DataW o (us.map UserPhase.numChallenges).sum k ∨
        DataW a (4 * (us.map UserPhase.adviceCount).sum) k) s' (phasesEnd tw us) V σ V' σ' ∧
      res.1.length = (us.map UserPhase.adviceCount).sum ∧
      res.2.length = (us.map UserPhase.numChallenges).sum ∧
      PtsAt g1 a res.1 σ' ∧ WordsAt o res.2 σ'
  | [], i, tw, a, o, s, s', V, σ, res, _, _, _, h, _, hr => by
      cases hr
      exact ⟨V, σ, rfl, ⟨h, fun _ h => h, fun _ _ => rfl⟩, rfl, rfl,
        fun k hk => absurd hk (by simp), fun k hk => absurd hk (by simp)⟩
  | u :: us, i, tw, a, o, s, s', V, σ, res, htw, ho, hd, h, hwk, hr => by
      simp only [List.map_cons, List.sum_cons] at hd hr ⊢
      obtain ⟨rfl, ho⟩ := ho
      obtain ⟨⟨adv, s₁⟩, h1, hr⟩ := Option.bind_eq_some_iff.mp hr
      dsimp only at hr
      obtain ⟨⟨ch, s₂⟩, h2, hr⟩ := Option.bind_eq_some_iff.mp hr
      dsimp only at hr
      obtain ⟨⟨r', s₃⟩, h3, hr⟩ := Option.bind_eq_some_iff.mp hr
      cases hr
      obtain ⟨V₁, σ₁, m₁, d₁, hl₁, p₁⟩ := g1Loop_step cx ω a (by decide) h hwk h1
      obtain ⟨V₂, σ₂, m₂, d₂, hl₂, w₂⟩ := squeezes_step cx ω u.numChallenges
        (fun j => padd (pn "CHALLENGE_MPTR" tp.challengeMptr) (ph (32 * (u.challengeOffset + j))))
        u.challengeOffset _ d₁.at_ h2
      obtain ⟨V₃, σ₃, m₃, d₃, hl₃, hl₃', p₃, w₃⟩ := phases_step cx ω us (i + 1) _
        (a + 4 * u.adviceCount) _ (by split <;> omega) ho (by omega) d₂.at_
        (d₂.keeps _ (d₁.keeps _ hwk)) h3
      -- what the challenges and the later phases do not write
      have k₂ : ∀ j < 4 * adv.length, σ₂ (.mem "data" (a + j)) = σ₁ (.mem "data" (a + j)) :=
        fun j hj => d₂.frame _ (by
          rintro (⟨j, -, e⟩ | ⟨j', hj', e⟩)
          · simp at e
          · simp only [Slot.mem.injEq, true_and] at e; omega)
      have k₃ : ∀ q, (q < u.challengeOffset + u.numChallenges ∨
          (a ≤ q ∧ q < a + 4 * u.adviceCount)) → σ₃ (.mem "data" q) = σ₂ (.mem "data" q) :=
        fun q hq => d₃.frame _ (by
          rintro (⟨t, -, j, -, e⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩)
          · simp at e
          · simp only [Slot.mem.injEq, true_and] at e; omega
          · simp only [Slot.mem.injEq, true_and] at e; omega)
      refine ⟨V₃, σ₃, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [phasesPC, toACodeL_append]
        refine (semL_append_next _ (semL_cons_next _ m₁ |>.trans ?_)).trans m₃
        rw [← m₂]
        congr 1
        exact toACodeL_map _ _
      · refine (d₁.trans d₂ (W'' := fun k => TrW (tw + 4 * u.adviceCount) k ∨
          DataW a (4 * u.adviceCount) k ∨ DataW u.challengeOffset u.numChallenges k) ?_).trans d₃ ?_
        · rintro k ((h | h) | (⟨j, hj, e⟩ | h))
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inl ⟨j, by omega, e⟩
          · exact .inr (.inr h)
        · rintro k ((h | ⟨j, hj, e⟩ | ⟨j, hj, e⟩) | (⟨t, ht, h⟩ | ⟨j, hj, e⟩ | ⟨j, hj, e⟩))
          · exact .inl ⟨_, List.mem_cons_self, h⟩
          · exact .inr (.inr ⟨j, by omega, e⟩)
          · exact .inr (.inl ⟨j, by omega, e⟩)
          · exact .inl ⟨t, List.mem_cons_of_mem _ ht, h⟩
          · exact .inr (.inl ⟨u.numChallenges + j, by omega, by rw [e, Nat.add_assoc]⟩)
          · exact .inr (.inr ⟨4 * u.adviceCount + j, by omega, by rw [e, Nat.add_assoc]⟩)
      · rw [List.length_append, hl₁, hl₃]
      · rw [List.length_append, hl₂, hl₃']
      · exact ((p₁.keep k₂).keep fun j hj => k₃ _ (by omega)).append (by rw [hl₁]; exact p₃)
      · exact (w₂.keep fun j hj => k₃ _ (by omega)).append (by rw [hl₂]; exact w₃)

/-- **The user phases.** The advice commitments of all phases are together from
    `ADVICE_COMMS_MPTR_BASE` on, the challenges of all phases from `CHALLENGE_MPTR` on, both in
    reading order.

    `ho`: the plan's offsets are the numbers of challenges before each phase. `hd`: the challenges
    end before the commitments. Used by `trace_walk_of`. -/
theorem phases_walk (cx : TrCtx g1 H C env tp) (ω : Oracle) (ho : OffsetsFrom 0 tp.userPhases)
    (hd : tp.numUserChallenges ≤ tp.dIx tp.commsMptrBase) :
    WalkStep g1 env tp
      (fun k => (∃ t ∈ phaseTops (6 + tp.numInstances) tp.userPhases, TrW t k) ∨
        DataW 0 tp.numUserChallenges k ∨ DataW (tp.dIx tp.commsMptrBase) (4 * tp.totalAdvices) k)
      (phasesT g1 H (tp.userPhases.map fun u => (u.adviceCount, u.numChallenges)))
      (6 + tp.numInstances) (phasesEnd (6 + tp.numInstances) tp.userPhases)
      (fun a _ σ => a.1.length = tp.totalAdvices ∧ a.2.length = tp.numUserChallenges ∧
        PtsAt g1 (tp.dIx tp.commsMptrBase) a.1 σ ∧ WordsAt 0 a.2 σ)
      (semL C env ω (phasesCode tp)) := by
  intro s a s' V σ h hr
  obtain ⟨V', σ', m, d, h1⟩ := phases_step cx ω tp.userPhases 0 _ (tp.dIx tp.commsMptrBase) 0
    (by omega) ho (by rw [Nat.zero_add]; exact hd)
    (h.cons (x := "advice_walk") (BitVec.ofNat 256 tp.commsMptrBase) (by decide)) rfl hr
  exact ⟨V', σ', (semL_cons_next _ rfl).trans m, d.at_, h1, d.frame⟩

end Midfall.Proofs.Algebra.Stages
