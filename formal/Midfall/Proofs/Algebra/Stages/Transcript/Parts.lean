import Midfall.Proofs.Algebra.Stages.Transcript.Walks
import Midfall.Proofs.Algebra.Stages.Transcript.Phases
import Midfall.Proofs.Algebra.Stages.Transcript.Lookups
import Midfall.Proofs.Algebra.Stages.Transcript.Shape

/-!
# Midfall.Proofs.Algebra.Stages.Transcript.Parts: the three large parts of the section

## Purpose
Between the public data and the closing checks the transcript section has three parts: the walk up
to the challenge `y`, the walk up to the last evaluation, and the reads of the opening argument.
This file proves what each of them computes, and that a later part keeps what an earlier one left.
Layer: algebra (SPEC §10), part 1.

## Main definitions
None. `traceW`, `algebraW` and `openW` (the slots that a part may write) and `TraceAt`, `BodyAt`
and `OpenAt` (what it leaves) are in `Midfall.Proofs.Algebra.Stages.TranscriptCode`.

## Main statements
* `WalkStep.map`, `points_opt`, `lookups_opt`: a change of the result; a section that is printed
  only when it is not empty.
* `trace_walk`: **from the user phases to `y`**.
* `algebra_walk`: **from the limbs to the last evaluation**.
* `open_walk`: **the reads of the opening argument**.
* `parts_stable`: what a part left, a later part keeps.
* `parts_writes`: the parts write only `transcriptW`.

## Proof strategy
A part is a sequence of walks, so its meaning is `WalkStep.bind` once for each of them. Three things
are left: that a walk keeps what the walks before it left, that the slots written are in the part's
set, and that the results together are the relation of the part. The first two are comparisons of
positions: the tactic `slots` turns them into linear arithmetic, with the positions of `TpShape`.
Each part is proved first for any transcript plan with these positions (`…_of`), then for the plan
of a key.

## Assumptions
None. `trace_walk`, `parts_stable` and `parts_writes` have the hypothesis `PhasesFit`: the plan has
a list of challenges for each phase.

## Not covered
* The public data (`Transcript/Head.lean`) and the closing checks (`Transcript/Walks.lean`).
* The points by name: `Transcript/Names.lean`.

## References
docs/STAGES.md §3; `Midfall/Proofs/Algebra/Stages/TranscriptCode.lean` (the code of the parts);
template `templates/partials/verifier/TranscriptProofParser.yul`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Gen (Plan)

/-! ### Rules -/

/-- A shorter prefix of the buffer. -/
theorem TrW.mono {t t' : ℕ} {k : Slot} (h : TrW t k) (ht : t ≤ t') : TrW t' k := by
  obtain ⟨j, hj, e⟩ := h
  exact ⟨j, by omega, e⟩

/-- A shorter stretch of `data`. -/
theorem DataW.mono {i n i' n' : ℕ} {k : Slot} (h : DataW i n k) (h1 : i' ≤ i)
    (h2 : i + n ≤ i' + n') : DataW i' n' k := by
  obtain ⟨j, hj, e⟩ := h
  exact ⟨i - i' + j, by omega, by rw [e]; congr 1; omega⟩

section Rules
variable {G : Type} {g1 : G1Codec G} {env : ExecEnv} {tp : TranscriptPlan}

/-- A step whose result is changed at the end. No code belongs to the change. -/
theorem WalkStep.map {A B : Type} {W : Slot → Prop} {f : SpongeM (Fr r) G A} {w w' : ℕ}
    {O : A → Sponge (Fr r) G → Store → Prop} {m : Meaning} (h : WalkStep g1 env tp W f w w' O m)
    (g : A → B) : WalkStep g1 env tp W (f >>= fun a => Pure.pure (g a)) w w'
      (fun b s σ => ∃ a, O a s σ ∧ b = g a) m := by
  intro s b s' V σ hV hr
  rw [StateT.run_bind] at hr
  obtain ⟨⟨a, s₁⟩, ha, hb⟩ := Option.bind_eq_some_iff.mp hr
  cases hb
  obtain ⟨V', σ', hm, hV', hO, hf⟩ := h s a s₁ V σ hV ha
  exact ⟨V', σ', hm, hV', ⟨a, hO, rfl⟩, hf⟩

end Rules

variable {G : Type} [Group G] {g1 : G1Codec G} {H : Halo2.Hash} {C : Ctx} {env : ExecEnv}
  {tp : TranscriptPlan}

/-- **An optional section of points**: no code is printed when there is none. -/
theorem points_opt (cx : TrCtx g1 H C env tp) (ω : Oracle) (wk cn : String) (base n w : ℕ)
    (hwk : wk ∈ ["lookup_m_walk", "perm_z_walk", "trashcan_walk", "quotient_walk"]) :
    WalkStep g1 env tp (fun k => TrW (w + 4 * n) k ∨ DataW (tp.dIx base) (4 * n) k)
      (timesT (pointT g1) n) w (w + 4 * n)
      (fun l _ σ => l.length = n ∧ PtsAt g1 (tp.dIx base) l σ)
      (semL C env ω (if n = 0 then [] else pointsCode tp wk cn base n w)) := by
  by_cases h : n = 0
  · subst h
    exact (WalkStep.pure []).imp (fun _ h => h) fun a _ σ e => by
      subst e; exact ⟨rfl, fun k hk => absurd hk (by simp)⟩
  · rw [ite_eq_right h]
    exact points_walk cx ω wk cn base n w hwk

/-- **The lookups, or none**: no code is printed when there is no lookup. -/
theorem lookups_opt (cx : TrCtx g1 H C env tp) (ω : Oracle)
    (hd : tp.dIx tp.lookupHelperBase + 4 * tp.totalHelpers ≤ tp.dIx tp.lookupZBase) :
    WalkStep g1 env tp
      (fun k => TrW (1 + 4 * tp.numPermutationZs + 4 * (tp.totalHelpers + tp.numLookups)) k ∨
        DataW (tp.dIx tp.lookupHelperBase) (4 * tp.totalHelpers) k ∨
        DataW (tp.dIx tp.lookupZBase) (4 * tp.numLookups) k)
      (lookupsT g1 tp.lookupHelpers) (1 + 4 * tp.numPermutationZs)
      (1 + 4 * tp.numPermutationZs + 4 * (tp.totalHelpers + tp.numLookups))
      (fun l _ σ => l.length = tp.totalHelpers + tp.numLookups ∧
        LookupsAt g1 (tp.dIx tp.lookupHelperBase) (tp.dIx tp.lookupZBase) tp.lookupHelpers l σ)
      (semL C env ω (if tp.numLookups = 0 then [] else lookupsCode tp)) := by
  by_cases h : tp.numLookups = 0
  · have h0 : tp.lookupHelpers = [] := List.length_eq_zero_iff.mp h
    have h1 : tp.totalHelpers = 0 := by rw [TranscriptPlan.totalHelpers, h0]; rfl
    rw [ite_eq_left h, h1, h, h0]
    exact (WalkStep.pure []).imp (fun _ h => h) fun a _ σ e => by
      subst e; exact ⟨rfl, fun k hk => absurd hk (by simp)⟩
  · rw [ite_eq_right h]
    exact lookups_walk cx ω hd

/-! ### From the user phases to `y` -/

/-- **From the user phases to `y`**, for a transcript plan with the positions of `TpShape` and a
    protocol plan `P` with the same counts. Used by `trace_walk`. -/
theorem trace_walk_of (cx : TrCtx g1 H C env tp) (ω : Oracle) {u : ℕ} (hs : TpShape tp u)
    (eu : tp.numUserChallenges = u) (P : Midfall.Gen.ProtocolPlan)
    (h0 : (P.advicePhases.map List.length).zip (P.challengePhases.map List.length) =
      tp.userPhases.map fun u => (u.adviceCount, u.numChallenges))
    (h1 : P.helpers = tp.lookupHelpers) (h2 : P.permSets = tp.numPermutationZs)
    (h3 : P.trash = tp.numTrashcans) :
    WalkStep g1 env tp (traceW tp) (traceT g1 H P) (6 + tp.numInstances) 1
      (fun a _ σ => TraceAt g1 tp a σ) (semL C env ω (traceCode tp)) := by
  have c0 := hs.ch 0
  have c1 := hs.ch 1
  have c2 := hs.ch 2
  have c3 := hs.ch 3
  have c4 := hs.ch 4
  have ea := hs.adv
  have em := hs.ms
  have ez := hs.zs
  have eh := hs.hs
  have es := hs.sums
  have et := hs.trash
  have hL : tp.lookupHelpers.length = tp.numLookups := rfl
  have hH : tp.lookupHelpers.sum = tp.totalHelpers := rfl
  unfold traceT traceCode
  rw [h0, h1, h2, h3, hL]
  simp only [semL_seqM]
  refine ((phases_walk cx ω hs.offs (by omega)).bind (fun ph =>
    (squeeze_walk cx ω "THETA_MPTR" 0 _).bind (fun θ =>
    (points_opt cx ω "lookup_m_walk" "LOOKUP_M_COMMS_MPTR_BASE" tp.lookupMBase _ 1 (by simp)).bind
      (fun ms =>
    (squeeze_walk cx ω "BETA_MPTR" 1 _).bind (fun β =>
    (squeeze_walk cx ω "GAMMA_MPTR" 2 _).bind (fun γ =>
    (points_opt cx ω "perm_z_walk" "PERM_Z_COMMS_MPTR_BASE" tp.permZBase _ 1 (by simp)).bind
      (fun zs =>
    (lookups_opt cx ω (by omega)).bind (fun lk =>
    (squeeze_walk cx ω "TRASH_CHALLENGE_MPTR" 3 _).bind (fun tr =>
    (points_opt cx ω "trashcan_walk" "TRASHCAN_COMMS_MPTR_BASE" tp.trashcanBase _ 1 (by simp)).bind
      (fun ts =>
    (squeeze_walk cx ω "Y_MPTR" 4 _).map _) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_).imp ?_ ?_
  -- what the later parts do not write, from the last section of points to the phases
  · rintro l _ σ σ' h ⟨e, p⟩
    exact ⟨e, p.keep fun j hj => h _ (by slots)⟩
  · exact fun _ _ σ σ' h e => (h _ (by slots)).trans e
  · rintro l _ σ σ' h ⟨e, p⟩
    exact ⟨e, p.keep (fun j hj => h _ (by slots)) fun j hj => h _ (by slots)⟩
  · rintro l _ σ σ' h ⟨e, p⟩
    exact ⟨e, p.keep fun j hj => h _ (by slots)⟩
  · exact fun _ _ σ σ' h e => (h _ (by slots)).trans e
  · exact fun _ _ σ σ' h e => (h _ (by slots)).trans e
  · rintro l _ σ σ' h ⟨e, p⟩
    exact ⟨e, p.keep fun j hj => h _ (by slots)⟩
  · exact fun _ _ σ σ' h e => (h _ (by slots)).trans e
  · rintro l _ σ σ' h ⟨e, e', p, w⟩
    exact ⟨e, e', p.keep fun j hj => h _ (by slots), w.keep fun j hj => h _ (by slots)⟩
  · -- the slots written
    intro k h
    have top : ∀ t ∈ [1, 1 + 4 * tp.numLookups,
        1 + 4 * tp.numPermutationZs + 4 * (tp.totalHelpers + tp.numLookups),
        1 + 4 * tp.numTrashcans], TrW t k → traceW tp k :=
      fun t ht h => .inl ⟨t, List.mem_append_right _ ht, h⟩
    have ch : ∀ i, i < 5 → DataW (tp.chIdx i) 1 k → traceW tp k := fun i hi h =>
      .inr (.inr (.inl (h.mono (by have := hs.ch i; omega) (by have := hs.ch i; omega))))
    have com : ∀ i n, tp.dIx tp.commsMptrBase ≤ i → i + n ≤ tp.dIx tp.trashcanBase +
        4 * tp.numTrashcans → DataW i n k → traceW tp k := fun i n h1 h2 h =>
      .inr (.inr (.inr (h.mono h1 (by omega))))
    rcases h with (⟨t, ht, h⟩ | h | h) | (h | h) | (h | h) | (h | h) | (h | h) | (h | h) |
      (h | h | h) | (h | h) | (h | h) | (h | h)
    · exact .inl ⟨t, List.mem_append_left _ ht, h⟩
    · exact .inr (.inl h)
    · exact com _ _ (by omega) (by omega) h
    · exact top _ (by simp) h
    · exact ch 0 (by omega) h
    · exact top _ (by simp) h
    · exact com _ _ (by omega) (by omega) h
    · exact top _ (by simp) h
    · exact ch 1 (by omega) h
    · exact top _ (by simp) h
    · exact ch 2 (by omega) h
    · exact top (1 + 4 * tp.numPermutationZs + 4 * (tp.totalHelpers + tp.numLookups)) (by simp)
        (h.mono (by omega))
    · exact com _ _ (by omega) (by omega) h
    · exact top _ (by simp) h
    · exact com _ _ (by omega) (by omega) h
    · exact com _ _ (by omega) (by omega) h
    · exact top _ (by simp) h
    · exact ch 3 (by omega) h
    · exact top _ (by simp) h
    · exact com _ _ (by omega) (by omega) h
    · exact top _ (by simp) h
    · exact ch 4 (by omega) h
  · -- what is left, section by section
    rintro a _ σ ⟨ph, _, ⟨l1, l2, p1, w1⟩, ⟨θ, _, e0, ⟨ms, _, ⟨l3, p2⟩, ⟨β, _, e1, ⟨γ, _, e2,
      ⟨zs, _, ⟨l4, p3⟩, ⟨lk, _, ⟨l5, p4⟩, ⟨tr, _, e3, ⟨ts, _, ⟨l6, p5⟩, ⟨y, e4, rfl⟩, -⟩, -⟩, -⟩,
      -⟩, -⟩, -⟩, -⟩, -⟩, -⟩
    rw [c1] at e1; rw [c2] at e2; rw [c3] at e3; rw [c4] at e4
    refine ⟨ph.1, ms, zs, lk, ts, rfl, l1, l3, l4, l5, l6, l2, p1, p2, p3, p4, p5, w1, .cons e0 ?_⟩
    rw [c0]
    exact .cons e1 (.cons e2 (.cons e3 (.one e4)))

/-- **From the user phases to `y`.** Used by `transcript_refines`. -/
theorem trace_walk {p : Plan} (cx : TrCtx g1 H C env p.transcript) (ω : Oracle)
    (hp : PhasesFit p) :
    WalkStep g1 env p.transcript (traceW p.transcript) (traceT g1 H p.protocol)
      (6 + p.transcript.numInstances) 1 (fun a _ σ => TraceAt g1 p.transcript a σ)
      (semL C env ω (traceCode p.transcript)) :=
  trace_walk_of cx ω (shape_of p) (transcript_challenges hp) p.protocol
    (phasesFrom_map 0 _).symm rfl rfl rfl

/-! ### From the limbs to the last evaluation -/

/-- **From the limbs to the last evaluation**, for a plan with the positions of `TpShape`. Used by
    `algebra_walk`. -/
theorem algebra_walk_of (cx : TrCtx g1 H C env tp) (ω : Oracle) {u : ℕ} (hs : TpShape tp u)
    (P : Midfall.Gen.ProtocolPlan) (h1 : P.limbs = tp.numQuotients)
    (h2 : P.evals.length = tp.numEvals) (t : FirstReads (Fr r) G) :
    WalkStep g1 env tp (algebraW tp) (algebraT g1 H P t) 1 (1 + tp.numEvals)
      (fun a _ σ => TraceAt g1 tp t σ → BodyAt g1 tp a σ) (semL C env ω (algebraCode tp)) := by
  have c5 := hs.ch 5
  have ee := hs.evals
  have ea := hs.adv
  have em := hs.ms
  have ez := hs.zs
  have eh := hs.hs
  have es := hs.sums
  have et := hs.trash
  have eq := hs.limbs
  unfold algebraT algebraCode
  rw [h1, h2]
  simp only [semL_seqM]
  refine ((points_walk cx ω "quotient_walk" "QUOTIENT_LIMB_COMMS_MPTR_BASE" tp.quotientBase _ 1
    (by simp)).bind (fun ls => (squeeze_walk cx ω "X_MPTR" 5 _).bind (fun x =>
    (evals_walk cx ω).map _) ?_) ?_).imp ?_ ?_
  · exact fun _ _ σ σ' h e => (h _ (by slots)).trans e
  · rintro l _ σ σ' h ⟨e, p⟩
    exact ⟨e, p.keep fun j hj => h _ (by slots)⟩
  · rintro k ((h | h) | (h | h) | (h | h))
    · exact .inl ⟨_, by simp, h⟩
    · exact .inr (.inr (.inl h))
    · exact .inl ⟨1 + tp.numEvals, by simp, h.mono (by omega)⟩
    · exact .inr (.inl h)
    · exact .inl ⟨_, by simp, h⟩
    · exact .inr (.inr (.inr h))
  · rintro a _ σ ⟨ls, _, ⟨l1, p1⟩, ⟨x, _, e, ⟨ev, ⟨l2, w⟩, rfl⟩, -⟩, -⟩ ht
    exact ⟨t, ls, ht, rfl, l1, l2, p1, e, w⟩

/-- **From the limbs to the last evaluation.** If the walk up to `y` left `t`, then together they
    left the reads of the first half. Used by `transcript_refines`. -/
theorem algebra_walk {p : Plan} (cx : TrCtx g1 H C env p.transcript) (ω : Oracle)
    (t : FirstReads (Fr r) G) :
    WalkStep g1 env p.transcript (algebraW p.transcript) (algebraT g1 H p.protocol t)
      1 (1 + p.transcript.numEvals)
      (fun a _ σ => TraceAt g1 p.transcript t σ → BodyAt g1 p.transcript a σ)
      (semL C env ω (algebraCode p.transcript)) :=
  algebra_walk_of cx ω (shape_of p) p.protocol rfl rfl t

/-! ### The opening argument -/

/-- **The reads of the opening argument**, for a plan with the positions of `TpShape`. Used by
    `open_walk`. -/
theorem open_walk_of (cx : TrCtx g1 H C env tp) (ω : Oracle) {u : ℕ} (hs : TpShape tp u) :
    WalkStep g1 env tp (openW tp) (openT g1 H tp.truncatedChallenges tp.numPointSets)
      (1 + tp.numEvals) 5 (fun b s σ => s.rest = [] → OpenAt g1 env tp b σ)
      (semL C env ω (openCode tp)) := by
  have c6 := hs.ch 6
  have c7 := hs.ch 7
  have c8 := hs.ch 8
  have c9 := hs.ch 9
  have ef := hs.fCom
  have ep := hs.pi
  have eq := hs.qCptr
  unfold openT openCode
  simp only [semL_seqM]
  refine ((squeeze_walk cx ω "X1_MPTR" 6 _).bind (fun x1 =>
    (squeeze_walk cx ω "X2_MPTR" 7 _).bind (fun x2 =>
    (point_walk cx ω "F_COM_MPTR" tp.fComMptr).bind (fun f =>
    (x3_walk cx ω).bind (fun x3 =>
    (qEvals_walk cx ω).bind (fun qe =>
    (squeeze_walk cx ω "X4_MPTR" 9 _).bind (fun x4 =>
    (point_walk cx ω "PI_MPTR" tp.piMptr).map _) ?_) ?_) ?_) ?_) ?_) ?_).imp ?_ ?_
  · exact fun _ _ σ σ' h e => (h _ (by slots)).trans e
  · rintro l _ σ σ' h ⟨e, p, q⟩
    exact ⟨e, (h _ (by slots)).trans p, q⟩
  · exact fun _ _ σ σ' h e => (h _ (by slots)).trans e
  · exact fun _ _ σ σ' h e => e.keep fun j hj => h _ (by slots)
  · exact fun _ _ σ σ' h e => (h _ (by slots)).trans e
  · exact fun _ _ σ σ' h e => (h _ (by slots)).trans e
  · intro k h
    have ch : ∀ i, 6 ≤ i → i < 10 → DataW (tp.chIdx i) 1 k → openW tp k := fun i h1 h2 h =>
      .inr (.inl (h.mono (by have := hs.ch i; omega) (by have := hs.ch i; omega)))
    rcases h with (h | h) | (h | h) | (h | h) | (h | h) | (h | h) | (h | h) | (h | h)
    · exact .inl ⟨5, by simp, h.mono (by omega)⟩
    · exact ch 6 (by omega) (by omega) h
    · exact .inl ⟨5, by simp, h.mono (by omega)⟩
    · exact ch 7 (by omega) (by omega) h
    · exact .inl ⟨5, by simp, h⟩
    · exact .inr (.inr (.inl h))
    · exact .inl ⟨5, by simp, h.mono (by omega)⟩
    · exact ch 8 (by omega) (by omega) h
    · exact .inl ⟨_, by simp, h⟩
    · exact .inr (.inr (.inr (.inr h)))
    · exact .inl ⟨5, by simp, h.mono (by omega)⟩
    · exact ch 9 (by omega) (by omega) h
    · exact .inl ⟨5, by simp, h⟩
    · exact .inr (.inr (.inr (.inl h)))
  · rintro b s σ ⟨x1, _, e1, ⟨x2, _, e2, ⟨f, _, pf, ⟨x3, _, e3, ⟨qe, s₅, ⟨l, q⟩, ⟨x4, _, e4,
      ⟨P, pp, rfl⟩, -⟩, hr⟩, -⟩, -⟩, -⟩, -⟩ hnil
    -- after the evaluations at `x3` one point is unread
    have hrest : (encodeContractProof g1 s₅.rest).size = 128 := by
      rw [StateT.run_bind] at hr
      obtain ⟨⟨_, s₆⟩, h6, hr⟩ := Option.bind_eq_some_iff.mp hr
      rw [StateT.run_bind] at hr
      obtain ⟨⟨P', s₇⟩, h7, hr⟩ := Option.bind_eq_some_iff.mp hr
      cases h6
      cases hr
      have := (pointT_took h7).rest
      rw [hnil] at this
      rw [show s₅.rest = [Msg.g1 P'] from this]
      exact size_points cx.codec [P']
    rw [hrest] at q
    rw [c7] at e2; rw [c8] at e3; rw [c9] at e4
    refine ⟨.cons e1 ?_, pf, pp, l, q⟩
    rw [c6]
    exact .cons e2 (.cons e3 (.one e4))

/-- **The reads of the opening argument**, when no message is left after them. Used by
    `transcript_refines`. -/
theorem open_walk {p : Plan} (cx : TrCtx g1 H C env p.transcript) (ω : Oracle) :
    WalkStep g1 env p.transcript (openW p.transcript)
      (openT g1 H p.input.render.truncatedChallenges p.sets.length)
      (1 + p.transcript.numEvals) 5
      (fun b s σ => s.rest = [] → OpenAt g1 env p.transcript b σ)
      (semL C env ω (openCode p.transcript)) := open_walk_of cx ω (shape_of p)

/-! ### The three parts together -/

/-- **What a part left, a later part keeps.** The three large parts write different places: the walk
    up to `y` before the limbs, then `x`, the limbs and the evaluations, then `x1` to `x4`, `f_com`,
    `pi` and one word. No check of the planner is needed. -/
theorem parts_stable {p : Plan} (hp : PhasesFit p) (a : FirstReads (Fr r) G) :
    Stable (algebraW p.transcript) (TraceAt g1 p.transcript a) ∧
      Stable (openW p.transcript) (BodyAt g1 p.transcript a) := by
  have hs := shape_of p
  have eu := transcript_challenges hp
  have c5 := hs.ch 5
  have c6 := hs.ch 6
  have ef := hs.fCom
  have ep := hs.pi
  have eq := hs.qCptr
  have ee := hs.evals
  have ea := hs.adv
  have em := hs.ms
  have ez := hs.zs
  have eh := hs.hs
  have es := hs.sums
  have et := hs.trash
  have el := hs.limbs
  exact ⟨fun σ σ' h ht => ht.keep hs eu fun q hq => h _ (by unfold algebraW; slots),
    fun σ σ' h ht => ht.keep hs eu fun q hq => h _ (by unfold openW; slots)⟩

/-- **The parts write only `transcriptW`.** -/
theorem parts_writes {p : Plan} (hp : PhasesFit p) (k : Slot)
    (h : TrW (6 + p.transcript.numInstances) k ∨ traceW p.transcript k ∨ algebraW p.transcript k ∨
      openW p.transcript k) : transcriptW p k := by
  have hs := shape_of p
  have eu := transcript_challenges hp
  have c0 := hs.ch 0
  have c5 := hs.ch 5
  have c6 := hs.ch 6
  have ee := hs.evals
  have ea := hs.adv
  have em := hs.ms
  have ez := hs.zs
  have eh := hs.hs
  have es := hs.sums
  have et := hs.trash
  have eq := hs.limbs
  have hT : p.transcript.totalAdvices = p.layout.totalAdvices :=
    (transcript_advices hp).trans List.length_flatten
  have hG : p.layout.commitmentG1s = p.layout.totalAdvices + p.transcript.numLookups +
    p.transcript.numPermutationZs + p.transcript.totalHelpers + p.transcript.numLookups +
    p.transcript.numTrashcans + p.transcript.numQuotients := rfl
  have hN : p.layout.numEvals = p.transcript.numEvals := rfl
  have top : ∀ t ∈ trTops p.transcript, TrW t k → transcriptW p k := fun t ht h => .inl ⟨t, ht, h⟩
  have ch : ∀ i n, i + n ≤ p.layout.userChallenges + 10 → DataW i n k → transcriptW p k :=
    fun i n hi ⟨j, hj, e⟩ => .inr (.inl ⟨i + j, by omega, e⟩)
  have com : ∀ i n, p.transcript.dIx p.transcript.reversedEvalsMptr ≤ i →
      i + n ≤ p.transcript.dIx p.transcript.quotientBase + 4 * p.transcript.numQuotients →
      DataW i n k → transcriptW p k := fun i n h1 h2 ⟨j, hj, e⟩ =>
    .inr (.inr (.inr (.inr (.inr
      ⟨i - p.transcript.dIx p.transcript.reversedEvalsMptr + j, by omega, by
        show k = .mem "data" (p.transcript.dIx p.transcript.reversedEvalsMptr + _)
        rw [e]; congr 1; omega⟩))))
  rcases h with h | (⟨t, ht, h⟩ | h | h | h) | (⟨t, ht, h⟩ | h | h | h) |
    (⟨t, ht, h⟩ | h | h | h | ⟨j, hj, h⟩)
  · exact top _ List.mem_cons_self h
  · refine (List.mem_append.mp ht).elim
      (fun ht => top t (List.mem_append_left _ (List.mem_cons_of_mem _ ht)) h) fun ht => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl
    · exact top 5 (by simp [trTops]) (h.mono (by omega))
    all_goals exact top _ (by simp [trTops]) h
  · exact ch _ _ (by omega) h
  · exact ch _ _ (by omega) h
  · exact com _ _ (by omega) (by omega) h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact top _ (by simp [trTops]) h
  · exact ch _ _ (by omega) h
  · exact com _ _ (by omega) (by omega) h
  · exact com _ _ (by omega) (by omega) h
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl <;> exact top _ (by simp [trTops]) h
  · exact ch _ _ (by omega) h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · have : j = 0 := by omega
    subst this
    exact .inr (.inr (.inr (.inr (.inl h))))

end Midfall.Proofs.Algebra.Stages
