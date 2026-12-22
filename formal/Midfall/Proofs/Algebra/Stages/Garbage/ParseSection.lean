import Midfall.Proofs.Algebra.Stages.Garbage.ParseParts

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.ParseSection: the transcript section, if it goes on

## Purpose
The parts of `ParseParts.lean` in the order of the section. The result is about positions: which
words of `data` are which words of the calldata, and where the scalars are. `TranscriptWords.lean`
gives the names. Layer: algebra (SPEC §10), part 1, group W0 of docs/STAGES.md.

## Main definitions
* `TraceWords`: the commitments in front of the quotient's limbs are in memory, section by section,
  as the calldata has them.

## Main statements
* `parses_trace`, `parses_algebra`, `parses_open`: three stretches of the section.
* `parse_section`: **the whole section, if it goes on.**

## Proof strategy
`Parses.append` along `transcript_code`. Each part keeps what the parts before it copied, because
the sections of the commitments follow each other in memory and the other slots are in front of them
(`TpShape`): linear arithmetic.

## Assumptions
The helper functions of the main block, and the positions of the plan (`TpShape`, true of every
plan).

## Not covered
What the words mean.

## References
`TranscriptCode.lean` (`transcript_code`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions
open Midfall.Ir Midfall.Proofs.Algebra

variable {C : Ctx} {env : ExecEnv} {ω : Oracle} {tp : TranscriptPlan}

/-- The same copy, with the byte written in another way. -/
theorem CdCopied.at_ {i o o' m : ℕ} {σ : Store} (h : CdCopied env i o m σ) (e : o = o') :
    CdCopied env i o' m σ := e ▸ h

/-- The challenges of every phase are among the first words. -/
theorem offsets_le : ∀ (us : List UserPhase) (n : ℕ), OffsetsFrom n us → ∀ u ∈ us,
    u.challengeOffset + u.numChallenges ≤ n + (us.map UserPhase.numChallenges).sum
  | [], _, _, _, h => by cases h
  | v :: us, n, ho, u, h => by
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.1 h with rfl | h
      · have := ho.1
        omega
      · have := offsets_le us _ ho.2 u h
        omega

/-- **The commitments in front of the limbs are in memory**, section by section: the calldata has
    them in one piece from byte `o` on. The five sections: advice, multiplicities, permutation
    products, lookups, trash commitments. -/
structure TraceWords (env : ExecEnv) (tp : TranscriptPlan) (o : ℕ) (σ : Store) : Prop where
  /-- The advice commitments. -/
  adv : CdCopied env (tp.dIx tp.commsMptrBase) o (4 * tp.totalAdvices) σ
  /-- The multiplicities. -/
  ms : CdCopied env (tp.dIx tp.lookupMBase) (o + 128 * tp.totalAdvices) (4 * tp.numLookups) σ
  /-- The permutation products. -/
  zs : CdCopied env (tp.dIx tp.permZBase) (o + 128 * (tp.totalAdvices + tp.numLookups))
    (4 * tp.numPermutationZs) σ
  /-- The lookups. -/
  lk : LookupsCopied env (tp.dIx tp.lookupHelperBase) (tp.dIx tp.lookupZBase)
    (o + 128 * (tp.totalAdvices + tp.numLookups + tp.numPermutationZs)) tp.lookupHelpers σ
  /-- The trash commitments. -/
  ts : CdCopied env (tp.dIx tp.trashcanBase) (o + 128 * (tp.totalAdvices + tp.numLookups +
    tp.numPermutationZs + (tp.totalHelpers + tp.numLookups))) (4 * tp.numTrashcans) σ

/-- The commitments stay when the slots of the five sections stay. -/
theorem TraceWords.keep {u o : ℕ} {σ σ' : Store} (hs : TpShape tp u) (h : TraceWords env tp o σ)
    (hk : ∀ q, tp.dIx tp.commsMptrBase ≤ q → q < tp.dIx tp.quotientBase →
      σ' (.mem "data" q) = σ (.mem "data" q)) : TraceWords env tp o σ' := by
  have a2 := hs.ms
  have a3 := hs.zs
  have a4 := hs.hs
  have a5 := hs.sums
  have a6 := hs.trash
  have a7 := hs.limbs
  have hL : tp.lookupHelpers.length = tp.numLookups := rfl
  have hH : tp.lookupHelpers.sum = tp.totalHelpers := rfl
  exact ⟨h.adv.keep fun j hj => hk _ (by omega) (by omega),
    h.ms.keep fun j hj => hk _ (by omega) (by omega),
    h.zs.keep fun j hj => hk _ (by omega) (by omega),
    h.lk.keep (fun j hj => hk _ (by omega) (by omega)) fun j hj => hk _ (by omega) (by omega),
    h.ts.keep fun j hj => hk _ (by omega) (by omega)⟩

/-- The number of the commitments in front of the limbs. -/
def traceCount (tp : TranscriptPlan) : ℕ :=
  tp.totalAdvices + tp.numLookups + tp.numPermutationZs + (tp.totalHelpers + tp.numLookups) +
    tp.numTrashcans

/-- **From the user phases to `y`**: the commitments in front of the limbs are read. The part keeps
    nothing that is used later, so nothing is said of it. -/
theorem parses_trace {u : ℕ} (hF : TranscriptHelpers C tp.transcriptMptr) (hs : TpShape tp u)
    (hu : tp.numUserChallenges = u) :
    Parses C env ω [] (traceCode tp) (128 * traceCount tp) (TraceWords env tp) fun _ => False := by
  have c0 := hs.ch 0
  have c1 := hs.ch 1
  have c2 := hs.ch 2
  have c3 := hs.ch 3
  have c4 := hs.ch 4
  have a1 := hs.adv
  have a2 := hs.ms
  have a3 := hs.zs
  have a4 := hs.hs
  have a5 := hs.sums
  have a6 := hs.trash
  have hL : tp.lookupHelpers.length = tp.numLookups := rfl
  have hH : tp.lookupHelpers.sum = tp.totalHelpers := rfl
  have hA : (tp.userPhases.map UserPhase.adviceCount).sum = tp.totalAdvices := rfl
  have ph := Parses.declare (e := (pn "ADVICE_COMMS_MPTR_BASE" tp.commsMptrBase).toAExpr)
    (parses_phases (env := env) (ω := ω) hF u tp.userPhases 0 (6 + tp.numInstances)
      (tp.dIx tp.commsMptrBase) (fun v hv => by
        have := offsets_le _ _ hs.offs v hv
        have e : (tp.userPhases.map UserPhase.numChallenges).sum = u := hu
        omega) (by omega)) (by decide)
  have sq : ∀ cn k w, Parses C env ω [] (squeezeCode tp cn k w) 0 (fun _ _ => True)
      fun q => q ≠ tp.chIdx k := fun cn k w => parses_squeeze hF _ _ _
  have h := ph.append ((sq "THETA_MPTR" 0 (phasesEnd (6 + tp.numInstances) tp.userPhases)).append
    ((parses_points' hF "LOOKUP_M_COMMS_MPTR_BASE" (wk := "lookup_m_walk") (by decide)
      tp.lookupMBase tp.numLookups 1).append
    ((sq "BETA_MPTR" 1 (1 + 4 * tp.numLookups)).append ((sq "GAMMA_MPTR" 2 1).append
    ((parses_points' hF "PERM_Z_COMMS_MPTR_BASE" (wk := "perm_z_walk") (by decide)
      tp.permZBase tp.numPermutationZs 1).append
    ((parses_lookupsCode hF (by omega)).append
    ((sq "TRASH_CHALLENGE_MPTR" 3 (1 + 4 * tp.numPermutationZs +
      4 * (tp.totalHelpers + tp.numLookups))).append
    ((parses_points' hF "TRASHCAN_COMMS_MPTR_BASE" (wk := "trashcan_walk") (by decide)
      tp.trashcanBase tp.numTrashcans 1).append (sq "Y_MPTR" 4 (1 + 4 * tp.numTrashcans))
      fun o σ σ' hk hP => hP.keep fun j hj => hk _ (by omega))
      fun _ _ _ _ h => h)
      fun o σ σ' hk hP => hP.keep (fun j hj => hk _ (by omega)) fun j hj => hk _ (by omega))
      fun o σ σ' hk hP => hP.keep fun j hj => hk _ (by omega))
      fun _ _ _ _ h => h) fun _ _ _ _ h => h)
      fun o σ σ' hk hP => hP.keep fun j hj => hk _ (by omega))
      fun _ _ _ _ h => h)
      fun o σ σ' hk hP => hP.keep fun j hj => hk _ (by omega)
  refine h.mono (by unfold traceCount; omega) (fun o σ hP => ?_) fun q hq => hq.elim
  obtain ⟨p1, -, p2, -, -, p3, p4, -, p5, -⟩ := hP
  exact ⟨p1, p2, p3.at_ (by omega), by
    rwa [show o + 128 * (tp.totalAdvices + tp.numLookups + tp.numPermutationZs) =
      o + 128 * (tp.userPhases.map UserPhase.adviceCount).sum + 0 + 128 * tp.numLookups + 0 + 0 +
        128 * tp.numPermutationZs by omega], p5.at_ (by omega)⟩

/-- **From the limbs to the last evaluation**: the limbs are read, and every evaluation is below
    `r`. The commitments before are kept. -/
theorem parses_algebra {u : ℕ} (hF : TranscriptHelpers C tp.transcriptMptr) (hs : TpShape tp u) :
    Parses C env ω [] (algebraCode tp) (128 * tp.numQuotients + 32 * tp.numEvals)
      (fun o σ => CdCopied env (tp.dIx tp.quotientBase) o (4 * tp.numQuotients) σ ∧
        ∀ j < tp.numEvals, (wordFrom env.calldata (o + 128 * tp.numQuotients + 32 * j)).toNat < r)
      fun q => tp.dIx tp.commsMptrBase ≤ q ∧ q < tp.dIx tp.quotientBase := by
  have c5 := hs.ch 5
  have a0 := hs.evals
  have a1 := hs.adv
  have a2 := hs.ms
  have a3 := hs.zs
  have a4 := hs.hs
  have a5 := hs.sums
  have a6 := hs.trash
  have a7 := hs.limbs
  have h := (parses_points (env := env) (ω := ω) hF "QUOTIENT_LIMB_COMMS_MPTR_BASE"
    (wk := "quotient_walk") (by decide) tp.quotientBase tp.numQuotients 1).append
    ((parses_squeeze (X := []) hF (pn "X_MPTR" (tp.chAt 5)) (1 + 4 * tp.numQuotients)
      (tp.chIdx 5)).append (parses_evals hF) fun _ _ _ _ h => h)
    fun o σ σ' hk hP => hP.keep fun j hj => hk _ (by omega)
  exact h.mono (by omega) (fun o σ hP => ⟨hP.1, hP.2.2⟩) fun q hq => by omega

/-- **The opening argument's reads**: `f_com` and `pi` are read, and every evaluation at `x3` is
    below `r`. All commitments before are kept. -/
theorem parses_open {u : ℕ} (hF : TranscriptHelpers C tp.transcriptMptr) (hs : TpShape tp u) :
    Parses C env ω [] (openCode tp) (128 + 32 * tp.numPointSets + 128)
      (fun o σ => CdCopied env (tp.dIx tp.fComMptr) o 4 σ ∧
        (∀ j < tp.numPointSets, (wordFrom env.calldata (o + 128 + 32 * j)).toNat < r) ∧
        CdCopied env (tp.dIx tp.piMptr) (o + 128 + 32 * tp.numPointSets) 4 σ)
      fun q => u + 220 ≤ q := by
  have c6 := hs.ch 6
  have c7 := hs.ch 7
  have c8 := hs.ch 8
  have c9 := hs.ch 9
  have b1 := hs.fCom
  have b2 := hs.pi
  have b3 := hs.qCptr
  have sq : ∀ cn k w, Parses C env ω [] (squeezeCode tp cn k w) 0 (fun _ _ => True)
      fun q => q ≠ tp.chIdx k := fun cn k w => parses_squeeze hF _ _ _
  have x3 : Parses C env ω [] (x3Code tp) 0 (fun _ _ => True) fun q => q ≠ tp.chIdx 8 := by
    refine ((sq "X3_MPTR" 8 5).append (m := 0) (Q := fun _ _ => True)
      (L := fun q => q ≠ tp.chIdx 8) ?_ fun _ _ _ _ h => h).mono rfl (fun _ _ _ => trivial)
      fun q hq => ⟨hq, hq⟩
    split
    · exact parses_store _ _ _
    · exact Parses.nil.mono rfl (fun _ _ h => h) fun _ _ => trivial
  have h := (sq "X1_MPTR" 6 (1 + tp.numEvals)).append ((sq "X2_MPTR" 7 1).append
    ((parses_g1Read (X := []) hF [] [] (pn "F_COM_MPTR" tp.fComMptr) none (by simp) 1
      (tp.dIx tp.fComMptr)).append (x3.append ((parses_qEvals hF).append
    ((sq "X4_MPTR" 9 (1 + tp.numPointSets)).append
      (parses_g1Read (X := []) hF [] [] (pn "PI_MPTR" tp.piMptr) none (by simp) 1
        (tp.dIx tp.piMptr))
      fun _ _ _ _ h => h) fun _ _ _ _ h => h) fun _ _ _ _ h => h)
      fun o σ σ' hk hP => hP.keep fun j hj => hk _ (by omega))
      fun _ _ _ _ h => h) fun _ _ _ _ h => h
  refine h.mono (by omega) (fun o σ hP => ?_) fun q hq => by omega
  obtain ⟨-, -, p1, -, p2, -, p3⟩ := hP
  exact ⟨p1, p2, p3⟩

/-! ### The section -/

/-- **The transcript section, if it goes on.** From variables with `r`:

    * every public input is below `r`;
    * the commitments, the limbs, `f_com` and `pi` are in memory, where the calldata has them;
    * every evaluation, and every evaluation at `x3`, is below `r`.

    `n` below is the number of commitments and limbs. Used by `transcript_words`. -/
theorem parse_section {u n : ℕ} (hF : TranscriptHelpers C tp.transcriptMptr) (hs : TpShape tp u)
    (hu : tp.numUserChallenges = u) (hn : n = traceCount tp + tp.numQuotients)
    {V V' : Vars} {σ σ' : Store} (hr : look V "r" = some rW)
    (hi : tp.instanceCptr + 32 * tp.numInstances < 2 ^ 256)
    (hp : tp.proofCptr + 128 * n + 32 * tp.numEvals + 128 + 32 * tp.numPointSets + 128 < 2 ^ 256)
    (h : semL C env ω (toACodeL (transcriptPC tp)) V σ = .next V' σ') :
    (∀ j < tp.numInstances,
      (wordFrom env.calldata (tp.instanceCptr + 32 * j)).toNat < r) ∧
    TraceWords env tp tp.proofCptr σ' ∧
    CdCopied env (tp.dIx tp.quotientBase) (tp.proofCptr + 128 * traceCount tp)
      (4 * tp.numQuotients) σ' ∧
    (∀ j < tp.numEvals,
      (wordFrom env.calldata (tp.proofCptr + 128 * n + 32 * j)).toNat < r) ∧
    CdCopied env (tp.dIx tp.fComMptr) (tp.proofCptr + 128 * n + 32 * tp.numEvals) 4 σ' ∧
    (∀ j < tp.numPointSets,
      (wordFrom env.calldata (tp.proofCptr + 128 * n + 32 * tp.numEvals + 128 + 32 * j)).toNat <
        r) ∧
    CdCopied env (tp.dIx tp.piMptr) (tp.proofCptr + 128 * n + 32 * tp.numEvals + 128 +
      32 * tp.numPointSets) 4 σ' := by
  have a1 := hs.adv
  have a2 := hs.ms
  have a3 := hs.zs
  have a4 := hs.hs
  have a5 := hs.sums
  have a6 := hs.trash
  have a7 := hs.limbs
  rw [transcript_code] at h
  obtain ⟨V₁, σ₁, h₁, h⟩ := next_split h
  rw [← List.append_assoc (algebraCode tp), ← List.append_assoc (traceCode tp)] at h
  obtain ⟨V₂, σ₂, h₂, h₃⟩ := next_split h
  obtain ⟨hc, w⟩ := parse_head hF hr hi h₁
  -- the three stretches, one after the other
  have hq := (parses_trace (env := env) (ω := ω) hF hs hu).append
    ((parses_algebra hF hs).append (parses_open hF hs) fun o σ σ' hk hP =>
      ⟨hP.1.keep fun j hj => hk _ (by omega), hP.2⟩) fun o σ σ' hk hP =>
      hP.keep hs fun q h1 h2 => hk q ⟨⟨h1, h2⟩, by omega⟩
  obtain ⟨-, ⟨p1, ⟨p2, p3⟩, p4, p5, p6⟩, -⟩ := hq _ _ _ _ _ hc (by omega) h₂
  -- the closing checks write nothing
  have hk : ∀ k, σ' k = σ₂ k := fun k => by
    have := keepsL C env ω k (closeCode tp) (by
      simp [closeCode, closePC, toACodeL, PCode.toACode, slotsWL, slotsW]) V₂ σ₂
    rwa [h₃] at this
  have e1 : tp.proofCptr + 128 * traceCount tp + 128 * tp.numQuotients =
      tp.proofCptr + 128 * n := by
    omega
  have e2 : tp.proofCptr + 128 * traceCount tp + (128 * tp.numQuotients + 32 * tp.numEvals) =
    tp.proofCptr + 128 * n + 32 * tp.numEvals := by omega
  rw [e1] at p3
  rw [e2] at p4 p5 p6
  exact ⟨w, p1.keep hs fun q _ _ => hk _, p2.keep fun j _ => hk _, p3, p4.keep fun j _ => hk _, p5,
    p6.keep fun j _ => hk _⟩

end Midfall.Proofs.Algebra.Stages
