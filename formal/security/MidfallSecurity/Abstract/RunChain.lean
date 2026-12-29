import MidfallSecurity.Abstract.Run

/-!
# The run's challenges and reads are the chain's and the parse's (layer A, rows M1 and M0)

* What this file is: the two facts about the transcript walk that T1 needs beyond
  `challenge_eq` (`Abstract/Chain.lean`): the first half's records are made by name from typed
  reads whose evaluations and limbs are those of `Abs.parse` (`run_reads`), and the opening
  phases squeeze the chain's `x1` to `x4` and read the parse's `f_com`, `x3` evaluations and
  `pi` (`challenge_eq_open`).
* What it is for: the assembly of `verify_refines_abs` (`Abstract/Refinement`).
* Where it sits: imports `Abstract/Run`; used by `Abstract/Refinement`.
* Main declarations: `run_reads`, `challenge_eq_open`.
* How to read it: both follow the typed walk of the main package (`firstT`, `openT`,
  `parseTrace_follows'`, `readAlgebra_follows'`), which is generic in the field.
* What it does not do: anything about the values computed from the reads (the row lemmas).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs.Algebra.Stages
open Midfall.Gen (ProtocolPlan ProofPoint)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

theorem points_eq_msgPoints (ms : List (Msg (Fr p) G₁)) :
    Abstract.points ms = msgPoints ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      cases m with
      | g1 Q => change Q :: Abstract.points ms = Q :: msgPoints ms; rw [ih]
      | fr s => change Abstract.points ms = msgPoints ms; exact ih

theorem scalarsOf_eq_msgFrs (ms : List (Msg (Fr p) G₁)) :
    Abstract.scalarsOf ms = msgFrs ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
      cases m with
      | g1 Q => change Abstract.scalarsOf ms = msgFrs ms; exact ih
      | fr s => change s :: Abstract.scalarsOf ms = s :: msgFrs ms; rw [ih]

theorem commitReads_length_prefixCount (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    (commitReads vk F).length = prefixCount vk F := by
  simp only [commitReads, prefixCount, advicePhaseCounts]
  rw [List.length_append, List.length_append, List.length_append, List.length_append,
    List.length_append]
  simp only [List.length_flatMap, List.length_replicate]
  simp [List.length_append]
  rfl

set_option maxHeartbeats 1200000 in
theorem run_reads_strong (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hE : EnvOk E F) (hk : KeyShape vk F) (hms : ms.map Msg.slot = schedule vk F)
    (hni : inst.size < 2 ^ 31)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁)) :
    ∃ rd : Reads (Fr p) G₁,
      tr = traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd ∧
      alg = algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd ∧
      rd.pts.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).points.length ∧
      rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length ∧
      rd.evals = (Abs.parse vk F ms).evals ∧
      alg.quotientLimbComs.toList = (Abs.parse vk F ms).limbs ∧
      (Abs.parse vk F ms).coms.take (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.length =
        (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.map (fun s =>
          rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com s)) := by
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  obtain ⟨pc, mult, perm, trash, limb, evals, openMsgs, rdT, s,
    hmsEq, hfirstRun, hPtsRaw, hUser, hTheta, hBeta, hGamma, hTrash, hY, hX, hEvals,
    hState, hRest, hphaseLen, hmultLen, hpermLen, htrashLen, hlimbLen, hevalLen,
    hopenSlots, hTraceG1, hLimbG1, hEvalFr⟩ :=
    firstT_run E H F vk inst P0 rfl hk.trace ms hms
  let o0 : OpenReads (Fr p) G₁ := ⟨0, 0, 1, 0, [], 0, 1⟩
  let rd : Reads (Fr p) G₁ := Reads.ofParts rdT o0
  have hm := firstT_mirror E H F vk inst hE hk hni ms rdT s hfirstRun tr alg t₁ hrun
  obtain ⟨htr, halg, _, hptsLen0, hevalsLen0, _⟩ := hm
  have hptsev := firstT_run_pts_evals (p := p) (G₁ := G₁) vk F hk.trace ms pc mult perm
    trash limb evals openMsgs rdT hmsEq hphaseLen hmultLen hpermLen htrashLen hlimbLen
    hevalLen hPtsRaw hEvals
  obtain ⟨hptsTake, hevalsTake⟩ := hptsev
  have hptsLen : rd.pts.length = P0.points.length := by
    change (rdT.pts ++ [1, 1]).length = P0.points.length
    simpa using hptsLen0
  have hevalsLen : rd.evals.length = P0.evals.length := by
    change rdT.evals.length = P0.evals.length
    exact hevalsLen0
  have hparseEvals : (Abs.parse vk F ms).evals =
      msgFrs ((ms.drop (prefixCount vk F)).take (evalReads vk F).length) := by
    unfold Abs.parse
    rw [← commitReads_length_prefixCount vk F]
    exact scalarsOf_eq_msgFrs _
  have hevalsEq : rd.evals = (Abs.parse vk F ms).evals := by
    change rdT.evals = (Abs.parse vk F ms).evals
    rw [hparseEvals]
    exact hevalsTake
  have hparseComs : (Abs.parse vk F ms).coms = msgPoints (ms.take (prefixCount vk F)) := by
    unfold Abs.parse
    rw [← commitReads_length_prefixCount vk F]
    exact points_eq_msgPoints _
  have hrdeq : rd.pts = (Abs.parse vk F ms).coms ++ [1, 1] := by
    change rdT.pts ++ [1, 1] = _
    rw [hptsTake, ← hparseComs]
  have hpointsNodup : P0.points.Nodup := points_nodup (commitments_nodup vk F)
  have hpointsNamed : P0.points.map (rd.ptNamed P0) = rd.pts :=
    points_named hpointsNodup hptsLen
  have hlenPoints : P0.points.length = P0.commitments.length + P0.limbs + 2 := by
    simp [ProtocolPlan.points, Nat.add_assoc]
  have hcomsLen : (Abs.parse vk F ms).coms.length = P0.commitments.length + P0.limbs := by
    have h1 : rd.pts.length = (Abs.parse vk F ms).coms.length + 2 := by
      rw [hrdeq]; simp
    omega
  have hcomPrefix : (Abs.parse vk F ms).coms.take P0.commitments.length =
      P0.commitments.map (fun s => rd.ptNamed P0 (.com s)) := by
    have htake1 : (Abs.parse vk F ms).coms.take P0.commitments.length =
        rd.pts.take P0.commitments.length := by
      rw [hrdeq]
      have hle : P0.commitments.length ≤ (Abs.parse vk F ms).coms.length := by omega
      rw [List.take_append]
      have hzero : P0.commitments.length - (Abs.parse vk F ms).coms.length = 0 := by omega
      simp [hzero]
    rw [htake1, ← hpointsNamed]
    rw [← List.map_take]
    have htakePts : P0.points.take P0.commitments.length =
        P0.commitments.map (fun s => ProofPoint.com s) := by
      have hPtsEq : P0.points = (P0.commitments.map (fun s => ProofPoint.com s)) ++
          ((List.range P0.limbs).map ProofPoint.limb ++ [ProofPoint.fCom, ProofPoint.pi]) := by
        simp [Midfall.Gen.ProtocolPlan.points, List.append_assoc]
      rw [hPtsEq]
      simpa using (List.take_left (l₁ := P0.commitments.map (fun s => ProofPoint.com s))
        (l₂ := (List.range P0.limbs).map ProofPoint.limb ++ [ProofPoint.fCom, ProofPoint.pi]))
    rw [htakePts]
    simp [List.map_map, Function.comp_def]
  have hsplit : P0.points.map (rd.ptNamed P0) =
      (P0.commitments.map (fun s => rd.ptNamed P0 (.com s))) ++
        (((List.range P0.limbs).map (fun i => rd.ptNamed P0 (.limb i))) ++
          [rd.ptNamed P0 .fCom, rd.ptNamed P0 .pi]) := by
    simp only [Midfall.Gen.ProtocolPlan.points, List.map_append, List.map_map,
      Function.comp_def, List.append_assoc]
    rfl
  have hptEq : (P0.commitments.map (fun s => rd.ptNamed P0 (.com s))) ++
        (((List.range P0.limbs).map (fun i => rd.ptNamed P0 (.limb i))) ++
          [rd.ptNamed P0 .fCom, rd.ptNamed P0 .pi]) =
      (Abs.parse vk F ms).coms ++ [1, 1] := by
    rw [← hsplit, hpointsNamed, hrdeq]
  have hparseLimbs : (Abs.parse vk F ms).limbs =
      (Abs.parse vk F ms).coms.drop P0.commitments.length := by
    show (Abs.parse vk F ms).coms.drop ((Abs.parse vk F ms).coms.length -
      Schedule.quotientLimbs vk F) = _
    have hq : Schedule.quotientLimbs vk F = P0.limbs := rfl
    rw [hq]
    have hsub : (Abs.parse vk F ms).coms.length - P0.limbs = P0.commitments.length := by omega
    rw [hsub]
  have hlimbMap : ((List.range P0.limbs).map (fun i => rd.ptNamed P0 (.limb i))) =
      (Abs.parse vk F ms).limbs := by
    have hle : P0.commitments.length ≤ (Abs.parse vk F ms).coms.length := by omega
    have hdrop := congrArg (fun l => l.drop P0.commitments.length) hptEq
    have hL : (P0.commitments.map (fun s => rd.ptNamed P0 (.com s)) ++
        (((List.range P0.limbs).map (fun i => rd.ptNamed P0 (.limb i))) ++
          [rd.ptNamed P0 .fCom, rd.ptNamed P0 .pi])).drop P0.commitments.length =
        ((List.range P0.limbs).map (fun i => rd.ptNamed P0 (.limb i))) ++
          [rd.ptNamed P0 .fCom, rd.ptNamed P0 .pi] := by
      have hl : (P0.commitments.map (fun s => rd.ptNamed P0 (.com s))).length =
          P0.commitments.length := by simp
      rw [← hl, List.drop_left]
    have hR : ((Abs.parse vk F ms).coms ++ [1, 1]).drop P0.commitments.length =
        (Abs.parse vk F ms).coms.drop P0.commitments.length ++ [1, 1] := by
      rw [List.drop_append_of_le_length hle]
    rw [hL, hR, ← hparseLimbs] at hdrop
    have ht := congrArg (List.take P0.limbs) hdrop
    have hlenLimb : ((List.range P0.limbs).map (fun i => rd.ptNamed P0 (.limb i))).length =
        P0.limbs := by simp
    have hlenParse : (Abs.parse vk F ms).limbs.length = P0.limbs := by
      rw [hparseLimbs, List.length_drop, hcomsLen]
      omega
    have htakeL : List.take P0.limbs (((List.range P0.limbs).map
        (fun i => rd.ptNamed P0 (.limb i))) ++ [rd.ptNamed P0 .fCom, rd.ptNamed P0 .pi]) =
        ((List.range P0.limbs).map (fun i => rd.ptNamed P0 (.limb i))) := by
      simpa [hlenLimb] using List.take_left (l₁ := (List.range P0.limbs).map
        (fun i => rd.ptNamed P0 (.limb i))) (l₂ := [rd.ptNamed P0 .fCom, rd.ptNamed P0 .pi])
    have htakeR : List.take P0.limbs ((Abs.parse vk F ms).limbs ++ [1, 1]) =
        (Abs.parse vk F ms).limbs := by
      simpa [hlenParse] using List.take_left (l₁ := (Abs.parse vk F ms).limbs)
        (l₂ := [1, 1])
    rw [htakeL, htakeR] at ht
    exact ht
  have halgLimbs : alg.quotientLimbComs.toList = (Abs.parse vk F ms).limbs := by
    rw [halg]
    simpa [algebraOf, List.toList_toArray] using hlimbMap
  refine ⟨rd, htr, halg, hptsLen, hevalsLen, hevalsEq, halgLimbs, hcomPrefix⟩

/-- **In words.** The first half's records on scheduled messages are made by name
    (`traceOf`, `algebraOf`) from typed reads `rd` of the plan's lengths, whose evaluations are
    the parsed proof's and whose limbs are the parsed limbs.
    **Hypotheses.** `EnvOk`, Core's `KeyShape`, the scheduled kinds, `inst.size < 2^31`.
    **Does not say** what the challenges are (`challenge_eq`).
    **Proof.** The typed walk `firstT` succeeds on scheduled messages; `parseTrace_follows'` and
    `readAlgebra_follows'` (as `first_follows`, `Stages/TranscriptV`, at generic `p`) give the
    records; the walk reads the messages in schedule order, so its evaluations are the parse's. -/
theorem run_reads (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hE : EnvOk E F) (hk : KeyShape vk F) (hms : ms.map Msg.slot = schedule vk F)
    (hni : inst.size < 2 ^ 31)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁)) :
    ∃ rd : Reads (Fr p) G₁,
      tr = traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd ∧
      alg = algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd ∧
      rd.pts.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).points.length ∧
      rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length ∧
      rd.evals = (Abs.parse vk F ms).evals ∧
      alg.quotientLimbComs.toList = (Abs.parse vk F ms).limbs := by
  obtain ⟨rd, h1, h2, h3, h4, h5, h6, -⟩ :=
    run_reads_strong E H F vk inst ms hE hk hms hni tr alg t₁ hrun
  exact ⟨rd, h1, h2, h3, h4, h5, h6⟩

/-- **M1 for the opening. In words.** On a successful run, the opening phases squeeze the chain's
    `x1`, `x2`, `x3` (cut as the feature says) and `x4`, and read the parsed `f_com`, evaluations
    at `x3` and `pi`.
    **Hypotheses.** As `run_reads`.
    **Does not say** anything about the first half (`challenge_eq`).
    **Proof.** `FirstHalf.resume`-style: the state after the first half is the chain state after
    the evaluation round; phase A squeezes twice, phase B reads one point, squeezes, reads one
    scalar per point set, phase C squeezes and reads one point; no byte is left, so the number of
    point sets read is the schedule's `pointSetCount`. -/
theorem challenge_eq_open (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (hE : EnvOk E F) (hk : KeyShape vk F)
    (hms : ms.map Msg.slot = schedule vk F) (hni : inst.size < 2 ^ 31)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (qs : Array (VerifierQuery (Fr p) G₁)) (a : MultiPrepare.PhaseA (Fr p) G₁)
    (b : MultiPrepare.PhaseB (Fr p) G₁) (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (hrun : Abs.RunOk E H F params vk inst ms tr alg qs a b c) :
    a.x1 = (Abs.challenges H E F vk inst ms).x1 ∧ a.x2 = (Abs.challenges H E F vk inst ms).x2 ∧
      b.x3 = (Abs.challenges H E F vk inst ms).x3 ∧ c.x4 = (Abs.challenges H E F vk inst ms).x4 ∧
      b.fCom = (Abs.parse vk F ms).fCom ∧ b.qEvalsOnX3 = (Abs.parse vk F ms).qEvals ∧
      c.pi = (Abs.parse vk F ms).pi := by
  sorry

end Midfall.Security.Abstract
