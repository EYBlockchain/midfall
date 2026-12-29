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

/-- The opening part of the concatenated reads is the second part. -/
theorem opening_ofParts_gen {G : Type} [One G] (P : ProtocolPlan)
    (a : FirstReads (Fr p) G) (b : OpenReads (Fr p) G)
    (h : a.pts.length + 2 = P.points.length) :
    (Reads.ofParts a b).opening P = b := by
  have hl : P.points = (P.commitments.map .com ++ (List.range P.limbs).map .limb) ++
      [.fCom, .pi] := rfl
  have hn : a.pts.length =
      (P.commitments.map ProofPoint.com ++ (List.range P.limbs).map ProofPoint.limb).length := by
    rw [hl, List.length_append] at h
    exact Nat.add_right_cancel h
  have hf : P.points.idxOf .fCom = a.pts.length := by
    rw [hl, List.idxOf_append_of_notMem (by simp), hn]
    rfl
  have hp : P.points.idxOf .pi = a.pts.length + 1 := by
    rw [hl, List.idxOf_append_of_notMem (by simp), hn]
    rfl
  simp [Reads.opening, Reads.ptNamed, Reads.ofParts, hf, hp, List.getD_eq_getElem?_getD]

theorem tm_bind_ok2 {A B : Type} {m : TranscriptM A} {f : A → TranscriptM B}
    {t t' : Transcript} {b : B} (h : (m >>= f).run t = .ok (b, t')) :
    ∃ a t₁, m.run t = .ok (a, t₁) ∧ (f a).run t₁ = .ok (b, t') := by
  rw [StateT.run_bind] at h
  obtain ⟨⟨a, t₁⟩, h1, h2⟩ := Midfall.Proofs.bind_ok h
  exact ⟨a, t₁, h1, h2⟩

theorem tm_lift_bind_ok2 {A B : Type} {m : Except Fault A} {f : A → TranscriptM B}
    {t t' : Transcript} {b : B} (h : (StateT.lift m >>= f).run t = .ok (b, t')) :
    ∃ a, m = .ok a ∧ (f a).run t = .ok (b, t') := by
  cases m with
  | error e => cases h
  | ok a => exact ⟨a, rfl, h⟩

theorem tm_pure_ok2 {A : Type} {x a : A} {t t' : Transcript}
    (h : (pure x : TranscriptM A).run t = .ok (a, t')) : x = a := by
  cases h; rfl

/-- **M1 for the opening. In words.** On a successful run, the opening phases squeeze the chain's
    `x1`, `x2`, `x3` (cut as the feature says) and `x4`, and read the parsed `f_com`, evaluations
    at `x3` and `pi`.
    **Hypotheses.** As `run_reads`.
    **Does not say** anything about the first half (`challenge_eq`).
    **Proof.** `FirstHalf.resume`-style: the state after the first half is the chain state after
    the evaluation round; phase A squeezes twice, phase B reads one point, squeezes, reads one
    scalar per point set, phase C squeezes and reads one point; no byte is left, so the number of
    point sets read is the schedule's `pointSetCount`. -/
theorem challenge_eq_open_via (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (hE : EnvOk E F) (hk : KeyShape vk F)
    (hms : ms.map Msg.slot = schedule vk F) (hni : inst.size < 2 ^ 31)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (qs : Array (VerifierQuery (Fr p) G₁)) (cp : ChunkPartials p)
    (a : MultiPrepare.PhaseA (Fr p) G₁)
    (b : MultiPrepare.PhaseB (Fr p) G₁) (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (hrun : Abs.RunOkVia cp E H F params vk inst ms tr alg qs a b c) :
    a.x1 = (Abs.challenges H E F vk inst ms).x1 ∧ a.x2 = (Abs.challenges H E F vk inst ms).x2 ∧
      b.x3 = (Abs.challenges H E F vk inst ms).x3 ∧ c.x4 = (Abs.challenges H E F vk inst ms).x4 ∧
      b.fCom = (Abs.parse vk F ms).fCom ∧ b.qEvalsOnX3 = (Abs.parse vk F ms).qEvals ∧
      c.pi = (Abs.parse vk F ms).pi := by

  obtain ⟨t₁, hrun1, t₂, t₃, t₄, hA, hB, hC, hempty⟩ := hrun.runs
  have hA' := hA; rw [hE.dummy] at hA'
  obtain ⟨phaseChunks, multMsgs, permMsgs, trashMsgs, limbMsgs, evalMsgs, openMsgs,
    rdT, s, hmsEq, hfirstRun, hrest⟩ :=
    firstT_run E H F vk inst (Midfall.Gen.ProtocolPlan.ofKey vk F) rfl hk.trace ms hms
  dsimp only at hrest
  obtain ⟨hPtsT, hUserT, hThetaT, hBetaT, hGammaT, hTrashT, hYT, hXT, hEvalsT, hStateT,
    hRestT, hphaseLen, hmultLen, hpermLen, htrashLen, hlimbLen, hevalLen, hopenSlots,
    hTraceG1, hLimbG1, hEvalFr⟩ := hrest
  obtain ⟨htr, halg, hSame, hptsLenT, hevalsLenT, huserLenT⟩ :=
    firstT_mirror E H F vk inst hE hk hni ms rdT s hfirstRun tr alg t₁ hrun1
  let P0 := Midfall.Gen.ProtocolPlan.ofKey vk F
  obtain ⟨fCom0, qEvals0, pi0, hopenMsg, hqLen⟩ :=
    split_openMsgs (p := p) (G := G₁) (pointSetCount vk F) openMsgs hopenSlots
  have hevalLen' : evalMsgs.length = (evalReads vk F).length := by
    rw [hevalLen, evals_length_ofKey vk F hk.trace.counts]
  have hdropPrefix := drop_prefixCount_eq vk F phaseChunks multMsgs permMsgs trashMsgs
    limbMsgs evalMsgs openMsgs ms hmsEq hphaseLen hmultLen hpermLen htrashLen hlimbLen
  have hdropSum : ms.drop ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum =
      evalMsgs ++ openMsgs := by
    rw [prefix_sum_eq_prefixCount, hdropPrefix]
  let stOpen := chainEnd H (head E vk inst)
    (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms)
  let blocksOpen := blocks.go E (openingRounds vk F) (evalMsgs ++ openMsgs)
  have hfieldsOpen : chainFields (p := p) H stOpen blocksOpen =
      chainFields (p := p) H stOpen
        (blocks.go E (openingRounds vk F)
          (evalMsgs ++ (Msg.g1 fCom0 :: (qEvals0.map Msg.fr ++ [Msg.g1 pi0])))) := by
    simp only [blocksOpen, hopenMsg]
  have hEndOpen : chainEnd H stOpen blocksOpen =
      chainEnd H stOpen
        (blocks.go E (openingRounds vk F)
          (evalMsgs ++ (Msg.g1 fCom0 :: (qEvals0.map Msg.fr ++ [Msg.g1 pi0])))) := by
    simp only [blocksOpen, hopenMsg]
  have hsShape : s = ⟨stOpen ++ encodeContractProof (p := p) E.g1 evalMsgs, openMsgs⟩ := by
    cases s with
    | mk st rest =>
        simp only [Sponge.mk.injEq]
        exact ⟨hStateT, hRestT⟩
  let bOpen : OpenReads (Fr p) G₁ :=
    { x1 := (chainFields (p := p) H stOpen blocksOpen).getD 0 0
      x2 := (chainFields (p := p) H stOpen blocksOpen).getD 1 0
      fCom := fCom0
      x3 := cutX3 false ((chainFields (p := p) H stOpen blocksOpen).getD 2 0)
      qEvals := qEvals0
      x4 := (chainFields (p := p) H stOpen blocksOpen).getD 3 0
      pi := pi0 }
  have hrunOpenT : (openT (q := p) E.g1 H false (pointSetCount vk F)).run s =
      some (bOpen, ⟨chainEnd H stOpen blocksOpen, []⟩) := by
    rw [hsShape]
    have h := openT_run_of_slots E H false vk F stOpen evalMsgs fCom0 qEvals0 pi0
      hevalLen' hqLen
    dsimp only at h
    rw [← hfieldsOpen, ← hEndOpen] at h
    simpa [bOpen, blocksOpen, hopenMsg] using h
  let rd : Reads (Fr p) G₁ := Reads.ofParts rdT bOpen
  have hopen : rd.opening P0 = bOpen :=
    opening_ofParts_gen P0 rdT bOpen hptsLenT
  have hptsLen : rd.pts.length = P0.points.length := by
    change (rdT.pts ++ [bOpen.fCom, bOpen.pi]).length = P0.points.length
    simpa using hptsLenT
  obtain ⟨S⟩ := openSteps_of_openT E H F vk P0 rd t₁ s
    ⟨chainEnd H stOpen blocksOpen, []⟩ bOpen hE.codec hE.small hSame hrunOpenT rfl hopen hptsLen
  -- parse matches the opening split
  have hdropPref : ms.drop (prefixCount vk F) = evalMsgs ++ openMsgs := by
    have h := hdropSum
    rw [prefix_sum_eq_prefixCount vk F] at h
    exact h
  have hparseRest : ms.drop ((commitReads vk F).length + (evalReads vk F).length) =
      openMsgs := by
    have hlen : (commitReads vk F).length + (evalReads vk F).length =
        prefixCount vk F + (evalReads vk F).length := by
      rw [commitReads_length_prefixCount vk F]
    rw [hlen, ← List.drop_drop, hdropPref, ← hevalLen', List.drop_left]
  have hscalars_fr : ∀ (xs : List (Fr p)),
      Abstract.scalarsOf (xs.map (fun x => (Msg.fr x : Msg (Fr p) G₁))) = xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons x xs ih =>
        change x :: Abstract.scalarsOf (xs.map (fun x => (Msg.fr x : Msg (Fr p) G₁))) = x :: xs
        rw [ih]
  have hpoints_g1 : ∀ (Q : G₁) (xs : List (Msg (Fr p) G₁)),
      Abstract.points (Msg.g1 Q :: xs) = Q :: Abstract.points xs := by
    intro Q xs
    change List.filterMap (fun m => match m with | .g1 Q => some Q | .fr _ => none)
      (Msg.g1 Q :: xs) = Q :: List.filterMap (fun m => match m with
        | .g1 Q => some Q | .fr _ => none) xs
    simp
  have hparseFCom : (Abs.parse vk F ms).fCom = fCom0 := by
    unfold Abs.parse
    dsimp only
    rw [hparseRest, hopenMsg]
    simp only [List.take_succ_cons, List.take_zero, List.drop_zero, List.cons_append,
      List.nil_append, List.append_assoc]
    change (Abstract.points [Msg.g1 fCom0]).headD 1 = fCom0
    rw [hpoints_g1 fCom0 []]
    rfl
  have hparseQ : (Abs.parse vk F ms).qEvals = qEvals0 := by
    unfold Abs.parse
    dsimp only
    rw [hparseRest, hopenMsg]
    have hdrop1 : (Msg.g1 fCom0 :: (qEvals0.map (fun x => (Msg.fr x : Msg (Fr p) G₁)) ++
        [Msg.g1 pi0])).drop 1 =
        qEvals0.map (fun x => (Msg.fr x : Msg (Fr p) G₁)) ++ [Msg.g1 pi0] := rfl
    rw [hdrop1]
    have htake : (qEvals0.map (fun x => (Msg.fr x : Msg (Fr p) G₁)) ++ [Msg.g1 pi0]).take
        (pointSetCount vk F) = qEvals0.map (fun x => (Msg.fr x : Msg (Fr p) G₁)) := by
      rw [List.take_append, List.length_map, ← hqLen]
      simp
    rw [htake, hscalars_fr]
  have hparsePi : (Abs.parse vk F ms).pi = pi0 := by
    unfold Abs.parse
    dsimp only
    rw [hparseRest, hopenMsg]
    have hdrop : (Msg.g1 fCom0 :: (qEvals0.map (fun x => (Msg.fr x : Msg (Fr p) G₁)) ++
        [Msg.g1 pi0])).drop (1 + pointSetCount vk F) = [Msg.g1 pi0] := by
      rw [← hqLen, Nat.add_comm 1 qEvals0.length, List.drop_succ_cons,
        ← List.length_map (f := fun x => (Msg.fr x : Msg (Fr p) G₁)), List.drop_left]
    rw [hdrop]
    change (Abstract.points [Msg.g1 pi0]).headD 1 = pi0
    rw [hpoints_g1 pi0 []]
    rfl
  -- phase A
  have hA'' := hA'
  unfold phaseA at hA''
  simp only [Bool.false_eq_true, ite_false, pure_bind] at hA''
  obtain ⟨x1A, tA1, hx1A, hA''⟩ := tm_bind_ok2 hA''
  obtain ⟨x2A, tA2, hx2A, hA''⟩ := tm_bind_ok2 hA''
  obtain ⟨⟨cmA, psA⟩, hgroupA, hA''⟩ := tm_lift_bind_ok2 hA''
  obtain ⟨⟨qcA, qeA, ptsA⟩, hbuildA, hA''⟩ := tm_lift_bind_ok2 hA''
  have hrecA : (⟨x1A, x2A, qcA, qeA, ptsA⟩ : MultiPrepare.PhaseA (Fr p) G₁) = a :=
    tm_pure_ok2 hA''
  have ht₂A : tA2 = t₂ := (Prod.mk.inj (Except.ok.inj hA'')).2
  obtain ⟨hx1eq, htA1⟩ := Prod.mk.inj (Except.ok.inj (hx1A.symm.trans S.x1))
  have hx2A' : (tmSqueezeChallenge (p := p)).run S.a1 = .ok (x2A, tA2) := by
    rwa [htA1] at hx2A
  obtain ⟨hx2eq, htA2⟩ := Prod.mk.inj (Except.ok.inj (hx2A'.symm.trans S.x2))
  have ht₂ : t₂ = S.a2 := by rw [← ht₂A, htA2]
  have hax1 : a.x1 = rd.x1 := by
    rw [← hrecA]; exact hx1eq
  have hax2 : a.x2 = rd.x2 := by
    rw [← hrecA]; exact hx2eq
  have hqsize : a.qEvalSets.size = pointSetCount vk F :=
    phaseA_qEvalSets_size_via E F vk inst H ms hE hk tr alg t₁ hrun1 qs cp hrun.lin a t₂ hA'
  have hrdF : rd.ptNamed P0 .fCom = fCom0 := by
    have h := congrArg (fun o : OpenReads (Fr p) G₁ => o.fCom) hopen
    simpa [Reads.opening, bOpen] using h
  have hrdPi : rd.ptNamed P0 .pi = pi0 := by
    have h := congrArg (fun o : OpenReads (Fr p) G₁ => o.pi) hopen
    simpa [Reads.opening, bOpen] using h
  -- phase B
  have hB' := hB
  rw [ht₂] at hB'
  unfold phaseB at hB'
  obtain ⟨fComB, tB1, hreadF, hB'⟩ := tm_bind_ok2 hB'
  obtain ⟨x3rawB, tB2, hsq3, hB'⟩ := tm_bind_ok2 hB'
  obtain ⟨qB, tB3, hqread, hB'⟩ := tm_bind_ok2 hB'
  obtain ⟨feB, hfeok, hB'⟩ := tm_lift_bind_ok2 hB'
  have hrecB : (⟨fComB, x3rawB,
      if F.truncatedChallenges then truncate E.field.numBits x3rawB else x3rawB,
      qB, feB⟩ : MultiPrepare.PhaseB (Fr p) G₁) = b :=
    tm_pure_ok2 hB'
  have ht₃B : tB3 = t₃ := (Prod.mk.inj (Except.ok.inj hB')).2
  obtain ⟨hfComEq, htB1⟩ := Prod.mk.inj (Except.ok.inj (hreadF.symm.trans S.fCom))
  have hsq3' : (tmSqueezeChallenge (p := p)).run S.a3 = .ok (x3rawB, tB2) := by
    rwa [htB1] at hsq3
  obtain ⟨hx3rawEq, htB2⟩ := Prod.mk.inj (Except.ok.inj (hsq3'.symm.trans S.x3))
  have hqread' : ((List.range (pointSetCount vk F)).mapM fun _ =>
      tmRead (hashableFr (p := p))).run S.a4 = .ok (qB, tB3) := by
    rw [hqsize] at hqread
    rwa [htB2] at hqread
  obtain ⟨hqEq, htB3⟩ := Prod.mk.inj (Except.ok.inj (hqread'.symm.trans S.qEvals))
  have ht₃ : t₃ = S.a5 := by rw [← ht₃B, htB3]
  have hbfCom : b.fCom = fCom0 := by
    rw [← hrecB]
    exact hfComEq.trans hrdF
  have hbx3raw : b.x3raw = rd.x3 := by
    rw [← hrecB]; exact hx3rawEq.trans S.x3raw_eq
  have hbq : b.qEvalsOnX3 = qEvals0 := by
    rw [← hrecB]
    change qB = qEvals0
    exact hqEq.trans rfl
  -- phase C
  have hC' := hC
  rw [ht₃] at hC'
  unfold phaseC at hC'
  obtain ⟨x4C, tC1, hx4C, hC'⟩ := tm_bind_ok2 hC'
  obtain ⟨fcC, hfcC, hC'⟩ := tm_lift_bind_ok2 hC'
  obtain ⟨vC, hvC, hC'⟩ := tm_lift_bind_ok2 hC'
  obtain ⟨piC, tC2, hpiC, hC'⟩ := tm_bind_ok2 hC'
  have hrecC : (⟨x4C, fcC, vC, piC, _⟩ : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ) = c :=
    tm_pure_ok2 hC'
  have ht₄C : tC2 = t₄ := (Prod.mk.inj (Except.ok.inj hC')).2
  obtain ⟨hx4Ceq, htC1⟩ := Prod.mk.inj (Except.ok.inj (hx4C.symm.trans S.x4))
  have hpiC' : (tmRead (hashableG1 E.g1)).run S.a6 = .ok (piC, tC2) := by
    rwa [htC1] at hpiC
  obtain ⟨hpiEq, htC2⟩ := Prod.mk.inj (Except.ok.inj (hpiC'.symm.trans S.pi))
  have hcx4 : c.x4 = rd.x4 := by
    rw [← hrecC]; exact hx4Ceq
  have hcpi : c.pi = pi0 := by
    rw [← hrecC]
    exact hpiEq.trans hrdPi
  -- chain fields of the opening rounds
  let ps := (P0.advicePhases.map List.length).zip (P0.challengePhases.map List.length)
  let nU := (ps.map Prod.snd).sum
  let fieldsPrefix := chainFields (p := p) H (head E vk inst)
    (blocks.go E (traceRounds vk F ++ algebraRounds vk F) ms)
  let openingFields := chainFields (p := p) H stOpen blocksOpen
  have hfieldsPrefixLen : fieldsPrefix.length = nU + 6 := by
    dsimp only [fieldsPrefix]
    rw [chainFields_length, blocks_go_map_snd, traceRounds_eq_ofKey vk F hk.trace]
    simp [algebraRounds, ps, nU, P0, List.sum_append, List.map_append, List.append_assoc]
  have hps_snd : ps.map Prod.snd = P0.challengePhases.map List.length := by
    dsimp only [ps, P0]
    exact List.map_snd_zip (by simp [Midfall.Gen.ProtocolPlan.ofKey])
  have hchLen : P0.challengePhases.map List.length =
      vk.cs.phases.map (fun ph => phaseChallenges vk.cs ph) := by
    simp only [P0, Midfall.Gen.ProtocolPlan.ofKey, List.map_map]
    congr 1
    funext ph
    exact (phaseChallenges_eq_gen_length vk.cs hk.trace.challengeSize ph).symm
  have hnUeq : nU = (vk.cs.phases.map (fun ph => phaseChallenges vk.cs ph)).sum := by
    dsimp only [nU]
    rw [hps_snd, hchLen]
  let csFull : List (Fr p) :=
    (chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest
  let fieldsAll : List (Fr p) :=
    chainFields (p := p) H (head E vk inst) (blocks.go E (rounds vk F) ms)
  have hcsFull : csFull = fieldsAll := by
    dsimp only [csFull, fieldsAll]
    rw [← chainFields_eq_map_chainDigests, chainFields_blocks]
  have hfieldsAll : fieldsAll = fieldsPrefix ++ openingFields := by
    have h1 : fieldsAll = chainFields (p := p) H (ByteArray.empty : Bytes)
        (blocks E vk F inst ms) := (chainFields_blocks E H vk F inst ms).symm
    rw [h1]
    have hsplit := chainFields_blocks_split E H F vk inst ms
    have hblockEq : blocks.go E (openingRounds vk F)
        (ms.drop ((traceRounds vk F ++ algebraRounds vk F).map Prod.fst).sum) = blocksOpen := by
      rw [hdropSum]
    rw [hsplit, hblockEq]
  have hAllActual : (chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest =
      fieldsPrefix ++ openingFields := by
    simpa only [csFull] using hcsFull.trans hfieldsAll
  have hget0 : ((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest |>.drop nU).getD 6 0 =
      openingFields.getD 0 0 := by
    rw [hAllActual, List.drop_append_of_le_length (by rw [hfieldsPrefixLen]; omega)]
    have hlen : (fieldsPrefix.drop nU).length = 6 := by
      rw [List.length_drop, hfieldsPrefixLen]; omega
    rw [← hlen]
    simpa using getD_append_left_len (fieldsPrefix.drop nU) openingFields 0 0
  have hget1 : ((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest |>.drop nU).getD 7 0 =
      openingFields.getD 1 0 := by
    rw [hAllActual, List.drop_append_of_le_length (by rw [hfieldsPrefixLen]; omega)]
    have hlen : (fieldsPrefix.drop nU).length = 6 := by
      rw [List.length_drop, hfieldsPrefixLen]; omega
    have hidx : 7 = (fieldsPrefix.drop nU).length + 1 := by omega
    rw [hidx]
    simpa using getD_append_left_len (fieldsPrefix.drop nU) openingFields 0 1
  have hget2 : ((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest |>.drop nU).getD 8 0 =
      openingFields.getD 2 0 := by
    rw [hAllActual, List.drop_append_of_le_length (by rw [hfieldsPrefixLen]; omega)]
    have hlen : (fieldsPrefix.drop nU).length = 6 := by
      rw [List.length_drop, hfieldsPrefixLen]; omega
    have hidx : 8 = (fieldsPrefix.drop nU).length + 2 := by omega
    rw [hidx]
    simpa using getD_append_left_len (fieldsPrefix.drop nU) openingFields 0 2
  have hget3 : ((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest |>.drop nU).getD 9 0 =
      openingFields.getD 3 0 := by
    rw [hAllActual, List.drop_append_of_le_length (by rw [hfieldsPrefixLen]; omega)]
    have hlen : (fieldsPrefix.drop nU).length = 6 := by
      rw [List.length_drop, hfieldsPrefixLen]; omega
    have hidx : 9 = (fieldsPrefix.drop nU).length + 3 := by omega
    rw [hidx]
    simpa using getD_append_left_len (fieldsPrefix.drop nU) openingFields 0 3
  have hAbsX1 : (Abs.challenges H E F vk inst ms).x1 = openingFields.getD 0 0 := by
    dsimp only [Abs.challenges]
    rw [← hnUeq]
    exact hget0
  have hAbsX2 : (Abs.challenges H E F vk inst ms).x2 = openingFields.getD 1 0 := by
    dsimp only [Abs.challenges]
    rw [← hnUeq]
    exact hget1
  have hAbsX3 : (Abs.challenges H E F vk inst ms).x3 =
      if F.truncatedChallenges then truncate E.field.numBits (openingFields.getD 2 0)
      else openingFields.getD 2 0 := by
    dsimp only [Abs.challenges]
    rw [← hnUeq]
    show (if F.truncatedChallenges then truncate E.field.numBits
      (((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest).drop nU |>.getD 8 0)
      else (((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest).drop nU |>.getD 8 0)) = _
    rw [hget2]
  have hAbsX4 : (Abs.challenges H E F vk inst ms).x4 = openingFields.getD 3 0 := by
    dsimp only [Abs.challenges]
    rw [← hnUeq]
    exact hget3
  -- read values equal the opening fields
  have hrdx1 : rd.x1 = openingFields.getD 0 0 := by
    simp [rd, Reads.ofParts, bOpen, openingFields]
  have hrdx2 : rd.x2 = openingFields.getD 1 0 := by
    simp [rd, Reads.ofParts, bOpen, openingFields]
  have hrdx3 : rd.x3 = openingFields.getD 2 0 := by
    simp [rd, Reads.ofParts, bOpen, openingFields, cutX3]
  have hrdx4 : rd.x4 = openingFields.getD 3 0 := by
    simp [rd, Reads.ofParts, bOpen, openingFields]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hax1.trans (hrdx1.trans hAbsX1.symm)
  · exact hax2.trans (hrdx2.trans hAbsX2.symm)
  · rw [← hrecB]
    change (if F.truncatedChallenges then truncate E.field.numBits x3rawB else x3rawB) =
      (Abs.challenges H E F vk inst ms).x3
    rw [hx3rawEq, S.x3raw_eq, hrdx3, ← hAbsX3]
  · exact hcx4.trans (hrdx4.trans hAbsX4.symm)
  · exact hbfCom.trans hparseFCom.symm
  · exact hbq.trans hparseQ.symm
  · exact hcpi.trans hparsePi.symm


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
  exact challenge_eq_open_via E H F params vk inst ms hE hk hms hni tr alg qs
    (rustPartials (p := p)) a b c ⟨hrun.runs, hrun.lin, hrun.check⟩


end Midfall.Security.Abstract
