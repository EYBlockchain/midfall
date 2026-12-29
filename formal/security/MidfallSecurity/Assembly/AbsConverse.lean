import MidfallSecurity.Assembly.Layers
import MidfallSecurity.Abstract.RunChain
import MidfallSecurity.Completeness.Stages
import MidfallSecurity.Abstract.RowOpening
import MidfallSecurity.Abstract.RowLinearize
import MidfallSecurity.Abstract.RowPairing
import MidfallSecurity.Opening.Code.Run
import MidfallSecurity.Opening.Code.Labels
import MidfallSecurity.Opening.Code.Grouping
import MidfallSecurity.Opening.Code.BuildQ
import MidfallSecurity.Opening.Code.FEval
import MidfallSecurity.Opening.Code.Final
import MidfallSecurity.Opening.Code.Interp
import Midfall.Proofs.Algebra.Schedule.PointSets

/-!
# Assembly.AbsConverse: the converse half of T1, conditional on the stage runs

`absRefinesVerify_of_linearize_open` proves `Assembly.AbsRefinesVerify` assuming that, on a
scheduled run, `linearizeAt` and the three opening phases succeed and consume the proof
(`hstage`). The abstract state `Abs.Accepts` then determines the run's claims, point sets,
`fEval`, `finalCom`, `v` and pairing equation, and `verifyMsgs_of_stages` assembles acceptance.

This file also supplies `RunNoCheck` and the check-free opening challenge/read lemma
`challenge_eq_open_of_runs` (copied from `Abstract/RunChain.challenge_eq_open_via`, dropping its
pairing-check field), and `openRun_parts`.  Under the stage hypothesis, C10 `LabelsCover` is not an
additional assumption: `linearize_labelsCover` discharges it, and C32 uniqueness is not used.
The remaining gap is proving the stage hypothesis itself from `KeyOf` and `Abs.Accepts` (the
formula-to-Reference identity direction and the opening construction).
-/


set_option autoImplicit false

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Completeness
open Midfall.Proofs.Algebra.Stages
open Midfall.Gen (ProtocolPlan ProofPoint)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- A partial run of the Reference verifier: the first half, linearization and opening phases
    succeed, without the pairing check. Used to state the opening challenge/read lemma without
    assuming the check one wants to prove. -/
structure RunNoCheck (cp : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (qs : Array (VerifierQuery (Fr p) G₁))
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ) : Prop where
  runs : ∃ t₁, runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁) ∧
    ∃ t₂ t₃ t₄,
      (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t₁ = .ok (a, t₂) ∧
      (phaseB E.g1 E.field F a).run t₂ = .ok (b, t₃) ∧
      (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run t₃ = .ok (c, t₄) ∧
      t₄.buffer.size = t₄.pos
  lin : Midfall.Proofs.ZeroSafe.linearizeAtVia cp E F vk inst tr alg = .ok qs


theorem challenge_eq_open_of_runs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (hE : EnvOk E F) (hk : KeyShape vk F)
    (hms : ms.map Msg.slot = schedule vk F) (hni : inst.size < 2 ^ 31)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (qs : Array (VerifierQuery (Fr p) G₁)) (cp : ChunkPartials p)
    (a : MultiPrepare.PhaseA (Fr p) G₁)
    (b : MultiPrepare.PhaseB (Fr p) G₁) (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (hrun : RunNoCheck cp E H F params vk inst ms tr alg qs a b c) :
    a.x1 = (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x1 ∧ a.x2 = (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x2 ∧
      b.x3 = (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x3 ∧ c.x4 = (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x4 ∧
      b.fCom = (Midfall.Security.Abstract.Abs.parse vk F ms).fCom ∧ b.qEvalsOnX3 = (Midfall.Security.Abstract.Abs.parse vk F ms).qEvals ∧
      c.pi = (Midfall.Security.Abstract.Abs.parse vk F ms).pi := by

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
  have hparseFCom : (Midfall.Security.Abstract.Abs.parse vk F ms).fCom = fCom0 := by
    unfold Midfall.Security.Abstract.Abs.parse
    dsimp only
    rw [hparseRest, hopenMsg]
    simp only [List.take_succ_cons, List.take_zero, List.drop_zero, List.cons_append,
      List.nil_append, List.append_assoc]
    change (Abstract.points [Msg.g1 fCom0]).headD 1 = fCom0
    rw [hpoints_g1 fCom0 []]
    rfl
  have hparseQ : (Midfall.Security.Abstract.Abs.parse vk F ms).qEvals = qEvals0 := by
    unfold Midfall.Security.Abstract.Abs.parse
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
  have hparsePi : (Midfall.Security.Abstract.Abs.parse vk F ms).pi = pi0 := by
    unfold Midfall.Security.Abstract.Abs.parse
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
  have hAbsX1 : (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x1 = openingFields.getD 0 0 := by
    dsimp only [Midfall.Security.Abstract.Abs.challenges]
    rw [← hnUeq]
    exact hget0
  have hAbsX2 : (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x2 = openingFields.getD 1 0 := by
    dsimp only [Midfall.Security.Abstract.Abs.challenges]
    rw [← hnUeq]
    exact hget1
  have hAbsX3 : (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x3 =
      if F.truncatedChallenges then truncate E.field.numBits (openingFields.getD 2 0)
      else openingFields.getD 2 0 := by
    dsimp only [Midfall.Security.Abstract.Abs.challenges]
    rw [← hnUeq]
    show (if F.truncatedChallenges then truncate E.field.numBits
      (((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest).drop nU |>.getD 8 0)
      else (((chainDigests H ByteArray.empty (blocks E vk F inst ms)).map frOfDigest).drop nU |>.getD 8 0)) = _
    rw [hget2]
  have hAbsX4 : (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x4 = openingFields.getD 3 0 := by
    dsimp only [Midfall.Security.Abstract.Abs.challenges]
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
      (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x3
    rw [hx3rawEq, S.x3raw_eq, hrdx3, ← hAbsX3]
  · exact hcx4.trans (hrdx4.trans hAbsX4.symm)
  · exact hbfCom.trans hparseFCom.symm
  · exact hbq.trans hparseQ.symm
  · exact hcpi.trans hparsePi.symm


/-- Split a successful `openRun` into its three phases, with the output pair of the third
    phase equal to the result. -/
theorem openRun_parts (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (qs : Array (VerifierQuery (Fr p) G₁)) (t₁ : Transcript)
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) (t₂ : Transcript)
    (h : openRun E F qs t₁ = .ok (g, t₂)) :
    ∃ (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
      (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ) (tA tB tC : Transcript),
      (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t₁ = .ok (a, tA) ∧
      (phaseB E.g1 E.field F a).run tA = .ok (b, tB) ∧
      (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run tB = .ok (c, tC) ∧
      c.dual = g ∧ tC = t₂ := by
  unfold openRun Pcs.kzg Midfall.Halo2.multiPrepare at h
  simp only [StateT.run_bind] at h
  cases hA : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries qs).run t₁ with
  | error e => simp [hA, bind, Except.bind] at h
  | ok va =>
    obtain ⟨a, s₂⟩ := va
    simp only [hA, bind, Except.bind] at h
    cases hB : (phaseB E.g1 E.field F a).run s₂ with
    | error e => simp [hB] at h
    | ok vb =>
      obtain ⟨b, s₃⟩ := vb
      simp only [hB] at h
      cases hC : (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run s₃ with
      | error e => simp [hC] at h
      | ok vc =>
        obtain ⟨c, s₄⟩ := vc
        simp only [hC] at h
        obtain ⟨hg, ht⟩ : c.dual = g ∧ s₄ = t₂ := by
          simpa [StateT.run, StateT.pure, pure, Except.pure] using h
        exact ⟨a, b, c, s₂, s₃, s₄, rfl, hB, hC, hg, ht⟩

set_option maxHeartbeats 2000000 in
/-- **T1's missing converse, conditional on the linearization and opening stages succeeding
    without the pairing check.**
    Given the first half's run and the opening phases' successful runs (but no pairing check),
    an accepted abstract state `V` forces the run's two points to satisfy the pairing equation:
    the abstract claims and sets determine the run's opening formulas, and the abstract pairing
    row is the run's pairing equation. `verifyMsgs_of_stages` then assembles acceptance. -/
theorem absRefinesVerify_of_linearize_open
    (hstage : ∀ (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
      (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
      (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript),
      EnvOk E F → KeyShape vk F → ms.map Msg.slot = schedule vk F → inst.size < 2 ^ 31 →
      runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁) →
      ∃ (qs : Array (VerifierQuery (Fr p) G₁))
        (g : DualMSM (Fr p) G₁ G₂ Gₜ) (t₂ : Transcript),
        linearizeAt E F vk inst tr alg = .ok qs ∧
          openRun E F qs t₁ = .ok (g, t₂) ∧ t₂.assertEmpty = .ok ()) :
    AbsRefinesVerify (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) := by
  intro E H F params vk τ C N hE hD hS hK inst ms hni hms hacc
  unfold absAccepts at hacc
  rcases hacc with ⟨V, hV⟩
  obtain ⟨tr, alg, t₁, hrun⟩ :=
    firstHalf_ok (P := P) E H F τ vk inst ms hE hK hms hni
  obtain ⟨qs, g, t₂, hlin, hopen, hempty⟩ :=
    hstage E H F vk inst ms tr alg t₁ hE hK.shape hms hni hrun
  obtain ⟨a, b, c, tA, tB, tC, hA, hB, hC, hgDual, htCt2⟩ :=
    openRun_parts E F qs t₁ g t₂ hopen
  have hbuf : t₂.buffer.size = t₂.pos := (assertEmpty_ok_iff t₂).mp hempty
  have hbufC : tC.buffer.size = tC.pos := by rw [htCt2]; exact hbuf
  obtain ⟨rd, htr, halg, hpts, hevlen, heveq, hlimbs, hcomPre⟩ :=
    run_reads_strong E H F vk inst ms hE hK.shape hms hni tr alg t₁ hrun
  rw [halg] at hlimbs
  have hrunR : runUpToAlgebra E H F vk inst (msgsWire E ms) =
      .ok ((traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd,
            algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd), t₁) := by
    simpa [htr, halg] using hrun
  have hlinR : linearizeAt E F vk inst
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) = .ok qs := by
    simpa [htr, halg] using hlin
  let rnc : RunNoCheck (rustPartials (p := p)) E H F params vk inst ms
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) qs a b c :=
    { runs := ⟨t₁, hrunR, tA, tB, tC, hA, hB, hC, hbufC⟩
      lin := by
        simpa [Midfall.Proofs.ZeroSafe.linearizeAtVia_rust] using hlinR }
  obtain ⟨hu, hθ, hβ, hγ, htrash, hy, hx⟩ :=
    challenge_eq E H F vk inst ms hE hK.shape hms hni
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) t₁ hrunR
  obtain ⟨hx1, hx2, hx3, hx4, hf, hq, hpi⟩ :=
    challenge_eq_open_of_runs E H F params vk inst ms hE hK.shape hms hni
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd)
      qs (rustPartials (p := p)) a b c rnc
  obtain ⟨ids, hids⟩ := ids_of_linearize E F vk inst
    (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
    (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) qs hlinR
  have hlast := fun hxn hsf => linLast_row E F vk inst
    (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
    (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) qs ids hxn hsf hids hlinR
  have hlast0 := hlast rfl rfl
  have hqs := queries_row E F vk inst hE hK.shape rd hpts hevlen qs hlinR
  obtain ⟨hfx, ⟨ie, hie1, hie2⟩, hae, hpc, hpe, hle, hte⟩ :=
    algebraOf_named vk F inst hK.shape rd hevlen
  obtain ⟨bf, hbf, -⟩ := hK.shape.blinding
  have hx' : rd.x = (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x := hx
  have huser : (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).challenges =
      (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).user := Array.toList_inj.1 hu
  have ht := rowLin_traceShape vk F rd
  have ha := rowLin_algebraShape vk F inst rd hK.shape.trace
  have hc : (if F.committedInstances then (solCommitted : Array (Array G₁))
      else arrayReplicate (solInstances inst).size (#[] : Array G₁)).size = 1 := by
    rw [hK.shape.trace.committed]; rfl
  obtain ⟨hadvq, hfixq⟩ := rowLin_queryBounds E F vk inst hK.shape rd qs hlinR
  have hlast' : (Midfall.Security.Abstract.Abs.claimsOf qs).getLast? = some ((Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x,
      Midfall.Security.Abstract.Abs.linComOf vk (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x
        (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).y (Midfall.Security.Abstract.Abs.parse vk F ms).limbs ids,
      Midfall.Security.Abstract.Abs.linEvalOf (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).y ids) := by
    have hY : rd.y = (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).y := by
      simpa [traceOf] using hy
    have hlimbsList : (List.map (fun i => rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F)
        (.limb i)) (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).limbs)) =
        (Midfall.Security.Abstract.Abs.parse vk F ms).limbs := by
      simpa [algebraOf] using hlimbs
    simpa [traceOf, algebraOf, hx', hY, hlimbsList] using hlast0
  have hclaims : Formulas.claimsOf vk F (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x
      (Midfall.Security.Abstract.Abs.parse vk F ms)
      (Midfall.Security.Abstract.Abs.linComOf vk (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x
        (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).y (Midfall.Security.Abstract.Abs.parse vk F ms).limbs ids)
      (Midfall.Security.Abstract.Abs.linEvalOf (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).y ids) = some (Midfall.Security.Abstract.Abs.claimsOf qs) := by
    exact rowLin_claimsOf_eq E F vk inst hK.shape rd (Midfall.Security.Abstract.Abs.parse vk F ms) qs
      (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x
      (Midfall.Security.Abstract.Abs.linComOf vk (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x
        (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).y (Midfall.Security.Abstract.Abs.parse vk F ms).limbs ids)
      (Midfall.Security.Abstract.Abs.linEvalOf (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).y ids)
      (Midfall.Security.Abstract.Abs.linComOf vk (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x
        (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).y (Midfall.Security.Abstract.Abs.parse vk F ms).limbs ids)
      hx'.symm hcomPre hevlen heveq.symm hadvq hfixq hlinR hlast' rfl
  have hslots : qs.toList.map (fun q => Midfall.Reference.Schedule.slotOf q.commitment) =
      (queryShape vk F).map (·.1) := by
    have hseen := (linearizeVia_queries (chunkPartials := rustPartials (p := p)) (F := F)
      (tr := traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (rowLin_traceShape vk F rd)
      (rowLin_algebraShape vk F inst rd hK.shape.trace) hc hlinR).1
    have h := congrArg (List.map Prod.fst) hseen
    simpa [List.map_map, Function.comp_def, seen, shapeAt] using h
  obtain ⟨hseen_qs, frontLin, linLin, hqsLin, hfrontLin⟩ :=
    linearizeVia_queries (chunkPartials := rustPartials (p := p)) (F := F) ht ha hc hlinR
  have hlin_unique : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      Midfall.Reference.Schedule.slotOf q1.commitment = none → Midfall.Reference.Schedule.slotOf q2.commitment = none → q1 = q2 := by
    intro q1 hq1 q2 hq2 h1 h2
    have hlast_of : ∀ q ∈ qs.toList, Midfall.Reference.Schedule.slotOf q.commitment = none → q = linLin := by
      intro q hq hnone
      rw [hqsLin] at hq
      rcases List.mem_append.mp hq with hq | hq
      · have hs := hfrontLin q hq
        rw [hnone] at hs
        simp at hs
      · exact List.mem_singleton.mp hq
    rw [hlast_of q1 hq1 h1, hlast_of q2 hq2 h2]
  have hbeq : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) q1.commitment q2.commitment =
        decide (Midfall.Reference.Schedule.slotOf q1.commitment = Midfall.Reference.Schedule.slotOf q2.commitment) := by
    intro q1 hq1 q2 hq2
    apply kzgCommitBeq_slot
    intro h1 h2
    rw [hlin_unique q1 hq1 q2 hq2 h1 h2]
  have hcom : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      Midfall.Reference.Schedule.slotOf q1.commitment = Midfall.Reference.Schedule.slotOf q2.commitment →
      Opening.refVal q1.commitment = Opening.refVal q2.commitment := by
    intro q1 hq1 q2 hq2 hsame
    cases hs : Midfall.Reference.Schedule.slotOf q1.commitment with
    | none =>
        have h1none : Midfall.Reference.Schedule.slotOf q1.commitment = none := hs
        have h2none : Midfall.Reference.Schedule.slotOf q2.commitment = none := by rw [← hsame]; exact hs
        rw [hlin_unique q1 hq1 q2 hq2 h1none h2none]
    | some slot =>
        have h1s : Midfall.Reference.Schedule.slotOf q1.commitment = some slot := hs
        have h2s : Midfall.Reference.Schedule.slotOf q2.commitment = some slot := by rw [← hsame]; exact hs
        rw [rowLin_refVal_of_slot E F vk inst hK.shape rd qs hadvq hfixq hlinR q1 hq1 slot h1s,
          rowLin_refVal_of_slot E F vk inst hK.shape rd qs hadvq hfixq hlinR q2 hq2 slot h2s]
  have hlab' : ∀ q ∈ qs.toList, Opening.LabelsCover q.commitment := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hk' : k < qs.size := by simpa using hk
    exact linearize_labelsCover E F vk inst
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) qs ht ha hc hlinR ⟨k, hk'⟩
  have hA0 : (phaseA (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false qs).run t₁ =
      .ok (a, tA) := by
    simpa [hE.dummy] using hA
  obtain ⟨sets, hsetsA, hlen, hfresh, hfe, hfc, hvv, hwf⟩ :=
    opening_rows E F hE vk (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x (Midfall.Security.Abstract.Abs.parse vk F ms)
      (Midfall.Security.Abstract.Abs.linComOf vk (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x
        (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).y (Midfall.Security.Abstract.Abs.parse vk F ms).limbs ids)
      (Midfall.Security.Abstract.Abs.linEvalOf (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).y ids)
      qs a b c t₁ tA tB tC hA hB hC hclaims hslots hbeq hcom hlab'
  -- Identity values and denominators, in the form of `identities_eq`.
  have hids' := hids
  rw [hie1, hae, hpe, hle, hte, huser] at hids'
  rw [heveq] at hfx hie2 hpc
  rw [hx'] at hie2
  have hI := identities_eq (δ := E.delta) (vk := vk) (F := F) (inst := inst)
    (ch := Midfall.Security.Abstract.Abs.challenges H E F vk inst ms) (evals := (Midfall.Security.Abstract.Abs.parse vk F ms).evals) (hk := hK.shape)
    (fx := _) (ie := ie) (pc := _)
    (ae := (Formulas.splitEvals vk F (Midfall.Security.Abstract.Abs.parse vk F ms).evals).advice.toArray)
    (pe := (permSetsOf (Formulas.splitEvals vk F (Midfall.Security.Abstract.Abs.parse vk F ms).evals).perm
      (permSets vk)).toArray)
    (le := ((Formulas.splitEvals vk F (Midfall.Security.Abstract.Abs.parse vk F ms).evals).lookups.map fun ev =>
      (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p))).toArray)
    (te := ((Formulas.splitEvals vk F (Midfall.Security.Abstract.Abs.parse vk F ms).evals).trash.map fun t =>
      (⟨t⟩ : Trash.Eval (Fr p))).toArray)
    (hfx := hfx) (hie := hie2) (hae := by simp) (hpc := hpc) (hpe := by simp) (hle := by simp)
    (hte := by simp) (ids := ids)
    (h := by rw [← heveq, ← hx', ← hβ, ← hγ, ← hθ, ← htrash]; exact hids')
  have hVidsList : V.ids.toList = ids.toList :=
    Option.some.inj (hV.identities.symm.trans hI.1)
  have hVids : V.ids = ids := Array.toList_inj.1 hVidsList
  have hVlinEval : V.linEval = Midfall.Security.Abstract.Abs.linEvalOf (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).y ids := by
    unfold Midfall.Security.Abstract.Abs.linEvalOf
    rw [← hVids]
    exact hV.linEval
  have hVlinCom : V.linCom = Midfall.Security.Abstract.Abs.linComOf vk (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).x
      (Midfall.Security.Abstract.Abs.challenges H E F vk inst ms).y (Midfall.Security.Abstract.Abs.parse vk F ms).limbs ids := by
    unfold Midfall.Security.Abstract.Abs.linComOf
    rw [← hVids]
    exact hV.linCom
  have hVqueries : V.queries = Midfall.Security.Abstract.Abs.claimsOf qs := by
    have h1 := hV.queries
    rw [hVlinCom, hVlinEval] at h1
    exact Option.some.inj (h1.symm.trans hclaims)
  have hsetV : Formulas.setsOf ((queryShape vk F).map (·.1)) (Midfall.Security.Abstract.Abs.claimsOf qs) =
      some V.sets := by
    have hg := hV.grouped
    rw [hVqueries] at hg
    exact hg
  have hsets_eq : sets = V.sets := Option.some.inj (hsetsA.symm.trans hsetV)
  have hfeV : b.fEval = V.fEval := by
    rw [hfe, hV.fEval, hx1, hx2, hx3, hq, hsets_eq]
  have hfcV : c.finalCom.eval = V.finalCom := by
    rw [hfc, hV.finalCom, hx4, hx1, hf, hsets_eq]
  have hvvV : c.v = V.v := by
    rw [hvv, hV.v, hx4, hq, hfeV, hsets_eq]
  -- Pairing equation from the abstract state.
  have hpairPi : gsmul τ c.pi =
      c.finalCom.eval * gsmul b.x3 c.pi * (gsmul c.v P.g₁)⁻¹ := by
    have hp := hV.pairing
    rw [← hpi, ← hx3, ← hfcV, ← hvvV] at hp
    exact hp
  -- The two points of `c.dual` and the pairing equation.
  have hpairC : gsmul τ c.dual.left.eval = c.dual.right.eval := by
    obtain ⟨-, _, hleft, hright⟩ := Opening.phaseC_inv hC
    have hleftWf : c.dual.left.Wf := by
      rw [hleft]; exact ⟨rfl, rfl⟩
    have hleftEval : c.dual.left.eval = c.pi := by
      have hleftWf' : (MSMKZG.appendTerm MSMKZG.init 1 c.pi
          (CommitmentLabel.custom "π")).Wf := by
        rw [← hleft]; exact hleftWf
      rw [hleft, Opening.msm_eval_wf hleftWf']
      simp [MSMKZG.appendTerm, MSMKZG.init, gsmul_one]
    let scaled : MSMKZG (Fr p) G₁ :=
      { scalars := #[b.x3, c.v], bases := #[c.pi, (P.g₁)⁻¹],
        labels := #[CommitmentLabel.custom "π", CommitmentLabel.custom "-G"] }
    have hscaledWf : scaled.Wf := ⟨rfl, rfl⟩
    have hinv : gsmul c.v P.g₁⁻¹ = (gsmul c.v P.g₁)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← gsmul_mul, inv_mul_cancel, gsmul_one_pt]
    have hrightEval : c.dual.right.eval =
        c.finalCom.eval * (gsmul b.x3 c.pi * gsmul c.v P.g₁⁻¹) := by
      rw [hright, Opening.eval_addMsm hwf hscaledWf, Opening.msm_eval_wf hscaledWf]
      simp [scaled, List.prod_cons, List.prod_nil, mul_assoc]
    rw [hleftEval, hrightEval, hinv]
    rw [hpairPi, mul_assoc]
  have hpairG : gsmul τ g.left.eval = g.right.eval := by
    rw [← hgDual]
    exact hpairC
  have hvm : verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () :=
    verifyMsgs_of_stages E H F params vk τ inst ms hS
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) t₁ qs g t₂
      hrunR hlinR hopen hempty hpairG
  exact verify_of_verifyMsgs E H F params vk inst ms hE hK.shape.pointSets hms hvm

end Midfall.Security.Assembly