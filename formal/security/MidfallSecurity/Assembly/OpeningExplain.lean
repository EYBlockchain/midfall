import MidfallSecurity.Assembly.OpeningDeg

/-!
# Assembly.OpeningExplain: polynomials explaining the opening data

This file supplies the three remaining opening-explanation facts consumed by
`Assembly.outcome_of_opening`:

* `explainedAbs_opening` proves `ExplainedAbs` for the opening claims using the
  message-indexed coefficient polynomials `ρ.poly`;
* `fCom_eq_commit_poly` explains `pr.fCom` by `ρ.poly (idxFCom vk F)`;
* `pi_eq_commit_pointPolyOf` explains `pr.pi` by `pointPolyOf ms ρ.poly pr.pi`.

No new axioms; no `sorry`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Abstract.Formulas
open Midfall.Security.Opening Midfall.Security.Permutation Midfall.Security.Logup
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

attribute [local instance] Classical.propDecidable

/-! ## Index bridges between the circuit-level definitions and the key schedule -/

private theorem adviceCommitPos_eq_advicePos {p : ℕ} [Fact (Nat.Prime p)]
    (cs : ConstraintSystem (Fr p)) (col : ℕ) :
    adviceCommitPos cs col = advicePos cs col := by
  unfold adviceCommitPos advicePos adviceReadOrder adviceCommitOrder
    Midfall.Reference.Schedule.phaseColumns
  rfl

private theorem adviceReadOrder_length_eq_advicePhaseCounts_sum {p : ℕ} [Fact (Nat.Prime p)]
    (cs : ConstraintSystem (Fr p)) :
    (adviceReadOrder cs).length = (advicePhaseCounts cs).sum := by
  unfold adviceReadOrder advicePhaseCounts
  induction cs.phases with
  | nil => rfl
  | cons ph rest ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.map_cons, List.sum_cons]
    rfl

private theorem circDeg_eq_csDegree {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    circDeg C = vk.csDegree := by
  unfold circDeg
  rw [← hK.cs, hK.degree]

private theorem nAdvC_eq_adviceReadOrder_length {C : Circuit (Fr p)} {F : Features}
    {τ : Fr p} {N : ℕ} {vk : VerifyingKey (Fr p) G₁}
    (hK : KeyOf (P := P) C F τ N vk) :
    nAdvC C = (adviceReadOrder vk.cs).length := by
  unfold nAdvC
  rw [hK.cs]
  rfl

private theorem permSetsC_eq_permSets {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    permSetsC C = permSets vk := by
  unfold permSetsC permSets
  rw [hK.cs, circDeg_eq_csDegree hK]

private theorem helperCountsC_eq_helperCounts {C : Circuit (Fr p)} {F : Features}
    {τ : Fr p} {N : ℕ} {vk : VerifyingKey (Fr p) G₁}
    (hK : KeyOf (P := P) C F τ N vk) :
    helperCountsC C = helperCounts vk := by
  unfold helperCountsC helperCounts
  rw [hK.cs, circDeg_eq_csDegree hK]

private theorem nCommitC_eq_commitReads_length {C : Circuit (Fr p)} {F : Features}
    {τ : Fr p} {N : ℕ} {vk : VerifyingKey (Fr p) G₁}
    (hK : KeyOf (P := P) C F τ N vk)
    (hqLimbs : quotientLimbsC C F = quotientLimbs vk F) :
    nCommitC C F = (commitReads vk F).length := by
  rw [commitReads_length_prefixCount]
  unfold nCommitC prefixCount
  rw [nAdvC_eq_adviceReadOrder_length hK,
    adviceReadOrder_length_eq_advicePhaseCounts_sum,
    hK.cs, permSetsC_eq_permSets hK, helperCountsC_eq_helperCounts hK, hqLimbs]

/-! ## Splitting the scheduled opening messages -/

private theorem split_schedule_ms (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (ms : List (Msg (Fr p) G₁))
    (hms : ms.map Msg.slot = schedule vk F) :
    ∃ mC mE mO : List (Msg (Fr p) G₁),
      ms = mC ++ (mE ++ mO) ∧
      mC.map Msg.slot = commitReads vk F ∧
      mE.map Msg.slot = evalReads vk F ∧
      mO.map Msg.slot = openReads (pointSetCount vk F) ∧
      mC.length = (commitReads vk F).length ∧
      mE.length = (evalReads vk F).length := by
  have h := hms
  rw [schedule, List.append_assoc] at h
  obtain ⟨mC, mRest, rfl, hmC, hRest⟩ := List.map_eq_append_iff.mp h
  obtain ⟨mE, mO, rfl, hmE, hmO⟩ := List.map_eq_append_iff.mp hRest
  refine ⟨mC, mE, mO, rfl, hmC, hmE, hmO, ?_, ?_⟩
  · have := congrArg List.length hmC
    simpa using this
  · have := congrArg List.length hmE
    simpa using this

private theorem parse_fCom_spec (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (ms : List (Msg (Fr p) G₁))
    (hms : ms.map Msg.slot = schedule vk F) :
    ∃ h : idxFCom vk F < ms.length,
      ms.get ⟨idxFCom vk F, h⟩ = Msg.g1 (Abs.parse vk F ms).fCom := by
  obtain ⟨mC, mE, mO, hmsEq, hmC, hmE, hmO, hmCLen, hmELen⟩ := split_schedule_ms vk F ms hms
  have hmsLen : ms.length = (schedule vk F).length := by
    simpa using congrArg List.length hms
  have hle : (commitReads vk F).length ≤ ms.length := by
    rw [hmsLen, schedule]
    simp only [List.length_append]
    omega
  -- split the opening block
  obtain ⟨fCom, qEvals, pi, hmOEq, hqLen⟩ :=
    split_openMsgs (p := p) (G := G₁) (pointSetCount vk F) mO hmO
  have hrest : ms.drop ((commitReads vk F).length + (evalReads vk F).length) = mO := by
    rw [hmsEq, ← hmCLen, ← hmELen]
    calc (mC ++ (mE ++ mO)).drop (mC.length + mE.length)
        = ((mC ++ mE) ++ mO).drop (mC ++ mE).length := by
          rw [List.append_assoc, List.length_append]
      _ = mO := List.drop_left
  have hfCom : (Abs.parse vk F ms).fCom = fCom := by
    unfold Abs.parse
    dsimp only
    rw [hrest, hmOEq]
    rfl
  -- the f_com message is at the start of the opening block
  have hrest' : List.drop (idxFCom vk F) ms = mO := hrest
  have hgetOpt : ms[idxFCom vk F]? = some (Msg.g1 fCom) := by
    have hdrop := List.getElem?_drop (xs := ms) (i := idxFCom vk F) (j := 0)
    simp only [Nat.add_zero] at hdrop
    rw [← hdrop, hrest', hmOEq]
    simp
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hgetOpt
  refine ⟨hlt, ?_⟩
  rw [hfCom]
  exact hget

private theorem parse_pi_spec (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (ms : List (Msg (Fr p) G₁))
    (hms : ms.map Msg.slot = schedule vk F) :
    ∃ j : Fin ms.length, ms.get j = Msg.g1 (Abs.parse vk F ms).pi := by
  obtain ⟨mC, mE, mO, hmsEq, hmC, hmE, hmO, hmCLen, hmELen⟩ := split_schedule_ms vk F ms hms
  obtain ⟨fCom, qEvals, pi, hmOEq, hqLen⟩ :=
    split_openMsgs (p := p) (G := G₁) (pointSetCount vk F) mO hmO
  have hrest : ms.drop ((commitReads vk F).length + (evalReads vk F).length) = mO := by
    rw [hmsEq, ← hmCLen, ← hmELen]
    calc (mC ++ (mE ++ mO)).drop (mC.length + mE.length)
        = ((mC ++ mE) ++ mO).drop (mC ++ mE).length := by
          rw [List.append_assoc, List.length_append]
      _ = mO := List.drop_left
  have hdropOpen : mO.drop (1 + pointSetCount vk F) = [Msg.g1 pi] := by
    rw [hmOEq, ← hqLen]
    have h1 : 1 + qEvals.length = qEvals.length + 1 := by omega
    rw [h1, List.drop_succ_cons]
    have hlenMap : (qEvals.map (fun s => (Msg.fr s : Msg (Fr p) G₁))).length =
        qEvals.length := by simp
    rw [← hlenMap]
    exact List.drop_left
  have hpi : (Abs.parse vk F ms).pi = pi := by
    unfold Abs.parse
    dsimp only
    -- `rest` is `mO`
    change (points ((ms.drop ((commitReads vk F).length + (evalReads vk F).length)).drop
      (1 + pointSetCount vk F))).headD 1 = pi
    rw [hrest, hdropOpen]
    rfl
  have hmemO : Msg.g1 pi ∈ mO := by
    rw [hmOEq]
    simp
  have hmem : Msg.g1 pi ∈ ms := by
    rw [hmsEq]
    exact List.mem_append_right _ (List.mem_append_right _ hmemO)
  obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
  refine ⟨⟨j, hj⟩, ?_⟩
  rw [hpi]
  exact hget

/-! ## The polynomial at a commitment slot -/

theorem polyAtSlot_spec
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁}
    (hK : KeyOf (P := P) C F τ N vk)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (hqLimbs : quotientLimbsC C F = quotientLimbs vk F)
    {ms : List (Msg (Fr p) G₁)} (ρ : Reps (P := P) τ N ms)
    (hms : ms.map Msg.slot = schedule vk F)
    {pr : Abs.Proof (Fr p) G₁} (hpr : pr = Abs.parse vk F ms)
    (Q : G₁) (slot : CommitSlot)
    (hslot : slotCommitment vk F pr slot = some Q) :
    (polyAtSlot C vk ρ.poly slot).natDegree < N ∧
      Q = commit (P := P) τ (polyAtSlot C vk ρ.poly slot) := by
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  cases slot with
  | advice proof col =>
      by_cases hp : proof ≠ 0
      · simp [slotCommitment, hp] at hslot
      · have hslot' : ((adviceCommitPos vk.cs col).bind fun i => pr.coms[i]?) = some Q := by
          rw [slotCommitment, if_neg hp] at hslot
          exact hslot
        cases hpos : adviceCommitPos vk.cs col with
        | none => simp [hpos] at hslot'
        | some i =>
            simp only [hpos, Option.bind_some] at hslot'
            obtain ⟨-, hiMs, hmsg⟩ := parse_coms_getElem hpr hms hslot'
            have hspec := Reps.poly_spec (P := P) ρ hiMs hmsg
            have hpos' : advicePos vk.cs col = some i := by
              rw [← adviceCommitPos_eq_advicePos, hpos]
            have hval : polyAtSlot C vk ρ.poly (.advice proof col) = ρ.poly i := by
              simp [polyAtSlot, hp, advicePolyOf, hpos']
            rw [hval]
            exact hspec
  | instance_ proof col =>
      by_cases hc : proof = 0 ∧ col < committedColumns F
      · have hslot' : some (One.one : G₁) = some Q := by
          simpa [slotCommitment, hc] using hslot
        cases hslot'
        simp only [polyAtSlot]
        refine ⟨by simpa using hN, ?_⟩
        simp [commit, gsmul_zero]
        rfl
      · simp [slotCommitment, hc] at hslot
  | fixed c =>
      simp only [slotCommitment] at hslot
      simp only [polyAtSlot]
      refine ⟨natDegree_fixedPoly_lt (P := P) hK c, ?_⟩
      have hc : c < vk.fixedCommitments.size := (Array.getElem?_eq_some_iff.mp hslot).1
      have hcC : c < C.cs.numFixedColumns := lt_of_lt_of_le hc hfixSize
      have hcf := hK.fixed c hcC
      rw [hcf] at hslot
      exact (Option.some.inj hslot).symm
  | sigma j =>
      simp only [slotCommitment] at hslot
      simp only [polyAtSlot]
      refine ⟨natDegree_sigmaPoly_lt (P := P) hK j, ?_⟩
      have hj : j < vk.permutation.commitments.size :=
        (Array.getElem?_eq_some_iff.mp hslot).1
      have hcols : vk.permutation.commitments.size = C.cs.permutation.columns.size := by
        have := hK.shape.trace.counts.2.1
        rw [hK.cs] at this
        exact this
      have hjc : j < C.cs.permutation.columns.size := hcols ▸ hj
      have hsig := hK.sigma j hjc
      rw [hsig] at hslot
      exact (Option.some.inj hslot).symm
  | permProduct proof i =>
      by_cases hp : proof ≠ 0
      · simp [slotCommitment, hp] at hslot
      · have hslot' : pr.coms[(adviceReadOrder vk.cs).length + vk.cs.lookups.size + i]? =
            some Q := by
          rw [slotCommitment, if_neg hp] at hslot
          exact hslot
        obtain ⟨-, hiMs, hmsg⟩ := parse_coms_getElem hpr hms hslot'
        have hidx : (adviceReadOrder vk.cs).length + vk.cs.lookups.size + i =
            idxPermProdC C i := by
          unfold idxPermProdC
          rw [← nAdvC_eq_adviceReadOrder_length hK, hK.cs]
        have hiMs' : idxPermProdC C i < ms.length := by simpa only [hidx] using hiMs
        have hmsg' : ms.get ⟨idxPermProdC C i, hiMs'⟩ = Msg.g1 Q := by
          simpa only [hidx] using hmsg
        have hspec := Reps.poly_spec (P := P) ρ hiMs' hmsg'
        have hval : polyAtSlot C vk ρ.poly (.permProduct proof i) =
            ρ.poly (idxPermProdC C i) := by
          simp [polyAtSlot, hp]
        rw [hval]
        exact hspec
  | lookupM proof l =>
      by_cases hp : proof ≠ 0
      · simp [slotCommitment, hp] at hslot
      · have hp0 : proof = 0 := not_ne_iff.mp hp
        have hslot' : pr.coms[(adviceReadOrder vk.cs).length + l]? = some Q := by
          rw [slotCommitment, if_neg hp] at hslot
          exact hslot
        obtain ⟨-, hiMs, hmsg⟩ := parse_coms_getElem hpr hms hslot'
        have hidx : (adviceReadOrder vk.cs).length + l = idxLookupMC C l := by
          unfold idxLookupMC
          rw [← nAdvC_eq_adviceReadOrder_length hK]
        have hiMs' : idxLookupMC C l < ms.length := by simpa only [hidx] using hiMs
        have hmsg' : ms.get ⟨idxLookupMC C l, hiMs'⟩ = Msg.g1 Q := by
          simpa only [hidx] using hmsg
        have hspec := Reps.poly_spec (P := P) ρ hiMs' hmsg'
        have hval : polyAtSlot C vk ρ.poly (.lookupM proof l) =
            ρ.poly (idxLookupMC C l) := by
          simp [polyAtSlot, hp]
        rw [hval]
        exact hspec
  | lookupHelper proof l j =>
      by_cases hp : proof ≠ 0
      · simp [slotCommitment, hp] at hslot
      · have hslot' : pr.coms[(adviceReadOrder vk.cs).length + vk.cs.lookups.size +
            permSets vk + ((helperCounts vk).take l |>.map (· + 1)).sum + j]? =
            some Q := by
          rw [slotCommitment, if_neg hp] at hslot
          exact hslot
        obtain ⟨-, hiMs, hmsg⟩ := parse_coms_getElem hpr hms hslot'
        have hidx : (adviceReadOrder vk.cs).length + vk.cs.lookups.size +
            permSets vk + ((helperCounts vk).take l |>.map (· + 1)).sum + j =
            idxLookupHelperC C l j := by
          unfold idxLookupHelperC idxLookupBaseC
          rw [← nAdvC_eq_adviceReadOrder_length hK, hK.cs,
            permSetsC_eq_permSets hK, helperCountsC_eq_helperCounts hK]
        have hiMs' : idxLookupHelperC C l j < ms.length := by simpa only [hidx] using hiMs
        have hmsg' : ms.get ⟨idxLookupHelperC C l j, hiMs'⟩ = Msg.g1 Q := by
          simpa only [hidx] using hmsg
        have hspec := Reps.poly_spec (P := P) ρ hiMs' hmsg'
        have hval : polyAtSlot C vk ρ.poly (.lookupHelper proof l j) =
            ρ.poly (idxLookupHelperC C l j) := by
          simp [polyAtSlot, hp]
        rw [hval]
        exact hspec
  | lookupAcc proof l =>
      by_cases hp : proof ≠ 0
      · simp [slotCommitment, hp] at hslot
      · have hslot' : pr.coms[(adviceReadOrder vk.cs).length + vk.cs.lookups.size +
            permSets vk + ((helperCounts vk).take l |>.map (· + 1)).sum +
            (helperCounts vk).getD l 0]? = some Q := by
          rw [slotCommitment, if_neg hp] at hslot
          exact hslot
        obtain ⟨-, hiMs, hmsg⟩ := parse_coms_getElem hpr hms hslot'
        have hidx : (adviceReadOrder vk.cs).length + vk.cs.lookups.size +
            permSets vk + ((helperCounts vk).take l |>.map (· + 1)).sum +
            (helperCounts vk).getD l 0 = idxLookupAccC C l := by
          unfold idxLookupAccC idxLookupBaseC
          rw [← nAdvC_eq_adviceReadOrder_length hK, hK.cs,
            permSetsC_eq_permSets hK, helperCountsC_eq_helperCounts hK]
        have hiMs' : idxLookupAccC C l < ms.length := by simpa only [hidx] using hiMs
        have hmsg' : ms.get ⟨idxLookupAccC C l, hiMs'⟩ = Msg.g1 Q := by
          simpa only [hidx] using hmsg
        have hspec := Reps.poly_spec (P := P) ρ hiMs' hmsg'
        have hval : polyAtSlot C vk ρ.poly (.lookupAcc proof l) =
            ρ.poly (idxLookupAccC C l) := by
          simp [polyAtSlot, hp]
        rw [hval]
        exact hspec
  | trash proof i =>
      by_cases hp : proof ≠ 0
      · simp [slotCommitment, hp] at hslot
      · have hslot' : pr.coms[(adviceReadOrder vk.cs).length + vk.cs.lookups.size +
            permSets vk + ((helperCounts vk).map (· + 1)).sum + i]? =
            some Q := by
          rw [slotCommitment, if_neg hp] at hslot
          exact hslot
        obtain ⟨-, hiMs, hmsg⟩ := parse_coms_getElem hpr hms hslot'
        have hidx : (adviceReadOrder vk.cs).length + vk.cs.lookups.size +
            permSets vk + ((helperCounts vk).map (· + 1)).sum + i =
            idxTrashC C i := by
          unfold idxTrashC
          rw [← nAdvC_eq_adviceReadOrder_length hK, hK.cs,
            permSetsC_eq_permSets hK, helperCountsC_eq_helperCounts hK]
        have hiMs' : idxTrashC C i < ms.length := by simpa only [hidx] using hiMs
        have hmsg' : ms.get ⟨idxTrashC C i, hiMs'⟩ = Msg.g1 Q := by
          simpa only [hidx] using hmsg
        have hspec := Reps.poly_spec (P := P) ρ hiMs' hmsg'
        have hval : polyAtSlot C vk ρ.poly (.trash proof i) = ρ.poly (idxTrashC C i) := by
          simp [polyAtSlot, hp]
        rw [hval]
        exact hspec
  | anon a =>
      simp only [slotCommitment] at hslot
      cases hslot

/-! ## The linearisation polynomial commits to the linearisation claim -/

private theorem parse_limbs_message_spec
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁}
    (hK : KeyOf (P := P) C F τ N vk)
    (hqLimbs : quotientLimbsC C F = quotientLimbs vk F)
    {ms : List (Msg (Fr p) G₁)} (hms : ms.map Msg.slot = schedule vk F)
    {pr : Abs.Proof (Fr p) G₁} (hpr : pr = Abs.parse vk F ms)
    (i : ℕ) (hi : i < quotientLimbsC C F) :
    ∃ hiMs : idxLimbC C F i < ms.length,
      ms.get ⟨idxLimbC C F i, hiMs⟩ = Msg.g1 (pr.limbs.getD i 1) := by
  subst hpr
  let nC := (commitReads vk F).length
  have hmsLen : ms.length = (schedule vk F).length := by
    simpa using congrArg List.length hms
  have hle : nC ≤ ms.length := by
    rw [hmsLen, schedule]
    simp only [List.length_append]
    omega
  have hslots : (ms.take nC).map Msg.slot = commitReads vk F :=
    map_take_commitReads hms
  have hall_g1 : ∀ m ∈ ms.take nC, ∃ Q, m = Msg.g1 Q := by
    intro m hm
    have hmem : Msg.slot m ∈ commitReads vk F := by
      have hmapmem : Msg.slot m ∈ (ms.take nC).map Msg.slot :=
        List.mem_map.mpr ⟨m, hm, rfl⟩
      rwa [hslots] at hmapmem
    exact exists_of_slot_g1 (commitReads_all_g1 vk F _ hmem)
  have hpoints : (Abs.parse vk F ms).coms = (ms.take nC).map msgPoint := by
    show Abstract.points (ms.take nC) = _
    exact points_eq_map_msgPoint hall_g1
  have hcomsLen : (Abs.parse vk F ms).coms.length = nC := by
    rw [hpoints, List.length_map, List.length_take, Nat.min_eq_left hle]
  have hqLeComs : quotientLimbsC C F ≤ (Abs.parse vk F ms).coms.length := by
    rw [hcomsLen]
    have hqLe : quotientLimbsC C F ≤ nCommitC C F := by
      unfold nCommitC
      omega
    rwa [nCommitC_eq_commitReads_length hK hqLimbs] at hqLe
  have hlimbsLen : (Abs.parse vk F ms).limbs.length = quotientLimbsC C F := by
    show (List.drop ((Abs.parse vk F ms).coms.length - quotientLimbs vk F)
      (Abs.parse vk F ms).coms).length = _
    rw [List.length_drop, ← hqLimbs, hcomsLen]
    omega
  have hidx : idxLimbC C F i = nC - quotientLimbsC C F + i := by
    unfold idxLimbC
    rw [nCommitC_eq_commitReads_length hK hqLimbs]
  set j := nC - quotientLimbsC C F + i
  have hj : j < nC := by
    dsimp only [j]
    omega
  have hjMs : j < ms.length := lt_of_lt_of_le hj hle
  have hjTake : j < (ms.take nC).length := by
    rw [List.length_take, Nat.min_eq_left hle]
    exact hj
  have hiLimb : i < (Abs.parse vk F ms).limbs.length := by
    rw [hlimbsLen]
    exact hi
  -- `limbs.getD i 1` is `coms[j]`
  have hcomsLen' : (Abs.parse vk F ms).coms.length = nC := hcomsLen
  have hlimbs_i_opt : (Abs.parse vk F ms).limbs[i]? =
      some ((Abs.parse vk F ms).limbs.getD i 1) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLimb]
    simp
  have hlimbs_opt : (Abs.parse vk F ms).limbs[i]? =
      (Abs.parse vk F ms).coms[j]? := by
    show (List.drop ((Abs.parse vk F ms).coms.length - quotientLimbs vk F)
      (Abs.parse vk F ms).coms)[i]? = _
    rw [List.getElem?_drop]
    have hd : (Abs.parse vk F ms).coms.length - quotientLimbs vk F + i = j := by
      rw [hcomsLen, ← hqLimbs]
    rw [hd]
  have hmsTake? : (ms.take nC)[j]? = some (ms[j]'hjMs) := by
    rw [List.getElem?_take, if_pos hj, List.getElem?_eq_getElem hjMs]
  have hcoms_j_opt : (Abs.parse vk F ms).coms[j]? =
      some (msgPoint (ms[j]'hjMs)) := by
    rw [hpoints]
    rw [List.getElem?_map, hmsTake?]
    rfl
  have hgetD_eq_msgPoint : (Abs.parse vk F ms).limbs.getD i 1 =
      msgPoint (ms[j]'hjMs) := by
    have h1 : some ((Abs.parse vk F ms).limbs.getD i 1) =
        some (msgPoint (ms[j]'hjMs)) := by
      rw [← hlimbs_i_opt, hlimbs_opt, hcoms_j_opt]
    exact Option.some.inj h1
  have hg1 : ∃ Q, ms[j]'hjMs = Msg.g1 Q := by
    have htakeEq : (ms.take nC)[j]'hjTake = ms[j]'hjMs := by
      simp [List.getElem_take]
    have hm : (ms.take nC)[j]'hjTake ∈ ms.take nC := List.getElem_mem _
    obtain ⟨Q, hQ⟩ := hall_g1 _ hm
    exact ⟨Q, htakeEq ▸ hQ⟩
  obtain ⟨Q, hQ⟩ := hg1
  have hmsgPointQ : msgPoint (ms[j]'hjMs) = Q := by
    rw [hQ]
    rfl
  have hlimb_val : (Abs.parse vk F ms).limbs.getD i 1 = Q :=
    hgetD_eq_msgPoint.trans hmsgPointQ
  have hms_g1_limb : ms[j]'hjMs =
      Msg.g1 ((Abs.parse vk F ms).limbs.getD i 1) := by
    rw [hlimb_val]
    exact hQ
  have hopt : ms[idxLimbC C F i]? =
      some (Msg.g1 ((Abs.parse vk F ms).limbs.getD i 1)) := by
    have hidxj : idxLimbC C F i = j := hidx
    rw [hidxj, List.getElem?_eq_getElem hjMs, hms_g1_limb]
  obtain ⟨hiMs, hget⟩ := List.getElem?_eq_some_iff.mp hopt
  exact ⟨hiMs, hget⟩

private theorem abs_linComOf_eq_linWeightFixed (vk : VerifyingKey (Fr p) G₁)
    (x y : Fr p) (limbs : List G₁) (ids : Array (Option ℕ × Fr p)) :
    Abs.linComOf vk x y limbs ids =
      msm ((List.range limbs.length).map fun i => (1 - x ^ vk.n) * (x ^ (vk.n - 1)) ^ i) limbs *
      msm ((List.range vk.fixedCommitments.size).map fun c =>
        linWeightFixed y ids c) vk.fixedCommitments.toList := rfl

private theorem linPolyOf_fixed_weight_eq (ids : Array (Option ℕ × Fr p)) (y : Fr p) (c : ℕ) :
    (((List.range ids.toList.length).map fun j =>
      match ids.toList[j]? with
      | some (some c', e) => if c' = c then y ^ (ids.toList.length - 1 - j) * e else 0
      | _ => 0).sum) = linWeightFixed y ids c := by
  unfold linWeightFixed
  simp only [Array.length_toList, Array.getElem?_toList]
  rfl

private theorem linWeightFixed_abs_eq (ids : Array (Option ℕ × Fr p)) (y : Fr p) (c : ℕ) :
    (((List.range ids.size).map fun j =>
      match ids[j]? with
      | some (some c', e) => if c' = c then y ^ (ids.size - 1 - j) * e else 0
      | _ => 0).sum) = linWeightFixed y ids c := rfl

theorem linPolyOf_commit
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁}
    (hK : KeyOf (P := P) C F τ N vk)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (hqLimbs : quotientLimbsC C F = quotientLimbs vk F)
    {ms : List (Msg (Fr p) G₁)} (ρ : Reps (P := P) τ N ms)
    (hms : ms.map Msg.slot = schedule vk F)
    {pr : Abs.Proof (Fr p) G₁} (hpr : pr = Abs.parse vk F ms)
    (ch : Challenges (Fr p)) (ids : Array (Option ℕ × Fr p)) :
    commit (P := P) τ (linPolyOf C F vk ch ρ.poly ids.toList) =
      Abs.linComOf vk ch.x ch.y pr.limbs ids := by
  have hxn : vk.n = C.n := by
    rw [VerifyingKey.n, hK.domain.rows]
    rfl
  have hlimbsLen : pr.limbs.length = quotientLimbsC C F := by
    have := parse_limbs_message_spec (P := P) hK hqLimbs hms hpr
    -- length from limbs is the same as in `Abs.parse`; derive via hqLimbs and parse
    subst hpr
    let nC := (commitReads vk F).length
    have hmsLen : ms.length = (schedule vk F).length := by
      simpa using congrArg List.length hms
    have hle : nC ≤ ms.length := by
      rw [hmsLen, schedule]
      simp only [List.length_append]
      omega
    have hpoints : (Abs.parse vk F ms).coms.length = nC := by
      have hall_g1 : ∀ m ∈ ms.take nC, ∃ Q, m = Msg.g1 Q := by
        intro m hm
        have hmem : Msg.slot m ∈ commitReads vk F := by
          have hmapmem : Msg.slot m ∈ (ms.take nC).map Msg.slot :=
            List.mem_map.mpr ⟨m, hm, rfl⟩
          rw [map_take_commitReads hms] at hmapmem
          exact hmapmem
        exact exists_of_slot_g1 (commitReads_all_g1 vk F _ hmem)
      have hp : (Abs.parse vk F ms).coms = (ms.take nC).map msgPoint := by
        show Abstract.points (ms.take nC) = _
        exact points_eq_map_msgPoint hall_g1
      rw [hp, List.length_map, List.length_take, Nat.min_eq_left hle]
    show (List.drop ((Abs.parse vk F ms).coms.length - quotientLimbs vk F)
      (Abs.parse vk F ms).coms).length = _
    rw [List.length_drop, ← hqLimbs, hpoints]
    have hqLe : quotientLimbsC C F ≤ nCommitC C F := by
      unfold nCommitC; omega
    have hqLeN : quotientLimbsC C F ≤ nC := by
      rwa [nCommitC_eq_commitReads_length hK hqLimbs] at hqLe
    omega
  -- limb terms
  have hlimbSpec : ∀ i < quotientLimbsC C F,
      (pr.limbs.getD i 1) = commit (P := P) τ (ρ.poly (idxLimbC C F i)) := by
    intro i hi
    obtain ⟨hiMs, hmsg⟩ := parse_limbs_message_spec (P := P) hK hqLimbs hms hpr i hi
    exact (Reps.poly_spec (P := P) ρ hiMs hmsg).2
  have hsumL : commit (P := P) τ
      (((List.range (quotientLimbsC C F)).map fun i =>
        Polynomial.C ((1 - ch.x ^ C.n) * (ch.x ^ (C.n - 1)) ^ i) *
          ρ.poly (idxLimbC C F i)).sum) =
      ((List.range (quotientLimbsC C F)).map fun i =>
        gsmul ((1 - ch.x ^ vk.n) * (ch.x ^ (vk.n - 1)) ^ i)
          (pr.limbs.getD i 1)).prod := by
    rw [commit_list_sum, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i hi => ?_)
    rw [Function.comp_apply]
    have hi' : i < quotientLimbsC C F := List.mem_range.mp hi
    have hw : (1 - ch.x ^ C.n) * (ch.x ^ (C.n - 1)) ^ i =
        (1 - ch.x ^ vk.n) * (ch.x ^ (vk.n - 1)) ^ i := by rw [hxn]
    rw [hw, commit_C_mul, hlimbSpec i hi']
  -- fixed terms
  have hsumF : commit (P := P) τ
      (((List.range vk.fixedCommitments.size).map fun c =>
        Polynomial.C (linWeightFixed ch.y ids c) * C.fixedPoly c).sum) =
      ((List.range vk.fixedCommitments.size).map fun c =>
        gsmul (linWeightFixed ch.y ids c) (vk.fixedCommitments.getD c 1)).prod := by
    rw [commit_list_sum, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun c hc => ?_)
    rw [Function.comp_apply]
    have hc' : c < vk.fixedCommitments.size := List.mem_range.mp hc
    have hcC : c < C.cs.numFixedColumns := lt_of_lt_of_le hc' hfixSize
    have hget : vk.fixedCommitments.getD c 1 = commit (P := P) τ (C.fixedPoly c) := by
      rw [Array.getD_eq_getD_getElem?, hK.fixed c hcC]
      rfl
    rw [commit_C_mul, hget]
  -- assemble
  dsimp only [linPolyOf]
  simp only [Array.length_toList, Array.getElem?_toList]
  change commit (P := P) τ
    (((List.range (quotientLimbsC C F)).map fun i =>
        Polynomial.C ((1 - ch.x ^ C.n) * (ch.x ^ (C.n - 1)) ^ i) *
          ρ.poly (idxLimbC C F i)).sum +
      ((List.range vk.fixedCommitments.size).map fun c =>
        Polynomial.C (linWeightFixed ch.y ids c) * C.fixedPoly c).sum) =
    Abs.linComOf vk ch.x ch.y pr.limbs ids
  rw [commit_add]
  rw [hsumL]
  rw [hsumF]
  rw [abs_linComOf_eq_linWeightFixed]
  -- align the first range with `pr.limbs.length`
  have hrang : (List.range (quotientLimbsC C F)) =
      List.range pr.limbs.length := by rw [hlimbsLen]
  rw [hrang]
  rw [← msm_range_list (fun i => (1 - ch.x ^ vk.n) * (ch.x ^ (vk.n - 1)) ^ i) pr.limbs,
    ← msm_range_array (fun c => linWeightFixed ch.y ids c) vk.fixedCommitments]

/-! ## `ExplainedAbs` for the opening claims -/

private theorem findIdx_commit_spec {claims : List (Fr p × G₁ × Fr p)} {Q : G₁}
    (h : ∃ (k : ℕ) (hk : k < claims.length), claims[k].2.1 = Q) :
    ∃ (k : ℕ) (hk : k < claims.length),
      claims.findIdx? (fun c => decide (c.2.1 = Q)) = some k ∧
      claims[k].2.1 = Q := by
  classical
  cases hfind : claims.findIdx? (fun c => decide (c.2.1 = Q)) with
  | none =>
      exfalso
      rw [List.findIdx?_eq_none_iff] at hfind
      obtain ⟨k, hk, hQ⟩ := h
      have := hfind claims[k] (List.getElem_mem hk)
      simp [hQ] at this
  | some k =>
      have hspec := List.findIdx?_eq_some_iff_getElem.mp hfind
      obtain ⟨hk, hpred, -⟩ := hspec
      have hQ : claims[k].2.1 = Q := by simpa using hpred
      exact ⟨k, hk, rfl, hQ⟩

private theorem claimPoly_eq_qpoly {claims : List (Fr p × G₁ × Fr p)}
    {qpoly : ℕ → (Fr p)[X]} {Q : G₁} {k : ℕ}
    (hfind : claims.findIdx? (fun c => decide (c.2.1 = Q)) = some k) :
    claimPoly claims qpoly Q = qpoly k := by
  unfold claimPoly
  rw [hfind]

/-- Every indexed opening query is explained by its own assigned polynomial, not merely by the
    polynomial selected for its commitment value.  This indexed form is what turns an unequal
    polynomial pair with equal commitments into a root at `τ`. -/
theorem queryPoly_spec
    {E : VerifierEnv p G₁ G₂ Gₜ} {C : Circuit (Fr p)} {F : Features}
    {τ : Fr p} {N : ℕ} {vk : VerifyingKey (Fr p) G₁}
    {ch : Challenges (Fr p)} {inst : Array (Fr p)}
    {pr : Abs.Proof (Fr p) G₁} {V : Abs.Values (Fr p) G₁}
    (hK : KeyOf (P := P) C F τ N vk)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (hqLimbs : quotientLimbsC C F = quotientLimbs vk F)
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    {ms : List (Msg (Fr p) G₁)} (ρ : Reps (P := P) τ N ms)
    (hms : ms.map Msg.slot = schedule vk F)
    (hpr : pr = Abs.parse vk F ms)
    (k : ℕ) (hk : k < V.queries.length) :
    (queryPoly C F vk ch ρ.poly V.ids.toList k).natDegree < N ∧
      V.queries[k].2.1 = commit (P := P) τ
        (queryPoly C F vk ch ρ.poly V.ids.toList k) := by
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  have hdegReps : ∀ i, (ρ.poly i).natDegree < N := fun i =>
    repsPoly_natDegree_lt (P := P) hK ρ i
  obtain ⟨hlen, hfacts⟩ := claimsOf_facts hA.queries
  have hkQ : k < (queryShape vk F).length := by omega
  let s : QueryShape := (queryShape vk F)[k]'hkQ
  let c : Fr p × G₁ × Fr p := V.queries[k]'hk
  have hs : (queryShape vk F)[k]? = some s := by
    rw [List.getElem?_eq_getElem hkQ]
  have hc : V.queries[k]? = some c := by
    rw [List.getElem?_eq_getElem hk]
  have hfact := hfacts k s c hs hc
  have hgetD : (queryShape vk F).getD k (none, Rotation.cur) = s := by
    rw [List.getD_eq_getElem?_getD, hs]
    rfl
  have hQ : queryPoly C F vk ch ρ.poly V.ids.toList k =
      match s.1 with
      | some slot => polyAtSlot C vk ρ.poly slot
      | none => linPolyOf C F vk ch ρ.poly V.ids.toList := by
    unfold queryPoly
    rw [hgetD]
    rcases s with ⟨opt, rot⟩
    cases opt <;> rfl
  constructor
  · rw [hQ]
    cases hss : s.1 with
    | some slot =>
        exact (polyAtSlot_spec (P := P) hK hfixSize hqLimbs ρ hms hpr c.2.1 slot
          (by simpa [hss] using hfact)).1
    | none =>
        exact linPolyOf_natDegree_lt C F vk hK ch ρ.poly V.ids.toList hN hdegReps
  · rw [hQ]
    cases hss : s.1 with
    | some slot =>
        have hcom := (polyAtSlot_spec (P := P) hK hfixSize hqLimbs ρ hms hpr c.2.1 slot
          (by simpa [hss] using hfact)).2
        simpa [c] using hcom
    | none =>
        have hcEq : c = (vk.domain.rotateOmega ch.x s.2, V.linCom, V.linEval) := by
          simpa [hss] using hfact
        have hqLin : V.queries[k].2.1 = V.linCom := by
          have := congrArg (fun t : Fr p × G₁ × Fr p => t.2.1) hcEq
          simpa [c] using this
        rw [hqLin]
        rw [show V.linCom = Abs.linComOf vk ch.x ch.y pr.limbs V.ids from hA.linCom]
        exact (linPolyOf_commit (P := P) hK hfixSize hqLimbs ρ hms hpr ch V.ids).symm

theorem explainedAbs_opening
    {E : VerifierEnv p G₁ G₂ Gₜ} {C : Circuit (Fr p)} {F : Features}
    {τ : Fr p} {N : ℕ} {vk : VerifyingKey (Fr p) G₁}
    {ch : Challenges (Fr p)} {inst : Array (Fr p)}
    {pr : Abs.Proof (Fr p) G₁} {V : Abs.Values (Fr p) G₁}
    (hK : KeyOf (P := P) C F τ N vk)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (hqLimbs : quotientLimbsC C F = quotientLimbs vk F)
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    {ms : List (Msg (Fr p) G₁)} (ρ : Reps (P := P) τ N ms)
    (hms : ms.map Msg.slot = schedule vk F)
    (hpr : pr = Abs.parse vk F ms) :
    ExplainedAbs (P := P) τ N V.queries
      (claimPoly V.queries (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k)) := by
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  have hdegReps : ∀ i, (ρ.poly i).natDegree < N := fun i =>
    repsPoly_natDegree_lt (P := P) hK ρ i
  obtain ⟨hlen, hfacts⟩ := claimsOf_facts hA.queries
  -- per-claim data at an index of `V.queries`
  have hAt : ∀ (k : ℕ) (hk : k < V.queries.length),
      (queryPoly C F vk ch ρ.poly V.ids.toList k).natDegree < N ∧
        V.queries[k].2.1 = commit (P := P) τ
          (queryPoly C F vk ch ρ.poly V.ids.toList k) := by
    intro k hk
    have hkQ : k < (queryShape vk F).length := by omega
    let s : QueryShape := (queryShape vk F)[k]'hkQ
    let c : Fr p × G₁ × Fr p := V.queries[k]'hk
    have hs : (queryShape vk F)[k]? = some s := by
      rw [List.getElem?_eq_getElem hkQ]
    have hc : V.queries[k]? = some c := by
      rw [List.getElem?_eq_getElem hk]
    have hfact := hfacts k s c hs hc
    have hgetD : (queryShape vk F).getD k (none, Rotation.cur) = s := by
      rw [List.getD_eq_getElem?_getD, hs]
      rfl
    have hQ : queryPoly C F vk ch ρ.poly V.ids.toList k =
        match s.1 with
        | some slot => polyAtSlot C vk ρ.poly slot
        | none => linPolyOf C F vk ch ρ.poly V.ids.toList := by
      unfold queryPoly
      rw [hgetD]
      rcases s with ⟨opt, rot⟩
      cases opt <;> rfl
    constructor
    · rw [hQ]
      cases hss : s.1 with
      | some slot =>
          exact (polyAtSlot_spec (P := P) hK hfixSize hqLimbs ρ hms hpr c.2.1 slot
            (by simpa [hss] using hfact)).1
      | none =>
          exact linPolyOf_natDegree_lt C F vk hK ch ρ.poly V.ids.toList hN hdegReps
    · rw [hQ]
      cases hss : s.1 with
      | some slot =>
          have hcom := (polyAtSlot_spec (P := P) hK hfixSize hqLimbs ρ hms hpr c.2.1 slot
            (by simpa [hss] using hfact)).2
          simpa [c] using hcom
      | none =>
          have hcEq : c = (vk.domain.rotateOmega ch.x s.2, V.linCom, V.linEval) := by
            simpa [hss] using hfact
          have hqLin : V.queries[k].2.1 = V.linCom := by
            have := congrArg (fun t => t.2.1) hcEq
            simpa [c] using this
          rw [hqLin]
          rw [show V.linCom = Abs.linComOf vk ch.x ch.y pr.limbs V.ids from hA.linCom]
          exact (linPolyOf_commit (P := P) hK hfixSize hqLimbs ρ hms hpr ch V.ids).symm
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨k, hk, hqk⟩ := List.getElem_of_mem hq
    have hex : ∃ (k : ℕ) (hk : k < V.queries.length), V.queries[k].2.1 = q.2.1 := by
      refine ⟨k, hk, ?_⟩
      exact congrArg (fun t => t.2.1) hqk
    obtain ⟨k0, hk0, hfind, hcommit⟩ := findIdx_commit_spec (Q := q.2.1) hex
    have hclaim : claimPoly V.queries
        (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k) q.2.1 =
        queryPoly C F vk ch ρ.poly V.ids.toList k0 :=
      claimPoly_eq_qpoly hfind
    rw [hclaim]
    exact (hAt k0 hk0).1
  · intro q hq
    obtain ⟨k, hk, hqk⟩ := List.getElem_of_mem hq
    have hex : ∃ (k : ℕ) (hk : k < V.queries.length), V.queries[k].2.1 = q.2.1 := by
      refine ⟨k, hk, ?_⟩
      exact congrArg (fun t => t.2.1) hqk
    obtain ⟨k0, hk0, hfind, hcommit⟩ := findIdx_commit_spec (Q := q.2.1) hex
    have hclaim : claimPoly V.queries
        (fun k => queryPoly C F vk ch ρ.poly V.ids.toList k) q.2.1 =
        queryPoly C F vk ch ρ.poly V.ids.toList k0 :=
      claimPoly_eq_qpoly hfind
    rw [hclaim, ← hcommit]
    exact (hAt k0 hk0).2

/-! ## `f_com` and `pi` -/

theorem fCom_eq_commit_poly
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁}
    (hK : KeyOf (P := P) C F τ N vk)
    {ms : List (Msg (Fr p) G₁)} (ρ : Reps (P := P) τ N ms)
    (hms : ms.map Msg.slot = schedule vk F)
    {pr : Abs.Proof (Fr p) G₁} (hpr : pr = Abs.parse vk F ms) :
    pr.fCom = commit (P := P) τ (ρ.poly (idxFCom vk F)) := by
  subst hpr
  obtain ⟨hi, hget⟩ := parse_fCom_spec vk F ms hms
  exact (Reps.poly_spec (P := P) ρ hi hget).2

theorem pi_eq_commit_pointPolyOf
    {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁}
    (hK : KeyOf (P := P) C F τ N vk)
    {ms : List (Msg (Fr p) G₁)} (ρ : Reps (P := P) τ N ms)
    (hms : ms.map Msg.slot = schedule vk F)
    {pr : Abs.Proof (Fr p) G₁} (hpr : pr = Abs.parse vk F ms) :
    pr.pi = commit (P := P) τ (pointPolyOf ms ρ.poly pr.pi) := by
  subst hpr
  obtain ⟨j, hget⟩ := parse_pi_spec vk F ms hms
  have hpoly : pointPolyOf ms ρ.poly (Abs.parse vk F ms).pi =
      msgPoly (P := P) ms ρ (Abs.parse vk F ms).pi := rfl
  rw [hpoly]
  exact (msgPoly_spec (P := P) ρ ⟨j, hget⟩).2

end Midfall.Security.Assembly
