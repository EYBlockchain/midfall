import Midfall.Gen.Plan.Blocks
import Midfall.Proofs.Coverage.Sections.PairingParts
import Midfall.Proofs.Lowering.Assemble

/-!
# Midfall.Proofs.Coverage.Sections.Pairing: the final pairing is accepted

## Purpose
The last computation of the verifier (`finalPairingPC`): if the key has a public accumulator, its
two points are added to the opening's, with a multiplier that is a hash of the four; then `success`
is tested and `ec_pairing` called. The check accepts it from the cut after the opening, where the
opening's calls are not tested yet, and it ends at a clean cut. The planner's numbers satisfy what
the proof needs. Layer: coverage (SPEC §3, §11).

## Main definitions
* `PairFacts`: what the section needs of its record and of the memory map.
* `batN`, `batS`: scope and bound inside the batching block, after the hash.
* Tactic `sflag`: one guarded flag call.

## Main statements
* `pair_ok`: **the section ends clean**, with and without the batching.
* `PairFacts.of_plan`: the facts hold for the record of every plan.
* `Acc1.flagIfS`: a flag call under its own flag, from a bound that is not clean.
* `ok_keccak`: the check of a hash over meaningful words.
* `foldAcc_ok`, `batch_block_ok`: one side of the batching, and the whole block.

## Proof strategy
Inside the block the bound is not clean, but `success` is a flag: it is 0 if a call has failed. So
in the body of `if success { … }` no call has failed, and the next call is allowed (`flagIfS`). The
frame's 17 words are written before the hash reads them and stay meaningful afterwards, so all
statements after the hash keep one bound (`batS`), and the two sides of the batching are one lemma.

## Assumptions
The names `r` and `success` are in scope (`hr`, `hs`); they are at every cut (`baseNames`).

## Not covered
What is computed, and that the two equations are batched soundly.

## References
`Midfall/Ir/Blocks/Pairing.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

/-- **What the final pairing needs** of its record `P` and the memory map `m`. -/
structure PairFacts (m : MainMap) (P : PairingPlan) : Prop where
  /-- The addresses are the map's (`Plan.pairing`, `rfl`). -/
  adr : P.lowMptr = m.low ∧ P.vkMptr = m.vk ∧ P.challengeMptr = m.dataBase
  /-- The two frames are below the payload (`finalPairingEnd ≤ vkMptr`). -/
  frame : P.batchPtr = m.low + 0x80 ∧ P.framePtr = m.low + 0x280 ∧ m.low + 0x5a0 ≤ m.vk
  /-- The slots up to `PAIRING_RHS_MPTR`, the last one, are words of `data`. -/
  theta : m.dataBase ≤ P.thetaMptr ∧ (P.thetaMptr - m.dataBase) % 32 = 0 ∧
    P.thetaMptr + 32 * 52 ≤ m.sel
  /-- The payload has the header, whose last 16 words are the two G2 points. -/
  pay : m.vk + 32 * 32 ≤ m.dataBase

/-- **The facts hold for the record of every plan**, with no size condition: the payload starts
    after the final pairing's frame, has at least the header's 32 words, and the slots are followed
    by the windows and the evaluations. -/
theorem PairFacts.of_plan (p : Plan) (codehash certHash : Nat) (b : QuotientSection) :
    PairFacts p.layout.mainMap (p.main codehash certHash b).pairing := by
  have e : (p.main codehash certHash b).pairing = p.pairing := rfl
  have hpw : 32 ≤ p.layout.payloadWords := by
    have : p.layout.payloadWords = vkHeaderWords + p.quotient.consts + p.quotient.programWords +
      4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns := rfl
    rw [this, vkHeaderWords]; omega
  have hsel : p.layout.selectorAccMptr = p.layout.thetaMptr + 32 * 220 +
      32 * p.layout.numEvals + 128 * p.layout.commitmentG1s := rfl
  have hth : p.layout.thetaMptr = p.layout.challengeMptr + 32 * p.layout.userChallenges := rfl
  have hch : p.layout.challengeMptr = p.layout.vkMptr + 32 * p.layout.payloadWords := rfl
  have hvk : p.layout.finalPairingEnd ≤ p.layout.vkMptr :=
    (le_foldl_max [p.layout.transcriptEnd, p.layout.pcsLowEnd,
      p.layout.finalPairingEnd, p.layout.low + 32, p.layout.low + p.layout.quotientReturnBytes]
      0).2 _ (by simp)
  have hfe : p.layout.finalPairingEnd = p.layout.low + 0x5a0 := rfl
  rw [e]
  refine ⟨⟨rfl, rfl, rfl⟩, ⟨rfl, rfl, ?_⟩, ?_, ?_⟩
  · show p.layout.low + 0x5a0 ≤ p.layout.vkMptr
    omega
  · show p.layout.challengeMptr ≤ p.layout.thetaMptr ∧
      (p.layout.thetaMptr - p.layout.challengeMptr) % 32 = 0 ∧
      p.layout.thetaMptr + 32 * 52 ≤ p.layout.selectorAccMptr
    omega
  · show p.layout.vkMptr + 32 * 32 ≤ p.layout.challengeMptr
    omega

variable {C : Ctx} {m : MainMap}

/-- **`keccak256` over `w` words** is accepted if the pointer and the length are known and the words
    are meaningful. -/
theorem ok_keccak {L : Layout} {S : SState} {a n : AExpr} {r : RegionName} {i w : Nat}
    (h1 : a.ok L S = true) (h2 : n.ok L S = true)
    (h3 : a.stat S.K = some (BitVec.ofNat 256 (L.addr r i)))
    (h4 : n.stat S.K = some (BitVec.ofNat 256 (32 * w))) (h5 : i + w ≤ (L.region r).words)
    (h6 : ∀ j < w, S.D.has L r (i + j) = true) : (AExpr.keccak a n r i w).ok L S = true := by
  simp [AExpr.ok, h1, h2, h3, h4, h5]
  exact h6

/-- **A flag call under the flag**, `if x { x := staticcall(…) }`: from a bound that is not clean
    but has the flag `x`. The body runs only if `x` is not 0, so there no call has failed. The slots
    `D'` are kept whether the call is made or not (`hD`, `hD'`). -/
theorem Acc1.flagIfS {C : Ctx} {fs : Option (List String)} {ns : List String}
    {K : List (String × U256)} {D : DSet} {n a : Nat} {x : String} {ei eo : AExpr}
    {ri ro : RegionName} {ii wi io wo : Nat} {D' : DSet} (hx : x ∈ ns)
    (hf : C.L.varFree x = true) (hK : look K x = none) (hKn : ∀ p ∈ K, p.1 ∈ ns)
    (h1 : ei.ok C.L { ns := ns, K := K, D := D, clean := true, flags := [x] } = true)
    (h2 : eo.ok C.L { ns := ns, K := K, D := D, clean := true, flags := [x] } = true)
    (h3 : ei.stat K = some (BitVec.ofNat 256 (C.L.addr ri ii)))
    (h4 : eo.stat K = some (BitVec.ofNat 256 (C.L.addr ro io)))
    (h5 : ii + wi ≤ (C.L.region ri).words) (h6 : io + wo ≤ (C.L.region ro).words)
    (h7 : ∀ j < wi, D.has C.L ri (ii + j) = true) (h8 : ∀ j < wo, D.has C.L ro (io + j) = true)
    (h9 : C.L.isRom ro = false) (hD : DLe C.L D' (D.write C.L ro io wo)) (hD' : DLe C.L D' D) :
    Acc1 C fs { ns := ns, K := K, D := D, clean := false, flags := [x] }
      (.ifNZ (.var x) [.callFlag n x ⟨a, ei, ri, ii, wi, eo, ro, io, wo, none⟩])
      { ns := ns, K := K, D := D', clean := false, flags := [x] } := by
  have hb : bodyS { ns := ns, K := K, D := D, clean := false, flags := [x] } (.var x) =
    { ns := ns, K := K, D := D, clean := true, flags := [x] } := by
    simp [bodyS, isFlagE]
  have hsk : skipS { ns := ns, K := K, D := D, clean := false, flags := [x] } (.var x) =
    { ns := ns, K := K, D := D, clean := false, flags := [x] } := by
    simp [skipS, skipClean]
  refine Acc1.ifNZ (Tb := { ns := ns, K := K, D := D', clean := false, flags := [x] }) (ok_var hx)
    ?_ (exitTo_cons (xs := []) rfl) ?_ ?_
  · rw [hb]
    exact Acc.cons (Acc1.callFlagS hx hf hK h1 h2 h3 h4 h5 h6 h7 h8 h9 hD) (Acc.nil (SLe.refl _ _))
  · refine ⟨rfl, ?_, DLe.refl _ _, Or.inr ⟨rfl, by simp [scopeF, hx]⟩⟩
    intro y v hy
    rw [look_scopeK, ite_eq_left (hKn _ (look_mem hy))]
    exact hy
  · rw [hsk]
    exact ⟨rfl, KLe.refl _, hD', FLe.refl _⟩

/-- `sflag hD hD'`: a guarded flag call; `hD`, `hD'` say which slots are kept as the bound. -/
macro "sflag" hD:term:max hD':term:max : tactic =>
  `(tactic| (step (Acc1.flagIfS ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun j hj => ?_) (fun j hj => ?_)
               (IsMain.isRom (by assumption) (by decide)) $hD $hD')
             · mem_ns
             · var_ok
             · simp [look_cons]
             · simp [*]
             · aok
             · aok
             · ev
             · ev
             · omega
             · omega
             · slot
             · slot))

/-- The scope inside the batching block, after its two variables. -/
def batN (ns : List String) : List String := "acc_pair_alpha" :: "batch_ptr" :: ns

/-- The bound between the statements of the batching block after the hash: `success` is the flag,
    and the frame's 17 words are written. -/
def batS (L : Layout) (ns : List String) : SState :=
  { ns := batN ns,
    K := [("batch_ptr", BitVec.ofNat 256 (L.addr .bat 4)), ("r", BitVec.ofNat 256 frMod)],
    D := lowD L .bat 4 17, clean := false, flags := ["success"] }

/-- **One side of the batching is accepted**: the accumulator's point times the multiplier, plus the
    opening's point, stored over it. For any two points of `data`, at `k` and `a`. -/
theorem foldAcc_ok (h : IsMain C.L m) (hm : m.ok = true) {ns : List String} (hr : "r" ∈ ns)
    (hs : "success" ∈ ns) (hw : 21 ≤ (C.L.region .bat).words) (n1 n2 : String) (k a : Nat)
    (hk : k + 4 ≤ (C.L.region .data).words) (ha : a + 4 ≤ (C.L.region .data).words)
    (t : List Trivia) (s : Nat) :
    Acc C none (batS C.L ns) (toACodeL (foldAccPC 4 ⟨n1, C.L.addr .data k, k⟩
      ⟨n2, C.L.addr .data a, a⟩ t s)) (batS C.L ns) := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hz := h.zone hm
  have hz' := lowZone h hm (r := .bat) (by decide)
  simp only [foldAccPC, G1Slot.copyTo, G1Slot.e, toACodeL, PCode.toACode, PExpr.toAExpr,
    flagCallIfPC, PCallIO.toCallIO, Option.map_none]
  unfold batS batN
  scopy (lowD_write (w' := 17) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
  sstore (lowD_write (w' := 17) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
  sflag (lowD_write (w' := 17) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
    (DLe.refl _ _)
  scopy (lowD_write (w' := 17) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
  sflag (lowD_write_data h hm (by decide) (by omega) (by omega)) (DLe.refl _ _)
  exact Acc.nil (SLe.refl _ _)

/-- A named slot of `data`, with the region's numbers: `t` is the word of `THETA_MPTR`. -/
theorem thetaG1_eq (h : IsMain C.L m) (hm : m.ok = true) {P : PairingPlan} (hP : PairFacts m P)
    (n : String) (w : Nat) : thetaG1 P.challengeMptr P.thetaMptr n w =
      ⟨n, C.L.addr .data ((P.thetaMptr - m.dataBase) / 32 + w),
        (P.thetaMptr - m.dataBase) / 32 + w⟩ := by
  obtain ⟨-, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hm
  obtain ⟨⟨-, -, h1⟩, -, ⟨h2, h3, h4⟩, -⟩ := hP
  simp only [thetaG1, dataIx, Layout.addr, h.dat, h1, G1Slot.mk.injEq, true_and]
  omega

/-- **The batching block keeps the cut**: the frame is filled, hashed, and used for both sides. -/
theorem batch_block_ok (h : IsMain C.L m) (hm : m.ok = true) {P : PairingPlan}
    (hP : PairFacts m P) {ns : List String} (hr : "r" ∈ ns) (hs : "success" ∈ ns)
    (hn : "acc_pair_alpha" ∉ ns ∧ "batch_ptr" ∉ ns) (s : Nat) :
    Acc1 C none (cutS C.L ns false false) (accBatchPC P s).toACode
      (cutS C.L ns false false) := by
  have hv : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => h.varFree hy
  have hz := h.zone hm
  have hz' := lowZone h hm (r := .bat) (by decide)
  have hs' := thetaG1_eq h hm hP
  obtain ⟨⟨p1, -, -⟩, ⟨p4, -, p6⟩, ⟨p7, p8, p9⟩, -⟩ := hP
  have hbw : 21 ≤ (C.L.region .bat).words := by
    simp only [h.low .bat (by decide)]; omega
  have hdw : (P.thetaMptr - m.dataBase) / 32 + 52 ≤ (C.L.region .data).words := by
    simp only [h.dat]; omega
  have hb : P.batchPtr = C.L.addr .bat 4 := by
    simp only [Layout.addr, h.low .bat (by decide), p4]
  have hx : lowIx P.lowMptr (C.L.addr .bat 4) = 4 := by
    rw [← hb, p1, p4, lowIx]; omega
  generalize (P.thetaMptr - m.dataBase) / 32 = t at hs' hdw
  obtain ⟨hn1, hn2⟩ := hn
  have h0 : DLe C.L (lowD C.L .bat 4 0) (persD C.L false) := by
    intro r i hh
    rw [lowD, DSet.has_write_iff] at hh
    rcases hh with ⟨_, hh⟩ | hh
    · omega
    · exact hh.1
  simp only [accBatchPC, accLhsSlot, accRhsSlot, pairingLhsSlot, pairingRhsSlot, hs', hb, hx,
    PCode.toACode, toACodeL_append]
  unfold cutS
  refine Acc1.blockS ["acc_pair_alpha", "batch_ptr"] (K1 := [("batch_ptr", BitVec.ofNat 256
    (C.L.addr .bat 4)), ("r", BitVec.ofNat 256 frMod)]) (F1 := ["success"]) (((Acc.append
    (T1 := batS C.L ns) ?_ (foldAcc_ok h hm hr hs hbw _ _ _ _ (by omega) (by omega) _ _)).append
    (foldAcc_ok h hm hr hs hbw _ _ _ _ (by omega) (by omega) _ _)).weaken
      ⟨rfl, KLe.refl _, persD_lowD h hm (by decide) (by omega), FLe.refl _⟩) ?_ ?_
  · simp only [G1Slot.copyTo, G1Slot.e, toACodeL, PCode.toACode, PExpr.toAExpr]
    slet (C.L.addr .bat 4)
    refine Acc.strengthen
      (S0 :=
        { ns := "batch_ptr" :: ns,
          K := [("batch_ptr", BitVec.ofNat 256 (C.L.addr .bat 4)), ("r", BitVec.ofNat 256 frMod)],
          D := lowD C.L .bat 4 0, clean := false, flags := ["success"] }) ?_
      ⟨rfl, KLe.refl _, h0, FLe.refl _⟩
    sstore (lowD_write (w' := 1) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
    scopy (lowD_write (w' := 5) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
    scopy (lowD_write (w' := 9) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
    scopy (lowD_write (w' := 13) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
    scopy (lowD_write (w' := 17) h hm (by decide) (by omega) (by omega) (by omega) (by omega))
    refine Acc.cons (Acc1.letU (ok_op2 (ok_keccak ?_ rfl ?_ ?_ (by omega) fun j hj => ?_) ?_)
      ?_ ?_ ?_ ?_) ?_
    · aok
    · ev
    · ev
    · slot
    · aok
    · mem_ns
    · var_ok
    · mem_ns
    · simp [look_cons]
    refine Acc.cons (Acc1.ifNZ (T := batS C.L ns) (Tb := batS C.L ns) ?_ ?_
      (exitTo_cons (xs := []) rfl) ?_ ?_) (Acc.nil (SLe.refl _ _))
    · aok
    · simp only [bodyS, isFlagE, Bool.false_eq_true, ite_false]
      ssetU
      exact Acc.nil (SLe.refl _ _)
    · unfold batS batN
      exact ⟨rfl, by kle [hr], DLe.refl _ _, Or.inr ⟨rfl, by simp [scopeF, hs]⟩⟩
    · simp only [skipS, skipClean, isFlagE, List.mem_singleton, String.reduceEq, decide_false,
        Bool.false_eq_true, ite_false]
      exact SLe.refl _ _
  · kle [hr]
  · simp [hs]

/-- **S10: the final pairing is accepted** from the cut after the opening, and ends at a clean cut.
    For every layout of a main block, every plan with `PairFacts`, with the batching or without it
    (`hasAcc`), every call number `site` and every scope `ns` of a cut.

    Hypotheses: `hns` the names in scope are those of a cut, so the block's own names are new;
    `hr`, `hs` the section reads `r` and assigns `success`; `he` the helper is in the table.

    What it does not say: that the pairing equation is the right one. -/
theorem pair_ok (h : IsMain C.L m) (hm : m.ok = true) (P : PairingPlan) (hP : PairFacts m P)
    (hasAcc : Bool) (site : Nat) (ns : List String) (hns : ∀ x ∈ ns, x ∈ allNames)
    (hr : "r" ∈ ns) (hs : "success" ∈ ns)
    (he : C.F.lookup "ec_pairing" = some (ecPairingPF P 0 0 0).sig.2) :
    Acc C none (cutS C.L ns false false) (toACodeL (finalPairingPC P hasAcc site))
      (cutS C.L ns false true) := by
  have hn : "acc_pair_alpha" ∉ ns ∧ "batch_ptr" ∉ ns :=
    ⟨fun e => absurd (hns _ e) (by decide), fun e => absurd (hns _ e) (by decide)⟩
  have hs' := thetaG1_eq h hm hP
  have hP' := hP
  obtain ⟨-, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hm
  obtain ⟨⟨p1, p2, -⟩, ⟨-, p5, p6⟩, ⟨p7, p8, p9⟩, p10⟩ := hP
  have hcall : ∀ n, Acc C none (cutS C.L ns false false)
      [requireSuccess.toACode, .call false ["success"] "ec_pairing" [.var "success",
        .lit (pairingRhsSlot P.challengeMptr P.thetaMptr).addr,
        .lit (pairingLhsSlot P.challengeMptr P.thetaMptr).addr]
        (ecPairingI P (pairingRhsSlot P.challengeMptr P.thetaMptr).ix
          (pairingLhsSlot P.challengeMptr P.thetaMptr).ix n)] (cutS C.L ns false true) := by
    intro n
    simp only [pairingRhsSlot, pairingLhsSlot, hs', requireSuccess, PCode.toACode, PExpr.toAExpr,
      toACodeL]
    have hf : P.framePtr = C.L.addr .pair 20 := by
      simp only [Layout.addr, h.low .pair (by decide), p5]
    unfold cutS
    refine Acc.cons (Acc1.guardS hs (Or.inr (by simp)) (by simp [look_cons])) (Acc.cons
      (ecPairing_call h hm P _ _ n 0 0 0 he hf (by rw [p1, p5, lowIx]; omega) ?_ ?_ ?_ ?_ ?_ hs
        (by simp [look_cons]) (ok_var hs) rfl rfl rfl rfl) (Acc.nil (SLe.refl _ _)))
    · simp only [Layout.addr, h.vk, p2]; omega
    · simp only [h.low .pair (by decide)]; omega
    · simp only [h.vk]; omega
    · simp only [h.dat]; omega
    · simp only [h.dat]; omega
  cases hasAcc
  · exact hcall site
  · exact Acc.cons (batch_block_ok h hm hP' hr hs hn site) (hcall (site + 4))

end Midfall.Proofs.Coverage
