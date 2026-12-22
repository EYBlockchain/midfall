import Midfall.Proofs.Coverage.Sections.Transcript.Parts
import Midfall.Proofs.Coverage.Sections.Transcript.NoFlag

/-!
# Midfall.Proofs.Coverage.Sections.Transcript: the transcript section is accepted

## Purpose
The triple of the whole transcript section between its two cuts, for every plan: the digest, the
public inputs, the user phases, the commitments, the evaluations, the opening's two points, and
every challenge between them. It is the field `tr` of `SectionsOk`. Layer: coverage (SPEC §3, §11).

## Main definitions
* `trComs T`: the commitments of the proof before the opening's two.
* `TrFacts m T`: **what the section needs of its record and of the memory map.**
* `TrCx C m T`: the hypotheses of the section, together.
* `nsAdv`, `nsMul`, `nsPerm`, `nsLook`, `nsTrash`: the names in scope after each part.

## Main statements
* `tr_ok`: **the transcript section is accepted, all phases, for every plan.**
* `TrCx.opening_ok`, `TrCx.look_ok`, `TrCx.limbs_ok`, `TrCx.qEvals_ok`, `TrCx.close_ok`: its parts.

## Proof strategy
1. Prove the triple from the bound `trS` without flags, and get the clean cut back from
   `Acc.clean`: the section makes no flag call (`tr_noFlag`).
2. Between two parts the bound is `trS … w p rK`: the words `w` in the buffer and the position `p`
   in the proof, both closed forms of the plan's counts. The parts are composed from the end, since
   the bound after a part determines the one before it.
3. An optional part leaves the same bound whether it is printed or not (`walk_opt`, `look_ok`).
4. The closing tests are not decided: the cursor's value is forgotten before them. So the section
   needs no fact about the position after the proof.

## Assumptions
`m.ok = true` and `TrFacts`, which `Transcript/OfPlan.lean` proves for the records of a plan. One of
its fields, `first`, needs a condition on the key that the planner does not test (`FirstRunFits`).

## Not covered
The meaning of the section (`Midfall.Proofs.Algebra`).

## References
`Midfall/Ir/Blocks/Transcript/Segment.lean` (`transcriptPC`); `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

/-- The commitments of the proof before the opening's two. -/
def trComs (T : TranscriptPlan) : Nat :=
  T.totalAdvices + T.numLookups + T.numPermutationZs + T.totalHelpers + T.numLookups +
    T.numTrashcans + T.numQuotients

/-- **What the transcript needs** of its record `T` and of the memory map `m`. For the records of a
    plan: `TrFacts.of_plan`. -/
structure TrFacts (m : MainMap) (T : TranscriptPlan) : Prop where
  /-- `TRANSCRIPT_MPTR` is the low base (`Plan.transcript`, `rfl`). -/
  tm : T.transcriptMptr = m.low
  /-- `CHALLENGE_MPTR` is the base of `data` (`rfl`). -/
  ch : T.challengeMptr = m.dataBase
  /-- The digest is the payload's first word (`vkSlot .digest`). -/
  digest : T.vkDigestMptr = m.vk ∧ m.vk + 32 ≤ m.dataBase
  /-- **The first run fits the buffer.** The planner does not test it: see `FirstRunFits`. -/
  first : m.low + 32 * firstRun (6 + T.numInstances) T.userPhases ≤ m.vk
  /-- Every other run fits it (the planner's bound for the whole proof at once). -/
  buf : m.low + 32 * (1 + 4 * trComs T + T.numEvals + T.numPointSets) ≤ m.vk
  /-- The user phases' challenges are words of `data` (they end at `THETA_MPTR`). -/
  user : ∀ u ∈ T.userPhases, m.dataBase + 32 * (u.challengeOffset + u.numChallenges) ≤ m.sel
  /-- So are the ten named challenges, -/
  theta : InData m T.thetaMptr 10
  /-- the commitments, -/
  comms : InData m T.commsMptrBase (4 * trComs T)
  /-- the evaluations, -/
  evals : InData m T.reversedEvalsMptr T.numEvals
  /-- `f_com`, -/
  fCom : InData m T.fComMptr 4
  /-- `pi`, -/
  pi : InData m T.piMptr 4
  /-- and the word with the position of the `q_eval`s. -/
  qCptr : InData m T.qEvalCptrMptr 1
  /-- The calldata positions of the public inputs are words, -/
  inst : T.instanceCptr + 32 * T.numInstances < 2 ^ 256
  /-- and those of the proof. -/
  proof : T.proofCptr + T.proofLen < 2 ^ 256

/-- **The hypotheses of the section, together**: the layout, the facts, the four helpers. -/
structure TrCx (C : Ctx) (m : MainMap) (T : TranscriptPlan) : Prop where
  /-- The layout is that of a main block. -/
  main : IsMain C.L m
  /-- Its regions are in order. -/
  ok : m.ok = true
  /-- The record fits the map. -/
  facts : TrFacts m T
  /-- `transcript_init` is in the table. -/
  ti : C.F.lookup "transcript_init" = some (transcriptInitPF T.transcriptMptr).sig.2
  /-- `common_word` is in the table. -/
  cw : C.F.lookup "common_word" = some (commonWordPF 0).sig.2
  /-- `common_uncompressed_g1` is in the table. -/
  g1 : C.F.lookup "common_uncompressed_g1" = some (g1PF 0).sig.2
  /-- `squeeze_to` is in the table. -/
  sq : C.F.lookup "squeeze_to" = some (squeezePF m.low 0 "data" 0).sig.2

/-! ### The scopes -/

/-- The names in scope during the user phases. -/
def nsAdv : List String := "advice_walk" :: "proof_cptr" :: "buf_len" :: baseNames
/-- The names in scope after the multiplicities. -/
def nsMul (nL : Nat) : List String := (if nL = 0 then [] else ["lookup_m_walk"]) ++ nsAdv
/-- The names in scope after the permutation products. -/
def nsPerm (nL nP : Nat) : List String := (if nP = 0 then [] else ["perm_z_walk"]) ++ nsMul nL
/-- The names in scope after the lookups. -/
def nsLook (nL nP : Nat) : List String :=
  (if nL = 0 then [] else ["lookup_z_walk", "lookup_helper_walk"]) ++ nsPerm nL nP
/-- The names in scope after the trash commitments. -/
def nsTrash (nL nP nT : Nat) : List String :=
  (if nT = 0 then [] else ["trashcan_walk"]) ++ nsLook nL nP

/-- The names of the cut after the section, from these. -/
theorem tNames_eq (T : TranscriptPlan) :
    tNames T = "quotient_walk" :: nsTrash T.numLookups T.numPermutationZs T.numTrashcans := by
  simp [tNames, walkNames, nsTrash, nsLook, nsPerm, nsMul, nsAdv]

/-- The scope during the user phases. -/
theorem scAdv : TrScope nsAdv := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩
/-- The scope after the multiplicities. -/
theorem scMul (nL : Nat) : TrScope (nsMul nL) := scAdv.opt (by decide)
/-- The scope after the permutation products. -/
theorem scPerm (nL nP : Nat) : TrScope (nsPerm nL nP) := (scMul nL).opt (by decide)
/-- The scope after the lookups. -/
theorem scLook (nL nP : Nat) : TrScope (nsLook nL nP) := (scPerm nL nP).opt (by decide)
/-- The scope after the trash commitments. -/
theorem scTrash (nL nP nT : Nat) : TrScope (nsTrash nL nP nT) := (scLook nL nP).opt (by decide)

/-- Each walk is new where it is declared. -/
theorem fresh_walks (nL nP nT : Nat) :
    "lookup_m_walk" ∉ nsAdv ∧ "perm_z_walk" ∉ nsMul nL ∧ "lookup_helper_walk" ∉ nsPerm nL nP ∧
      "lookup_z_walk" ∉ nsPerm nL nP ∧ "trashcan_walk" ∉ nsLook nL nP ∧
      "quotient_walk" ∉ nsTrash nL nP nT := by
  by_cases h1 : nL = 0 <;> by_cases h2 : nP = 0 <;> by_cases h3 : nT = 0 <;>
    simp [nsTrash, nsLook, nsPerm, nsMul, nsAdv, baseNames, h1, h2, h3]

namespace TrCx
variable {C : Ctx} {m : MainMap} {T : TranscriptPlan} {fs : Option (List String)}

/-- The sizes of the runs, in words of the buffer. -/
theorem sizes (X : TrCx C m T) : 6 ≤ (C.L.region "tr").words ∧
    firstRun (6 + T.numInstances) T.userPhases ≤ (C.L.region "tr").words ∧
    1 + 4 * trComs T + T.numEvals + T.numPointSets ≤ (C.L.region "tr").words := by
  have h1 := (X.main.lowWords X.ok (r := "tr") (by decide)).2
  have h2 := X.facts.first
  have h3 := X.facts.buf
  simp only [tr_region X.main]
  omega

/-- **A squeeze into the named challenge `k`.** -/
theorem named (X : TrCx C m T) {ns : List String} (hs : TrScope ns) {E : List (String × U256)}
    {cn : String} {k w p : Nat} (hk : k < 10) (hw : w ≤ (C.L.region "tr").words) :
    Acc1 C fs (trS C.L ns w p E) (namedSqPC T cn k w).toACode (trS C.L ns 1 p E) := by
  obtain ⟨h1, h2⟩ := in_data X.main X.facts.theta
  have hx : T.chIdx k = dataIx m.dataBase T.thetaMptr + k := by
    rw [TranscriptPlan.chIdx, X.facts.ch]; rfl
  have hA : T.chAt k = C.L.addr "data" (T.chIdx k) := by
    rw [hx, TranscriptPlan.chAt]
    simp only [Layout.addr] at h1 ⊢; omega
  exact sq_ok X.main X.ok X.sq hs X.facts.tm (fun _ => rfl)
    (fun K => by simp [AExpr.stat, PExpr.toAExpr, hA]) hw (by rw [hx]; omega)

/-- **What is absorbed before the proof**: the key's digest, the identity of the committed
    instance, the public inputs; then the two cursors over the proof. -/
theorem opening_ok (X : TrCx C m T) :
    Acc C fs (lb baseNames rK (persD C.L false))
      (toACodeL (headPC T.vkDigestMptr T.transcriptMptr ++
        [.pre [.blank] (idAbsorbPC 1),
         .pre [.blank] (instBlockPC T.numInstances T.instanceCptr 5)] ++
        withPre [.blank] (proofCursorPC T.proofCptr T.commsMptrBase)))
      (trS C.L nsAdv (6 + T.numInstances) T.proofCptr
        (("advice_walk", BitVec.ofNat 256 (C.L.addr "data" (T.dIx T.commsMptrBase))) :: rK)) := by
  obtain ⟨W0, W1, -⟩ := X.sizes
  have W2 := le_firstRun T.userPhases (6 + T.numInstances)
  have hvf : ∀ y, y ≠ "vk" → C.L.varFree y = true := fun _ hy => X.main.varFree hy
  have hro : C.L.isRom "tr" = false := X.main.isRom (by decide)
  obtain ⟨⟨hlow, _, _, _, _, _, _, _, _⟩, -⟩ := (MainMap.ok_iff m).mp X.ok
  have ht0 : T.transcriptMptr = C.L.addr "tr" 0 := by
    simp [Layout.addr, tr_region X.main, X.facts.tm]
  have hvk : T.vkDigestMptr = C.L.addr "vk" 0 := by
    simp [Layout.addr, X.main.vk, X.facts.digest.1]
  have hv0 : 0 < (C.L.region "vk").words := by
    have := X.facts.digest.2; simp only [X.main.vk]; omega
  have ha (i k : Nat) : BitVec.ofNat 256 (C.L.addr "tr" i) + BitVec.ofNat 256 (32 * k) =
      BitVec.ofNat 256 (C.L.addr "tr" (i + k)) := by
    rw [BitVec.ofNat_add_ofNat]; simp only [Layout.addr]; congr 1; omega
  have hcom := (in_data X.main X.facts.comms).1
  -- the digest
  refine Acc.cons ((ti_low X.ti (by rw [X.facts.tm]; omega) hvf (by decide)).weaken
    (T' := lb ("buf_len" :: baseNames) (("buf_len", BitVec.ofNat 256 (C.L.addr "tr" 0)) :: rK)
      (trD C.L 0)) ⟨rfl, by rw [ht0]; exact KLe.refl _, trD_zero, FLe.refl _⟩) ?_
  refine Acc.cons (cw_low X.main X.ok X.cw List.mem_cons_self (by simp [look_cons])
    (by simp [AExpr.ok, AExpr.stat, PExpr.toAExpr, hvk, slotOk, hv0,
      persD_trD X.main X.ok (Nat.zero_le _) _ _ (persD_vk X.main X.ok false hv0)]) (by omega)
    (K' := ("buf_len", BitVec.ofNat 256 (C.L.addr "tr" 1)) :: rK) (by simp only [rK]; kle)) ?_
  -- the identity
  refine Acc.cons (T1 := lb ("buf_len" :: baseNames)
    (("buf_len", BitVec.ofNat 256 (C.L.addr "tr" 5)) :: rK) (trD C.L 5)) ?_ ?_
  · refine Acc1.weaken (Acc1.block (T := lb ("buf_len" :: baseNames)
      (("buf_len", BitVec.ofNat 256 (C.L.addr "tr" 5)) :: rK) (trD C.L 5)) ?_ (exitTo_mk _ _ _ _ _))
      ⟨rfl, kle_scopeK (ns := "buf_len" :: baseNames) (K := ("buf_len", _) :: rK)
        (by simp [baseNames]), DLe.refl _ _, FLe.of_bot rfl rfl⟩
    refine Acc.cons (store_tr X.main X.ok (by simp [AExpr.ok, PExpr.toAExpr]) rfl
      (by simp [AExpr.stat, PExpr.toAExpr, look_cons]) (by omega)) ?_
    refine Acc.cons (store_tr X.main X.ok (w := 2) (by simp [AExpr.ok, PExpr.toAExpr]) rfl
      (by simpa [AExpr.stat, PExpr.toAExpr, look_cons, Op2.eval] using ha 1 1) (by omega)) ?_
    refine Acc.cons (store_tr X.main X.ok (w := 3) (by simp [AExpr.ok, PExpr.toAExpr]) rfl
      (by simpa [AExpr.stat, PExpr.toAExpr, look_cons, Op2.eval] using ha 1 2) (by omega)) ?_
    refine Acc.cons (store_tr X.main X.ok (w := 4) (by simp [AExpr.ok, PExpr.toAExpr]) rfl
      (by simpa [AExpr.stat, PExpr.toAExpr, look_cons, Op2.eval] using ha 1 3) (by omega)) ?_
    refine Acc.cons (Acc1.assign_low (by simp [AExpr.ok, PExpr.toAExpr]) (by simp)
      (hvf _ (by decide)) ?_) (Acc.nil (SLe.refl _ _))
    rw [← ha 1 4]; simp only [rK, PExpr.toAExpr]; kle
  -- the public inputs
  refine Acc.cons (T1 := lb ("buf_len" :: baseNames)
    (("buf_len", BitVec.ofNat 256 (C.L.addr "tr" (6 + T.numInstances))) :: rK)
    (trD C.L (6 + T.numInstances))) ?_ ?_
  · have := inst_ok (fs := fs) X.main X.ok X.cw (ns := "buf_len" :: baseNames) (by decide)
      (by decide) (by decide) (by decide) T.numInstances (w := 5) (by omega) X.facts.inst
    rwa [show 5 + 1 + T.numInstances = 6 + T.numInstances by omega] at this
  -- the cursors
  refine Acc.cons (Acc1.letE_low (K' := ("buf_len", BitVec.ofNat 256
    (C.L.addr "tr" (6 + T.numInstances))) :: ("proof_cptr", BitVec.ofNat 256 T.proofCptr) :: rK)
    rfl (by simp [baseNames]) (hvf _ (by decide)) (by simp only [rK, PExpr.toAExpr]; kle)) ?_
  refine Acc.cons (Acc1.letE_low rfl (by simp [baseNames]) (hvf _ (by decide)) ?_)
    (Acc.nil (SLe.refl _ _))
  rw [show T.dIx T.commsMptrBase = dataIx m.dataBase T.commsMptrBase by
    rw [TranscriptPlan.dIx, X.facts.ch], ← hcom]
  simp only [rK, PExpr.toAExpr]; kle

/-- The commitments of each kind are words of `data`. -/
theorem bases (X : TrCx C m T) :
    InData m T.lookupMBase (4 * T.numLookups) ∧ InData m T.permZBase (4 * T.numPermutationZs) ∧
    InData m T.lookupHelperBase (4 * T.totalHelpers) ∧ InData m T.lookupZBase (4 * T.numLookups) ∧
    InData m T.trashcanBase (4 * T.numTrashcans) ∧
    InData m T.quotientBase (4 * T.numQuotients) := by
  have h := X.facts.comms
  simp only [InData, trComs, TranscriptPlan.lookupMBase, TranscriptPlan.permZBase,
    TranscriptPlan.lookupHelperBase, TranscriptPlan.lookupZBase, TranscriptPlan.trashcanBase,
    TranscriptPlan.quotientBase] at h ⊢
  omega

/-- **The lookups' part**, printed only if there is a lookup: its two walks, then every lookup. -/
theorem look_ok (X : TrCx C m T) {p p' w' : Nat} (t1 : List Trivia) (cn1 cn2 : String)
    (hp : p + 128 * (T.totalHelpers + T.numLookups) < 2 ^ 256)
    (hw' : w' = 1 + 4 * T.numPermutationZs + 4 * (T.totalHelpers + T.numLookups))
    (hp' : p' = p + 128 * (T.totalHelpers + T.numLookups)) :
    Acc C fs (trS C.L (nsPerm T.numLookups T.numPermutationZs) (1 + 4 * T.numPermutationZs) p rK)
      (toACodeL (if T.numLookups = 0 then [] else
        [.pre t1 (.letE "lookup_helper_walk" (pn cn1 T.lookupHelperBase)),
         .letE "lookup_z_walk" (pn cn2 T.lookupZBase)] ++
        lookupsPC 0 (1 + 4 * T.numPermutationZs) (T.dIx T.lookupHelperBase)
          (T.dIx T.lookupZBase) T.lookupHelpers))
      (trS C.L (nsLook T.numLookups T.numPermutationZs) w' p' rK) := by
  subst hw' hp'
  have hsum : T.totalHelpers = T.lookupHelpers.sum := rfl
  have hlen : T.numLookups = T.lookupHelpers.length := rfl
  have hs := scLook T.numLookups T.numPermutationZs
  obtain ⟨-, -, W1⟩ := X.sizes
  obtain ⟨-, -, b1, b2, -, -⟩ := X.bases
  obtain ⟨a1, c1⟩ := in_data X.main b1
  obtain ⟨a2, c2⟩ := in_data X.main b2
  obtain ⟨-, -, f1, f2, -, -⟩ := fresh_walks T.numLookups T.numPermutationZs 0
  by_cases hn : T.numLookups = 0
  · have h0 : T.lookupHelpers = [] := List.length_eq_zero_iff.mp hn
    rw [hn, hsum, h0]
    simp only [ite_true, nsLook, List.sum_nil]
    exact Acc.nil (SLe.refl _ _)
  · have hns : nsLook T.numLookups T.numPermutationZs = "lookup_z_walk" :: "lookup_helper_walk" ::
        nsPerm T.numLookups T.numPermutationZs := by simp [nsLook, hn]
    rw [hns] at hs ⊢
    simp only [hn, ite_false, TranscriptPlan.dIx, X.facts.ch, List.cons_append, List.nil_append]
    refine Acc.cons (Acc1.letE_low (K' := ("buf_len", BitVec.ofNat 256
      (C.L.addr "tr" (1 + 4 * T.numPermutationZs))) :: ("proof_cptr", BitVec.ofNat 256 p) ::
      ("lookup_helper_walk", BitVec.ofNat 256 T.lookupHelperBase) :: rK) rfl f1
      (X.main.varFree (by decide)) (by simp only [rK, PExpr.toAExpr]; kle)) ?_
    refine Acc.cons (Acc1.letE_low (K' := ("buf_len", BitVec.ofNat 256
      (C.L.addr "tr" (1 + 4 * T.numPermutationZs))) :: ("proof_cptr", BitVec.ofNat 256 p) ::
      ("lookup_helper_walk", BitVec.ofNat 256 T.lookupHelperBase) ::
      ("lookup_z_walk", BitVec.ofNat 256 T.lookupZBase) :: rK) rfl (by simp [f2])
      (X.main.varFree (by decide)) (by simp only [rK, PExpr.toAExpr]; kle)) ?_
    have := lookups_ok (fs := fs) X.main X.ok X.g1 hs (by simp) (by simp) T.lookupHelpers 0
      (1 + 4 * T.numPermutationZs) (dataIx m.dataBase T.lookupHelperBase)
      (dataIx m.dataBase T.lookupZBase) p (by simp only [trComs] at W1; omega) (by omega)
      (by omega) (by omega)
    rw [← a1, ← a2, ← hsum, ← hlen] at this
    exact this

/-- **The evaluations**, spilled into `data`. -/
theorem evals_ok (X : TrCx C m T) {ns : List String} (hs : TrScope ns) (t c : List Trivia)
    {cn : String} {p : Nat} (hp : p + 32 * T.numEvals < 2 ^ 256) :
    Acc1 C fs (trS C.L ns 1 p rK)
      (PCode.pre t (.block [.letE "eval_buf" (pn cn T.reversedEvalsMptr),
        frLoopPC c true T.numEvals 1 (T.dIx T.reversedEvalsMptr) "data"])).toACode
      (trS C.L ns (1 + T.numEvals) (p + 32 * T.numEvals) rK) := by
  obtain ⟨-, -, W1⟩ := X.sizes
  obtain ⟨a1, c1⟩ := in_data X.main X.facts.evals
  have he : "eval_buf" ∉ ns := hs.fresh (by decide)
  rw [TranscriptPlan.dIx, X.facts.ch]
  refine Acc1.weaken (Acc1.block (Acc.cons (Acc1.letE_low (K' := frK C.L true 1 p
    (dataIx m.dataBase T.reversedEvalsMptr) rK 0) rfl he (X.main.varFree (by decide)) ?_)
    (Acc.cons (fr_loop X.main X.ok X.cw (List.mem_cons_of_mem _ hs.bl)
      (List.mem_cons_of_mem _ hs.pc) (List.mem_cons_of_mem _ hs.r)
      (by simp [hs.fresh (x := "end") (by decide)]) (by simp [hs.fresh (x := "eval") (by decide)])
      (by simp [hs.r]) true c "data" T.numEvals (fun _ => ⟨rfl, List.mem_cons_self, c1⟩)
      (by omega) hp) (Acc.nil (SLe.refl _ _)))) (exitTo_cons (xs := ["eval_buf"]) rfl))
      ⟨rfl, ?_, DLe.refl _ _, FLe.of_bot rfl rfl⟩
  · simp only [frK, rK, ite_true, List.cons_append, List.nil_append, Nat.add_zero, Nat.mul_zero,
      ← a1, PExpr.toAExpr]
    kle
  · intro y v hy
    have hy' := kle_scopeK (ns := ns) (K := ("buf_len", BitVec.ofNat 256
      (C.L.addr "tr" (1 + T.numEvals))) :: ("proof_cptr", BitVec.ofNat 256
        (p + 32 * T.numEvals)) :: rK) (by simp [hs.bl, hs.pc, hs.r]) _ _ hy
    rw [look_scopeK] at hy' ⊢
    split at hy'
    · next hmem =>
      have hne : y ≠ "eval_buf" := fun hh => he (hh ▸ hmem)
      rw [ite_eq_left hmem]
      simp only [frK, rK, ite_true, List.cons_append, List.nil_append, look_cons, look_nil]
        at hy' ⊢
      grind
    · cases hy'

/-- **The mask of `x3`**, when the option asks for it. -/
theorem mask_ok (X : TrCx C m T) {ns : List String} {K : List (String × U256)} {w : Nat}
    (hw : w ≤ (C.L.region "tr").words) :
    Acc C fs (lb ns K (trD C.L w))
      (toACodeL (if T.truncatedChallenges then [x3MaskPC (T.chAt 8) (T.chIdx 8) "data"] else []))
      (lb ns K (trD C.L w)) := by
  obtain ⟨h1, h2⟩ := in_data X.main X.facts.theta
  have hx : T.chIdx 8 = dataIx m.dataBase T.thetaMptr + 8 := by
    rw [TranscriptPlan.chIdx, X.facts.ch]; rfl
  have hA : T.chAt 8 = C.L.addr "data" (T.chIdx 8) := by
    rw [hx, TranscriptPlan.chAt]
    simp only [Layout.addr] at h1 ⊢; omega
  have hi : T.chIdx 8 < (C.L.region "data").words := by omega
  split
  · exact Acc.cons (store_data X.main X.ok rfl (by
      simp [AExpr.ok, AExpr.stat, PExpr.toAExpr, ← hA, slotOk, hi,
        trD_has_data X.main X.ok hw hi]) (by simp [AExpr.stat, PExpr.toAExpr, hA]) hw hi)
      (Acc.nil (SLe.refl _ _))
  · exact Acc.nil (SLe.refl _ _)

/-- **The two closing tests.** Neither is decided by the bound: what the parser has read is
    forgotten first. -/
theorem close_ok {ns : List String} (hpc : "proof_cptr" ∈ ns) (hsu : "success" ∈ ns)
    {K : List (String × U256)} {D : DSet} (h1 : look K "proof_cptr" = none)
    (h2 : look K "success" = none) (nA : Nat) :
    Acc C fs (lb ns K D) (toACodeL (withPre [.blank] (closePC nA))) (lb ns K D) :=
  Acc.cons (guard_low (by simp [AExpr.ok, PExpr.toAExpr, hpc])
      (by simp [AExpr.stat, PExpr.toAExpr, h1]))
    (Acc.cons (guard_low (by simp [AExpr.ok, PExpr.toAExpr, hsu])
      (by simp [AExpr.stat, PExpr.toAExpr, h2])) (Acc.nil (SLe.refl _ _)))

/-- **From `y` to `x2`**: the quotient's limbs, `x`, the evaluations, `x1`, `x2`. -/
theorem limbs_ok (X : TrCx C m T) {ns : List String} (hs : TrScope ns)
    (hq : "quotient_walk" ∉ ns) {w p : Nat} (hw : w ≤ (C.L.region "tr").words)
    (hp : p + 128 * T.numQuotients + 32 * T.numEvals < 2 ^ 256)
    {t1 t2 t3 t4 t5 t6 t7 : List Trivia} {c1 c2 c3 c4 c5 c6 : String} :
    Acc C fs (trS C.L ns w p rK)
      (toACodeL [.pre t1 (namedSqPC T c1 4 w),
        .pre t2 (.letE "quotient_walk" (pn c2 T.quotientBase)),
        g1LoopPC t3 "quotient_walk" "data" [] T.numQuotients 1 (T.dIx T.quotientBase),
        .pre t4 (namedSqPC T c3 5 (1 + 4 * T.numQuotients)),
        .pre t5 (.block [.letE "eval_buf" (pn c4 T.reversedEvalsMptr),
          frLoopPC t6 true T.numEvals 1 (T.dIx T.reversedEvalsMptr) "data"]),
        .pre t7 (namedSqPC T c5 6 (1 + T.numEvals)), namedSqPC T c6 7 1])
      (trS C.L ("quotient_walk" :: ns) 1 (p + 128 * T.numQuotients + 32 * T.numEvals) rK) := by
  obtain ⟨W0, -, W1⟩ := X.sizes
  obtain ⟨-, -, -, -, -, b⟩ := X.bases
  simp only [trComs] at W1
  have hq' := walk_ok (fs := fs) X.main X.ok X.g1 hs (by decide) hq (by decide)
    T.numQuotients (w := 1) (p := p) b (by omega) (by omega)
  rw [show dataIx m.dataBase T.quotientBase = T.dIx T.quotientBase by
    rw [TranscriptPlan.dIx, X.facts.ch]] at hq'
  have hs' := hs.cons (x := "quotient_walk") (by decide)
  refine Acc.cons (X.named hs (by decide) hw) (Acc.append (xs := [_, _]) hq' ?_)
  exact Acc.cons (X.named hs' (by decide) (by omega)) (Acc.cons (X.evals_ok hs' _ _ (by omega))
    (Acc.cons (X.named hs' (by decide) (by omega)) (Acc.cons (X.named hs' (by decide) (by omega))
      (Acc.nil (SLe.refl _ _)))))

/-- **`q_eval`s and `x4`**: the position of the `q_eval`s is stored, then they are read. -/
theorem qEvals_ok (X : TrCx C m T) {ns : List String} (hs : TrScope ns) {p : Nat}
    (hp : p + 32 * T.numPointSets < 2 ^ 256) {t1 t2 t3 : List Trivia} {c1 c2 : String} :
    Acc C fs (trS C.L ns 1 p rK)
      (toACodeL [.pre t1 (.store (pn c1 T.qEvalCptrMptr) "data" (T.dIx T.qEvalCptrMptr)
          (pv "proof_cptr")), frLoopPC t2 false T.numPointSets 1 0,
        .pre t3 (namedSqPC T c2 9 (1 + T.numPointSets))])
      (trS C.L ns 1 (p + 32 * T.numPointSets) rK) := by
  obtain ⟨W0, -, W1⟩ := X.sizes
  obtain ⟨a1, c1⟩ := in_data X.main X.facts.qCptr
  rw [TranscriptPlan.dIx, X.facts.ch]
  refine Acc.cons (store_data X.main X.ok rfl (by simp [AExpr.ok, PExpr.toAExpr, hs.pc])
    (by simp only [AExpr.stat, PExpr.toAExpr, ← a1]) (by omega) (by omega)) (Acc.cons ?_
      (Acc.cons (X.named hs (by decide) (by omega)) (Acc.nil (SLe.refl _ _))))
  exact fr_loop (E := rK) (a := 0) X.main X.ok X.cw hs.bl hs.pc hs.r (hs.fresh (by decide))
    (hs.fresh (by decide)) (by simp [hs.r]) false _ "evals" T.numPointSets (by simp) (by omega) hp

end TrCx

/-- **The transcript section is accepted, all phases**.
    * Statement: from the cut after the key section to the cut after the transcript, in which the
      walks of the section are declared and `data` is still written.
    * For every plan with `TrFacts`: any number of public inputs, phases, lookups, permutation
      products, trash arguments, quotient limbs, evaluations and point sets.
    * `hi`, `hw`, `hg`, `hs`: the four helpers have their signatures in the table.
    * Used by `sectionsOk_plan`, the field `tr` of `SectionsOk`. -/
theorem tr_ok {C : Ctx} {m : MainMap} (h : IsMain C.L m) (hm : m.ok = true) (T : TranscriptPlan)
    (hT : TrFacts m T)
    (hi : C.F.lookup "transcript_init" = some (transcriptInitPF T.transcriptMptr).sig.2)
    (hw : C.F.lookup "common_word" = some (commonWordPF 0).sig.2)
    (hg : C.F.lookup "common_uncompressed_g1" = some (g1PF 0).sig.2)
    (hs : C.F.lookup "squeeze_to" = some (squeezePF T.transcriptMptr 0 "data" 0).sig.2) :
    Acc C none (cutS C.L baseNames false true) (toACodeL (transcriptPC T))
      (cutS C.L (tNames T) false true) := by
  have X : TrCx C m T := ⟨h, hm, hT, hi, hw, hg, hT.tm ▸ hs⟩
  obtain ⟨W0, W1, W2⟩ := X.sizes
  have W3 := phasesEnd_le T.userPhases (6 + T.numInstances)
  obtain ⟨b1, b2, -, -, b5, -⟩ := X.bases
  obtain ⟨f1, f2, -, -, f5, f6⟩ :=
    fresh_walks T.numLookups T.numPermutationZs T.numTrashcans
  have hA : T.totalAdvices = advSum T.userPhases := rfl
  have hp := hT.proof
  simp only [TranscriptPlan.proofLen, hA] at hp
  simp only [trComs, hA] at W2
  have hix : ∀ a, T.dIx a = dataIx m.dataBase a := fun a => by rw [TranscriptPlan.dIx, hT.ch]
  have s0 := scAdv
  have s1 := scMul T.numLookups
  have s2 := scPerm T.numLookups T.numPermutationZs
  have s3 := scLook T.numLookups T.numPermutationZs
  have s4 := scTrash T.numLookups T.numPermutationZs T.numTrashcans
  have s5 := s4.cons (x := "quotient_walk") (by decide)
  suffices hb : Acc C none (lb baseNames rK (persD C.L false)) (toACodeL (transcriptPC T))
      (lb (tNames T) rK (persD C.L false)) from hb.clean (tr_noFlag T)
  rw [tNames_eq]
  simp only [transcriptPC]
  iterate 15 rw [toACodeL_append]
  -- from the end: the closing tests, `pi`, the `q_eval`s with `x4`, the mask, `x3`, `f_com`
  refine Acc.append (T1 := lb ("quotient_walk" :: nsTrash T.numLookups T.numPermutationZs
    T.numTrashcans) rK (persD C.L false)) ?_ (TrCx.close_ok s5.pc s5.su rfl rfl _)
  obtain ⟨a1, c1⟩ := in_data h hT.pi
  obtain ⟨a2, c2⟩ := in_data h hT.fCom
  refine Acc.append ?_ ((g1_named h hm hg s5 _ _ (E := rK) (w := 1) (p := T.proofCptr +
    128 * trComs T + 32 * T.numEvals + 128 + 32 * T.numPointSets) (by rw [hix]; exact a1) (by omega)
    (by rw [hix]; exact c1)).weaken ⟨rfl, by simp only [rK]; kle, persD_trD h hm (by omega),
      FLe.refl _⟩)
  refine Acc.append ?_ (X.qEvals_ok s5 (by simp only [trComs, hA]; omega))
  refine Acc.append ?_ (X.mask_ok (by omega))
  refine Acc.append ?_ (Acc.cons (X.named s5 (by decide) (w := 5) (by omega))
    (Acc.nil (SLe.refl _ _)))
  refine Acc.append ?_ (g1_named h hm hg s5 _ _ (w := 1) (by rw [hix]; exact a2) (by omega)
    (by rw [hix]; exact c2))
  -- the quotient's limbs, `x`, the evaluations, `x1`, `x2`; the trash commitments
  refine Acc.append ?_ ((X.limbs_ok s4 f6 (w := 1 + 4 * T.numTrashcans) (p := T.proofCptr +
    128 * (trComs T - T.numQuotients)) (by omega) (by simp only [trComs, hA]; omega)).weaken ?_)
  rotate_left
  · rw [show T.proofCptr + 128 * trComs T = T.proofCptr + 128 * (trComs T - T.numQuotients) +
      128 * T.numQuotients by simp only [trComs]; omega]
    exact SLe.refl _ _
  refine Acc.append ?_ (walk_opt h hm hg s3 (by decide) f5 (by decide) T.numTrashcans (w := 1)
    (p := T.proofCptr + 128 * (trComs T - T.numQuotients - T.numTrashcans)) b5 (by omega)
    (by simp only [trComs, hA]; omega) _ _ _ rfl (by simp only [trComs]; omega) (hix _))
  -- the trash challenge, the lookups, the permutation products
  refine Acc.append ?_ (Acc.cons (X.named s3 (by decide) (by omega)) (Acc.nil (SLe.refl _ _)))
  refine Acc.append ?_ (X.look_ok (p := T.proofCptr + 128 * (advSum T.userPhases + T.numLookups +
    T.numPermutationZs)) _ _ _ (by omega) rfl (by simp only [trComs, hA]; omega))
  refine Acc.append ?_ (walk_opt h hm hg s1 (by decide) f2 (by decide) T.numPermutationZs (w := 1)
    (p := T.proofCptr + 128 * (advSum T.userPhases + T.numLookups)) b2 (by omega) (by omega) _ _ _
    rfl (by omega) (hix _))
  -- `beta`, `gamma`, the multiplicities, `theta`, the user phases
  refine Acc.append ?_ (Acc.cons (X.named s1 (by decide) (by omega))
    (Acc.cons (X.named s1 (by decide) (by omega)) (Acc.nil (SLe.refl _ _))))
  refine Acc.append ?_ (walk_opt h hm hg s0 (by decide) f1 (by decide) T.numLookups (w := 1)
    (p := T.proofCptr + 128 * advSum T.userPhases) b1 (by omega) (by omega) _ _ _
    rfl (by omega) (hix _))
  refine Acc.append ?_ (Acc.cons (X.named s0 (by decide) (by omega)) (Acc.nil (SLe.refl _ _)))
  have hc := (in_data h hT.comms).2
  simp only [trComs, hA] at hc
  refine Acc.append X.opening_ok (phases_ok h hm T hT.tm hT.ch hg X.sq s0 (by decide)
    T.userPhases 0 _ _ _ (fun u hu => ?_) W1 (by omega) (by rw [hix]; omega) (by omega))
  have := hT.user u hu
  simp only [h.dat]; omega

end Midfall.Proofs.Coverage
