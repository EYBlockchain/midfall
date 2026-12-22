import Midfall.Proofs.Algebra.Stages.Entry.Checks
import Midfall.Proofs.Algebra.Stages.Garbage.Decode
import Midfall.Proofs.Algebra.Stages.Garbage.ParseSection
import Midfall.Proofs.Algebra.Stages.TranscriptVPoints
import Midfall.Proofs.Algebra.Stages.TranscriptVTotal

/-!
# Midfall.Proofs.Algebra.Stages.Garbage.TranscriptWords: what the transcript has checked and copied

## Purpose
`parse_section` speaks of positions: section by section, word by word. The later files speak of
messages and of points by name. This file translates. Layer: algebra (SPEC §10), part 1, group W0 of
docs/STAGES.md.

## Main definitions
* `pointBytes p`: the byte of the calldata where each point starts, in the order of the points,
  section by section.

## Main statements
* `slotOffset_comms`, `_evals`, `_qEvals`, `ptCptr_eq`: where the messages of the plan's kinds
  start, and where the points do.
* `fr_index`: each message of kind `.fr` is an evaluation, or an evaluation at `x3`.
* `ptWords_of_parts`: from the sections of the memory map to `PtWords`.
* `transcript_words`: **the scalars are below `r`, and the points are in their slots.**

## Proof strategy
The points have different names (`points_nodup`), so the position of a name in
`ProtocolPlan.points` is the number of its point. `ptsNamed_of` gives the entry of a list at the
name of a point, section by section; it is used for the list of the points' positions in the
calldata.

## Assumptions
None: every fact about the plan follows from `Plan.of I z = .ok p`.

## Not covered
That the four words of a point are a point: the precompiles say it (`msm_points`,
`pairingInputs_takes`).

## References
`Transcript/Names.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Gen (Plan QuotientSizes ProtocolPlan ProofPoint)

variable {p : Plan}

/-! ### Where the messages start -/

/-- The bytes of `n` messages of one kind. -/
theorem width_replicate (n : ℕ) (k : WireSlot) : width (List.replicate n k) = n * widthOf k := by
  simp [width, List.map_replicate, List.sum_replicate]

/-- The bytes of two stretches. -/
theorem width_append (K L : List WireSlot) : width (K ++ L) = width K + width L := by
  simp [width]

/-- Commitment or limb number `i` starts after `i` points. Also true of the number behind the
    last. -/
theorem slotOffset_comms {i : ℕ} (h : i ≤ p.layout.commitmentG1s) :
    slotOffset (planKinds p) i = Midfall.Gen.proofCptr + 128 * i := by
  have e : (planKinds p).take i = List.replicate i .g1 := by
    unfold planKinds
    rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.take_append_of_le_length (by simpa using h), List.take_replicate, Nat.min_eq_left h]
  change Midfall.Gen.proofCptr + width _ = _
  rw [e, width_replicate, show widthOf .g1 = 128 from rfl, Nat.mul_comm]

/-- Evaluation number `j` starts after the commitments, the limbs and `j` scalars. For `j` the
    number of evaluations it is the start of `f_com`. -/
theorem slotOffset_evals {j : ℕ} (h : j ≤ p.layout.numEvals) :
    slotOffset (planKinds p) (p.layout.commitmentG1s + j) =
      Midfall.Gen.proofCptr + 128 * p.layout.commitmentG1s + 32 * j := by
  have e : (planKinds p).take (p.layout.commitmentG1s + j) =
      List.replicate p.layout.commitmentG1s .g1 ++ List.replicate j .fr := by
    unfold planKinds
    rw [List.append_assoc, List.append_assoc, List.append_assoc]
    conv_lhs => rw [← List.length_replicate (n := p.layout.commitmentG1s) (a := WireSlot.g1)]
    rw [List.length_replicate, List.take_append, List.take_of_length_le (by simp),
      List.length_replicate, Nat.add_sub_cancel_left,
      List.take_append_of_le_length (by simpa using h), List.take_replicate, Nat.min_eq_left h]
  change Midfall.Gen.proofCptr + width _ = _
  rw [e, width_append, width_replicate, width_replicate, show widthOf .g1 = 128 from rfl,
    show widthOf .fr = 32 from rfl]
  omega

/-- Evaluation number `j` at `x3` starts after `f_com` and `j` scalars more. For `j` the number of
    point sets it is the start of `pi`. -/
theorem slotOffset_qEvals {j : ℕ} (h : j ≤ p.layout.numPointSets) :
    slotOffset (planKinds p) (p.layout.commitmentG1s + p.layout.numEvals + 1 + j) =
      Midfall.Gen.proofCptr + 128 * p.layout.commitmentG1s + 32 * p.layout.numEvals + 128 +
        32 * j := by
  have hl : (List.replicate p.layout.commitmentG1s WireSlot.g1 ++
      List.replicate p.layout.numEvals WireSlot.fr ++ [WireSlot.g1]).length =
      p.layout.commitmentG1s + p.layout.numEvals + 1 := by simp [Nat.add_assoc]
  have e : (planKinds p).take (p.layout.commitmentG1s + p.layout.numEvals + 1 + j) =
      List.replicate p.layout.commitmentG1s WireSlot.g1 ++
        List.replicate p.layout.numEvals WireSlot.fr ++ [WireSlot.g1] ++
        List.replicate j WireSlot.fr := by
    unfold planKinds
    rw [List.append_assoc (_ ++ [WireSlot.g1]), ← hl, List.take_length_add_append,
      List.take_append_of_le_length (by simpa using h), List.take_replicate, Nat.min_eq_left h]
  change Midfall.Gen.proofCptr + width _ = _
  rw [e, width_append, width_append, width_append, width_replicate, width_replicate,
    width_replicate, show width [.g1] = 128 from rfl, show widthOf .g1 = 128 from rfl,
    show widthOf .fr = 32 from rfl]
  omega

/-- **Each message of kind `.fr`** is an evaluation, or an evaluation at `x3`. -/
theorem fr_index {i : ℕ} (h : (planKinds p)[i]? = some .fr) :
    (∃ j < p.layout.numEvals, i = p.layout.commitmentG1s + j) ∨
    ∃ j < p.layout.numPointSets, i = p.layout.commitmentG1s + p.layout.numEvals + 1 + j := by
  have hi : i < (planKinds p).length := (List.getElem?_eq_some_iff.1 h).1
  simp only [planKinds, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil] at hi
  by_cases h1 : p.layout.commitmentG1s ≤ i ∧ i < p.layout.commitmentG1s + p.layout.numEvals
  · exact .inl ⟨i - p.layout.commitmentG1s, by omega, by omega⟩
  by_cases h2 : p.layout.commitmentG1s + p.layout.numEvals + 1 ≤ i ∧
      i < p.layout.commitmentG1s + p.layout.numEvals + 1 + p.layout.numPointSets
  · exact .inr ⟨i - (p.layout.commitmentG1s + p.layout.numEvals + 1), by omega, by omega⟩
  -- every other message is a point
  exfalso
  have hg : i < p.layout.commitmentG1s ∨ i = p.layout.commitmentG1s + p.layout.numEvals ∨
      i = p.layout.commitmentG1s + p.layout.numEvals + 1 + p.layout.numPointSets := by omega
  unfold planKinds at h
  rcases hg with hg | hg | hg
  · rw [List.append_assoc, List.append_assoc, List.append_assoc,
      List.getElem?_append_left (by simpa using hg), List.getElem?_replicate, ite_eq_left hg] at h
    cases h
  · subst hg
    rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by simp)] at h
    simp at h
  · subst hg
    rw [List.getElem?_append_right (by simp; omega), show ∀ a b : ℕ, a ≤ b → a - b = 0 from
      fun _ _ => Nat.sub_eq_zero_of_le] at h
    · cases h
    · simp; omega

/-! ### The points by name -/

/-- The list of the values of `f` at the numbers below `a`, then at the `b` numbers behind. -/
theorem range_map_add (f : ℕ → ℕ) (a b : ℕ) :
    (List.range a).map f ++ (List.range b).map (fun k => f (a + k)) =
      (List.range (a + b)).map f := by
  simp [List.range_add, List.map_append, Function.comp_def]

/-- An entry of such a list. -/
theorem getD_range_map (f : ℕ → ℕ) {n k : ℕ} (h : k < n) (d : ℕ) :
    ((List.range n).map f).getD k d = f k := by
  simp [List.getD_eq_getElem?_getD, h]

/-- **The byte of the calldata where point number `i` starts**, in the three cases of `ptMsg`. -/
theorem ptCptr_eq (p : Plan) :
    (∀ i < p.layout.commitmentG1s, ptCptr p i = Midfall.Gen.proofCptr + 128 * i) ∧
    ptCptr p p.layout.commitmentG1s = Midfall.Gen.proofCptr + 128 * p.layout.commitmentG1s +
      32 * p.layout.numEvals ∧
    ptCptr p (p.layout.commitmentG1s + 1) = Midfall.Gen.proofCptr + 128 * p.layout.commitmentG1s +
      32 * p.layout.numEvals + 128 + 32 * p.layout.numPointSets := by
  refine ⟨fun i hi => ?_, ?_, ?_⟩
  · rw [ptCptr, ptMsg, ite_eq_left hi, slotOffset_comms (Nat.le_of_lt hi)]
  · rw [ptCptr, ptMsg, ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl,
      slotOffset_evals (Nat.le_refl _)]
  · rw [ptCptr, ptMsg, ite_eq_right (by omega), ite_eq_right (by omega),
      slotOffset_qEvals (Nat.le_refl _)]

/-- **Where the points start in the calldata**, in the order of `ProtocolPlan.points` and section by
    section, as `ptsNamed_of` wants the list. -/
def pointBytes (p : Plan) : List ℕ :=
  let P := p.protocol
  let off k := Midfall.Gen.proofCptr + 128 * k
  let a := P.advicePhases.flatten.length
  let l := P.helpers.length
  let s := P.helpers.sum
  (List.range a).map off ++ (List.range l).map (fun k => off (a + k)) ++
    (List.range P.permSets).map (fun k => off (a + l + k)) ++
    (List.range (s + l)).map (fun k => off (a + l + P.permSets + k)) ++
    (List.range P.trash).map (fun k => off (a + l + P.permSets + (s + l) + k)) ++
    (List.range P.limbs).map (fun k => off (a + l + P.permSets + (s + l) + P.trash + k)) ++
    [off p.layout.commitmentG1s + 32 * p.layout.numEvals,
      off p.layout.commitmentG1s + 32 * p.layout.numEvals + 128 + 32 * p.layout.numPointSets]

/-- Entry `i` of the list is where point `i` starts. -/
theorem pointBytes_getD (hn : p.layout.commitmentG1s = p.protocol.advicePhases.flatten.length +
      p.protocol.helpers.length + p.protocol.permSets + (p.protocol.helpers.sum +
        p.protocol.helpers.length) + p.protocol.trash + p.protocol.limbs) {i : ℕ}
    (hi : i < p.layout.commitmentG1s + 2) : (pointBytes p).getD i 1 = ptCptr p i := by
  obtain ⟨c1, c2, c3⟩ := ptCptr_eq p
  unfold pointBytes
  dsimp only
  simp only [range_map_add (fun k => Midfall.Gen.proofCptr + 128 * k)]
  rw [← hn]
  by_cases h : i < p.layout.commitmentG1s
  · rw [List.getD_append _ _ _ _ (by simpa using h), getD_range_map _ h, c1 i h]
  · rw [List.getD_append_right _ _ _ _ (by simpa using h), List.length_map, List.length_range]
    rcases (by omega : i = p.layout.commitmentG1s ∨ i = p.layout.commitmentG1s + 1) with rfl | rfl
    · rw [Nat.sub_self, c2]; rfl
    · rw [Nat.add_sub_cancel_left, c3]; rfl

/-- Point number `k` of a stretch of copied points: its words, with both places written in another
    way. -/
theorem CdCopied.point {env : ExecEnv} {i o m : ℕ} {σ : Store} (h : CdCopied env i o m σ) (k : ℕ)
    (hk : 4 * k + 4 ≤ m) {a b : ℕ} (ha : a = i + 4 * k) (hb : b = o + 128 * k) :
    ∀ j < 4, σ (.mem "data" (a + j)) = wordFrom env.calldata (b + 32 * j) := by
  intro j hj
  have := h (4 * k + j) (by omega)
  rwa [show i + (4 * k + j) = a + j by omega, show o + 32 * (4 * k + j) = b + 32 * j by omega]
    at this

/-- **From the sections of the memory map to the points by number** (`PtWords`).

    In words: let the points of the plan have different names. If each section of the memory map has
    the words of its stretch of the calldata, then each point of `ProtocolPlan.points` is in its
    slot, word for word as in the calldata. Used by `transcript_words`. -/
theorem ptWords_of_parts {env : ExecEnv} (hp : PhasesFit p) (hnd : p.protocol.points.Nodup)
    {σ : Store} (h1 : TraceWords env p.transcript Midfall.Gen.proofCptr σ)
    (h2 : CdCopied env (p.transcript.dIx p.transcript.quotientBase)
      (Midfall.Gen.proofCptr + 128 * traceCount p.transcript) (4 * p.transcript.numQuotients) σ)
    (h3 : CdCopied env (p.transcript.dIx p.transcript.fComMptr) (Midfall.Gen.proofCptr +
      128 * p.layout.commitmentG1s + 32 * p.layout.numEvals) 4 σ)
    (h4 : CdCopied env (p.transcript.dIx p.transcript.piMptr) (Midfall.Gen.proofCptr +
      128 * p.layout.commitmentG1s + 32 * p.layout.numEvals + 128 + 32 * p.layout.numPointSets)
      4 σ) : PtWords env p σ := by
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := transcript_bases hp
  have hd : ∀ a, p.transcript.dIx a = datIx p a := fun _ => rfl
  have hA := transcript_advices hp
  have hL : p.transcript.numLookups = p.protocol.helpers.length := rfl
  have hZ : p.transcript.numPermutationZs = p.protocol.permSets := rfl
  have hH : p.transcript.totalHelpers = p.protocol.helpers.sum := rfl
  have hT : p.transcript.numTrashcans = p.protocol.trash := rfl
  have hQ : p.transcript.numQuotients = p.protocol.limbs := rfl
  have hn : p.layout.commitmentG1s = p.protocol.advicePhases.flatten.length +
      p.protocol.helpers.length + p.protocol.permSets + (p.protocol.helpers.sum +
        p.protocol.helpers.length) + p.protocol.trash + p.protocol.limbs := by
    rw [List.length_flatten]
    have : p.layout.commitmentG1s = (p.protocol.advicePhases.map List.length).sum +
      p.protocol.helpers.length + p.protocol.permSets + p.protocol.helpers.sum +
      p.protocol.helpers.length + p.protocol.trash + p.protocol.limbs := rfl
    omega
  obtain ⟨c1, c2, c3⟩ := ptCptr_eq p
  obtain ⟨p1, p2, p3, p4, p5⟩ := h1
  unfold traceCount at h2
  rw [hd] at p1 p2 p3 p5 h2
  rw [hd, hd] at p4
  rw [b1] at p2; rw [b2] at p3; rw [b3, b4] at p4; rw [b5] at p5; rw [b6] at h2
  rw [hA] at p1 p2 p3 p4 p5 h2
  have hS : p.transcript.lookupHelpers = p.protocol.helpers := rfl
  simp only [hL, hZ, hH, hT, hQ, hS] at p2 p3 p4 p5 h2
  -- the list of the points' positions, section by section
  have hN := ptsNamed_of p.protocol (g := pointBytes p) rfl (by simp) (by simp) (by simp) (by simp)
    (by simp) (by simp)
  have hpos : ∀ i q, p.protocol.points[i]? = some q →
      ptCptr p i = named p.protocol.points (pointBytes p) q := by
    intro i q hq
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hq
    rw [named, hnd.idxOf_getElem i hi, pointBytes_getD hn (by rwa [points_length] at hi)]
  -- every section is behind `CHALLENGE_MPTR`
  have hb0 : p.layout.challengeMptr ≤ p.layout.commsBase := by
    change _ ≤ p.layout.challengeMptr + 32 * p.layout.userChallenges + 32 * 220 +
      32 * p.layout.numEvals
    omega
  have hb1 : p.layout.commsBase ≤ p.layout.lookupMBase := Nat.le_add_right _ _
  have hb2 : p.layout.lookupMBase ≤ p.layout.permZBase := Nat.le_add_right _ _
  have hb3 : p.layout.permZBase ≤ p.layout.lookupHelperBase := Nat.le_add_right _ _
  have hb4 : p.layout.lookupHelperBase ≤ p.layout.lookupZBase := Nat.le_add_right _ _
  have hb5 : p.layout.lookupZBase ≤ p.layout.trashcanBase := Nat.le_add_right _ _
  have hb6 : p.layout.trashcanBase ≤ p.layout.quotientLimbBase := Nat.le_add_right _ _
  intro i q hq
  rw [hpos i q hq]
  have hm := List.mem_of_getElem? hq
  simp only [ProtocolPlan.points, ProtocolPlan.commitments, List.mem_append, List.mem_map,
    List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with (⟨c, hm, rfl⟩ | ⟨i, hi, rfl⟩) | rfl | rfl
  · rcases hm with (((⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩) | ⟨i, hi, rfl⟩) | h) | ⟨i, hi, rfl⟩
    · have hk := List.idxOf_lt_length_of_mem hi
      exact p1.point _ (by omega) (datIx_point p _ hb0)
        ((hN.advice i hi).trans (getD_range_map _ hk 1))
    · exact p2.point i (by omega) (datIx_point p _ (by omega))
        ((hN.lookupM i hi).trans ((getD_range_map _ hi 1).trans (by dsimp only; omega)))
    · exact p3.point i (by omega) (datIx_point p _ (by omega))
        ((hN.perm i hi).trans ((getD_range_map _ hi 1).trans (by dsimp only; omega)))
    · obtain ⟨i, hi, ⟨j, hj, rfl⟩ | rfl⟩ := mem_lookupComs h
      · rw [Nat.zero_add]
        have hs := take_sum_le p.protocol.helpers i hi
        exact (p4 i hi).1.point j (by omega) ((datIx_point p _ (by omega)).trans (by omega))
          ((hN.helper i hi j hj).trans
            ((getD_range_map _ (by omega) 1).trans (by dsimp only; omega)))
      · rw [Nat.zero_add]
        have hs := take_sum_le p.protocol.helpers i hi
        have ht : (p.protocol.helpers.take (i + 1)).sum = (p.protocol.helpers.take i).sum +
            p.protocol.helpers.getD i 0 := by
          rw [List.take_add_one, List.sum_append, List.getD_eq_getElem?_getD]
          cases p.protocol.helpers[i]? <;> simp
        exact (p4 i hi).2.point 0 (by omega) ((datIx_point p _ (by omega)).trans (by omega))
          ((hN.acc i hi).trans ((getD_range_map _ (by omega) 1).trans (by dsimp only; omega)))
    · exact p5.point i (by omega) (datIx_point p _ (by omega))
        ((hN.trash i hi).trans ((getD_range_map _ hi 1).trans (by dsimp only; omega)))
  · exact h2.point i (by omega) (datIx_point p _ (by omega))
      ((hN.limb i hi).trans ((getD_range_map _ hi 1).trans (by dsimp only; omega)))
  · exact h3.point 0 (by omega) rfl hN.fCom
  · exact h4.point 0 (by omega) rfl hN.pi

/-! ### The theorem -/

variable {I : GenInput} {z : QuotientSizes} {C : Ctx} {env : ExecEnv} {ω : Oracle}

/-- **What the transcript has checked and copied**, for every calldata.

    In words: let the transcript section go on from variables with `r`. Then every public input and
    every scalar of the proof is below `r`, and every point of the proof is in its slot, word for
    word as in the calldata. That the words are a point is not said: the section checks only that
    the coordinates are below the modulus of the base field.

    `hb`: the addresses of the calldata do not overflow (`calldata_bound`). Used by
    `accepted_facts`. -/
theorem transcript_words (hp : Plan.of I z = .ok p)
    (hF : TranscriptHelpers C p.transcript.transcriptMptr)
    (hb : p.layout.instanceCptr + 32 * p.ni < 2 ^ 256) {V V' : Vars} {σ σ' : Store}
    (hr : look V "r" = some rW)
    (h : semL C env ω (toACodeL (transcriptPC p.transcript)) V σ = .next V' σ') :
    (∀ j < p.ni, (wordFrom env.calldata (p.layout.instanceCptr + 32 * j)).toNat < r) ∧
    (∀ i, (planKinds p)[i]? = some .fr →
      (wordFrom env.calldata (slotOffset (planKinds p) i)).toNat < r) ∧
    PtWords env p σ' := by
  have hf := phasesFit_of hp
  have hP := (checked_of_plan hp).protocol
  have hn : p.layout.commitmentG1s = traceCount p.transcript + p.transcript.numQuotients := by
    unfold traceCount
    rw [transcript_advices hf, List.length_flatten]
    have e : p.layout.commitmentG1s = (p.protocol.advicePhases.map List.length).sum +
      p.transcript.numLookups + p.transcript.numPermutationZs + p.transcript.totalHelpers +
      p.transcript.numLookups + p.transcript.numTrashcans + p.transcript.numQuotients := rfl
    omega
  have hI : p.layout.instanceCptr = Midfall.Gen.proofCptr + (128 * (p.layout.commitmentG1s + 2) +
    32 * (p.layout.numEvals + p.layout.numPointSets)) + 32 := rfl
  have e1 : p.transcript.proofCptr = Midfall.Gen.proofCptr := rfl
  have e2 : p.transcript.numEvals = p.layout.numEvals := rfl
  have e3 : p.transcript.numPointSets = p.layout.numPointSets := rfl
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := parse_section hF (shape_of p) (transcript_challenges hf)
    hn hr hb (by omega) h
  rw [e1] at w2 w3 w4 w5 w6 w7
  rw [e2] at w4 w5 w6 w7
  rw [e3] at w6 w7
  refine ⟨w1, fun i hi => ?_, ptWords_of_parts hf (points_nodup (hP ▸ commitments_nodup _ _)) w2 w3
    w5 w7⟩
  rcases fr_index hi with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩
  · rw [slotOffset_evals (Nat.le_of_lt hj)]
    exact w4 j hj
  · rw [slotOffset_qEvals (Nat.le_of_lt hj)]
    exact w6 j hj

end Midfall.Proofs.Algebra.Stages
