import Midfall.Proofs.Algebra.Stages.TranscriptVTotal

/-!
# Midfall.Proofs.Algebra.Stages.TranscriptV: the Reference's first half is the typed one

## Purpose
The result of group V1 (docs/STAGES.md): the typed transcript and the first half of the Reference
verifier read the same messages and draw the same challenges. Layer: algebra (SPEC §10), part 2.

## Main definitions
None.

## Main statements
* `parseTrace_follows`, `readAlgebra_follows`, `first_follows`: the Reference follows the typed
  walk.
* `opening_ofParts`, `openT_qEvals`, `transcriptT_parts`, `same_start`: the two halves of the walk.
* `transcript_total`: the typed transcript has a value on messages of the scheduled kinds.
* `run_ok`: then the Reference's first half succeeds.
* `mirror`: **and both have the same values** (`FirstHalf`).

## Proof strategy
`first_follows` composes the two parts of the Reference's first half. The three fields follow from
it: the walk is cut into its halves, and `f_com` and `pi` are the last two points of the plan.

## Assumptions
The laws of the point codec, the facts `TraceKey` (`traceKey_of`, TranscriptVKey.lean), and fewer
than `2^31` public inputs.

## Not covered
The code of the contract (`Stages/Transcript/`). That the plan's kinds are the schedule, hypothesis
`hsch` of `transcript_total`: `planKinds_eq_schedule` (`Stages/Entry/Kinds.lean`).

## References
Rust `proofs/src/plonk/verifier.rs:70-439`; docs/STAGES.md §4.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (Plan ProtocolPlan)

section V1
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv r G₁ G₂ Gₜ} {H : Halo2.Hash} {F : Features} {p : Plan}
  {vk : VerifyingKey (Fr r) G₁}

/-- **`parse_trace` follows the typed walk up to `y`.**

    In words: from the same state, whenever the typed walk (public data, then `traceT`) has a
    result, `parseTrace` succeeds, and its trace is the one made by name (`traceOf`) from any reads
    that start with the typed ones; the states agree again. -/
theorem parseTrace_follows (hc : G1CodecLaws E.g1) (hk : TraceKey vk F p.protocol)
    (inst : Array (Fr r)) :
    Follows E H (fun tr (a : FirstReads (Fr r) G₁) =>
        a.pts.length = p.protocol.commitments.length ∧
        a.user.length = p.protocol.challengePhases.flatten.length ∧
        ∀ rd, Extends p.protocol a rd → tr = traceOf p.protocol vk rd)
      (parseTrace E.g1 F vk solCommitted (solInstances inst))
      (do headT E.g1 vk.transcriptRepr inst; traceT E.g1 H p.protocol) :=
  parseTrace_follows' hc hk inst

/-- **`readAlgebra` follows the typed walk from the limbs on.**

    In words: given the trace of the reads `a`, whenever `algebraT` has a result `b`, `readAlgebra`
    succeeds and its record is the one made by name (`algebraOf`) from any reads that start with `b`
    and have its evaluations; the states agree again.

    `hni`: with `2^31` public inputs or more the port of Rust panics on a key with a query of the
    public column (`plonk/verifier.rs:345-370`: the count is cast to `i32`, the window is empty). -/
theorem readAlgebra_follows (hc : G1CodecLaws E.g1) (hk : TraceKey vk F p.protocol)
    (inst : Array (Fr r)) (hni : inst.size < 2 ^ 31) (tr : VerifierTrace (Fr r) G₁)
    (a : FirstReads (Fr r) G₁) (ha : a.pts.length = p.protocol.commitments.length)
    (htr : ∀ rd, Extends p.protocol a rd → tr = traceOf p.protocol vk rd) :
    Follows E H (fun alg (b : FirstReads (Fr r) G₁) =>
        b.pts.length + 2 = p.protocol.points.length ∧ b.evals.length = p.protocol.evals.length ∧
        ∀ o : OpenReads (Fr r) G₁, Extends p.protocol a (.ofParts b o) ∧
          alg = algebraOf p.protocol vk inst (.ofParts b o))
      (Verifier.readAlgebra (p := r) E.g1 F vk tr.permutations tr.lookups tr.trashcans 1 1
        (solInstances inst))
      (algebraT E.g1 H p.protocol a) :=
  readAlgebra_follows' (by decide) hc hk inst hni tr a ha htr

/-- **The Reference's first half follows the typed first half.** Whatever the opening
    argument then reads, the trace and the record are those of the typed reads. -/
theorem first_follows (hc : G1CodecLaws E.g1) (hk : TraceKey vk F p.protocol)
    (inst : Array (Fr r)) (hni : inst.size < 2 ^ 31) :
    Follows E H (fun v (b : FirstReads (Fr r) G₁) =>
        b.pts.length + 2 = p.protocol.points.length ∧ b.evals.length = p.protocol.evals.length ∧
        b.user.length = p.protocol.challengePhases.flatten.length ∧
        ∀ o : OpenReads (Fr r) G₁, v = (traceOf p.protocol vk (.ofParts b o),
          algebraOf p.protocol vk inst (.ofParts b o)))
      (prepareUpToAlgebra E.g1 F vk solCommitted (solInstances inst))
      (firstT E.g1 H p.protocol vk.transcriptRepr inst) := by
  unfold prepareUpToAlgebra firstT bodyT
  rw [← bind_assoc]
  refine Follows.bind (parseTrace_follows hc hk inst) fun tr a ⟨h1, h2, h3⟩ => ?_
  rw [ite_eq_left hk.committed]
  dsimp only
  have h4 : (solCommitted : Array (Array G₁)).isEmpty = false := by simp [solCommitted]
  have h5 : ((solCommitted : Array (Array G₁))[0]?.map fun r => r.size).getD 0 = 1 := by
    simp [solCommitted]
  have h6 : (solInstances inst).size = 1 := by simp [solInstances]
  rw [h4, h5, h6, ite_eq_right Bool.false_ne_true, ← bind_pure (algebraT _ _ _ _)]
  refine Follows.bind (readAlgebra_follows hc hk inst hni tr a h1 h3) fun alg b ⟨h7, h8, h9⟩ =>
    Follows.pure ⟨h7, h8, ?_, fun o => ?_⟩
  · have h := (h9 ⟨0, 0, 1, 0, [], 0, 1⟩).1.user
    rw [← h2, ← h]
    rfl
  · obtain ⟨h10, h11⟩ := h9 o
    rw [h11, h3 _ h10]

/-- **`f_com` and `pi` by name.** They are the last two points of the plan, so the
    part of the reads that `Reads.opening` takes by name is what the walk of the opening argument
    read. Test: TranscriptStage (`x1, x2, f_com, …`). -/
theorem opening_ofParts {G : Type} [One G] (P : ProtocolPlan) (a : FirstReads (Fr r) G)
    (b : OpenReads (Fr r) G) (h : a.pts.length + 2 = P.points.length) :
    (Reads.ofParts a b).opening P = b := by
  have hl : P.points = (P.commitments.map .com ++ (List.range P.limbs).map .limb) ++
      [.fCom, .pi] := rfl
  have hn : a.pts.length =
      (P.commitments.map Midfall.Gen.ProofPoint.com ++
        (List.range P.limbs).map Midfall.Gen.ProofPoint.limb).length := by
    rw [hl, List.length_append] at h
    exact Nat.add_right_cancel h
  have hf : P.points.idxOf .fCom = a.pts.length := by
    rw [hl, List.idxOf_append_of_notMem (by simp), hn]
    rfl
  have hp : P.points.idxOf .pi = a.pts.length + 1 := by
    rw [hl, List.idxOf_append_of_notMem (by simp), hn]
    rfl
  simp [Reads.opening, Reads.ptNamed, Reads.ofParts, hf, hp, List.getD_eq_getElem?_getD]

/-- The walk of the opening argument reads `n` evaluations. -/
theorem openT_qEvals {G : Type} {g1 : G1Codec G} {trunc : Bool} {n : ℕ} {s s' : Sponge (Fr r) G}
    {b : OpenReads (Fr r) G} (h : (openT g1 H trunc n).run s = some (b, s')) :
    b.qEvals.length = n := by
  unfold openT at h
  simp only [StateT.run_bind, Option.bind_eq_bind, Option.bind_eq_some_iff, StateT.run_pure] at h
  obtain ⟨_, _, _, _, _, _, _, _, ⟨qs, _⟩, hq, _, _, _, _, h⟩ := h
  cases h
  exact timesT_length _ n _ _ qs hq

/-- A value of `transcriptT`, cut into the two halves of the walk. -/
theorem transcriptT_parts {G : Type} [One G] {g1 : G1Codec G} {digest : Fr r}
    {inst : Array (Fr r)} {ms : List (Msg (Fr r) G)} {rd : Reads (Fr r) G}
    (h : transcriptT g1 H p digest inst ms = some rd) :
    ∃ a b s₁ s₂, (firstT g1 H p.protocol digest inst).run ⟨Bytes.empty, ms⟩ = some (a, s₁) ∧
      (openT g1 H p.input.render.truncatedChallenges p.sets.length).run s₁ = some (b, s₂) ∧
      s₂.rest = [] ∧ rd = .ofParts a b := by
  unfold transcriptT at h
  obtain ⟨⟨a, s₁⟩, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨b, s₂⟩, hb, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at hb h
  split at h
  · rename_i hr
    cases h
    exact ⟨a, b, s₁, s₂, ha, hb, by simpa using hr, rfl⟩
  · cases h

/-- The Reference's starting state is the typed one. -/
theorem same_start (E : VerifierEnv r G₁ G₂ Gₜ) (H : Halo2.Hash) (ms : List (Msg (Fr r) G₁)) :
    SameSponge E H (Transcript.initWithHash H (msgsWire E ms)) ⟨Bytes.empty, ms⟩ :=
  ⟨rfl, rfl, Bytes.empty, (ByteArray.empty_append (b := msgsWire E ms)).symm, rfl⟩

omit [Module (ZMod r) (Additive G₁)] in
/-- **The typed transcript has a value** on messages of the scheduled kinds: the field
    `transcript_total` of `StageAgrees`.

    `hsch` is `planKinds_eq_schedule` (`Stages/Entry/Kinds.lean`) for `I.vk`, with
    `schedule I.vk F = schedule vk F` (`schedule_mapG`).
    Its key facts are `counts` and `PlanError.pointSetsFixed`: the number of point sets in the plan
    is the one of the schedule. No condition on the public inputs, on the codec or on `E`. -/
theorem transcript_total (g1 : G1Codec G₁) (hfit : PhasesFit p) (digest : Fr r)
    (inst : Array (Fr r)) (ms : List (Msg (Fr r) G₁)) (hsch : planKinds p = schedule vk F)
    (hms : ms.map Msg.slot = schedule vk F) :
    ∃ rd, transcriptT g1 H p digest inst ms = some rd :=
  transcriptT_some hfit digest inst ms (hms.trans hsch.symm)

/-- **The Reference's first half succeeds** whenever the typed transcript has a value: the field
    `run_ok` of `StageAgrees`.

    It fails in no other way: every panic and every error of the first half is excluded by a field
    of `TraceKey` or by `hni`. No exclusion (A1, A2, A3) enters. -/
theorem run_ok (hc : G1CodecLaws E.g1) (hk : TraceKey vk F p.protocol) (inst : Array (Fr r))
    (hni : inst.size < 2 ^ 31) (ms : List (Msg (Fr r) G₁)) (rd : Reads (Fr r) G₁)
    (hrd : transcriptT E.g1 H p vk.transcriptRepr inst ms = some rd) :
    ∃ v, runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok v := by
  obtain ⟨a, b, s₁, s₂, ha, -, -, -⟩ := transcriptT_parts hrd
  obtain ⟨v, t', hv, -, -⟩ := first_follows hc hk inst hni _ _ a s₁ (same_start E H ms) ha
  exact ⟨(v, t'), hv⟩

/-- **The two first halves have the same values** (`FirstHalf`): the field `mirror` of
    `StageAgrees`.

    `htr`: the plan and the Reference cut challenges alike; by definition of `Features.of`.
    No exclusion enters. Proved from `first_follows`, `opening_ofParts` and `openT_qEvals`. -/
theorem mirror (hc : G1CodecLaws E.g1) (hk : TraceKey vk F p.protocol) (inst : Array (Fr r))
    (hni : inst.size < 2 ^ 31) (htr : F.truncatedChallenges = p.input.render.truncatedChallenges)
    (ms : List (Msg (Fr r) G₁)) (rd : Reads (Fr r) G₁) (tr : VerifierTrace (Fr r) G₁)
    (alg : Verifier.AlgebraRead (Fr r) G₁) (t₁ : Transcript)
    (hrd : transcriptT E.g1 H p vk.transcriptRepr inst ms = some rd)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁)) :
    FirstHalf E H F p vk inst rd tr alg t₁ := by
  obtain ⟨a, b, s₁, s₂, ha, hb, hr, rfl⟩ := transcriptT_parts hrd
  obtain ⟨v, t', hv, ⟨hp, he, hu, hR⟩, hs⟩ :=
    first_follows hc hk inst hni _ _ a s₁ (same_start E H ms) ha
  have h : (Except.ok (v, t') : Except Fault _) = .ok ((tr, alg), t₁) := hv.symm.trans hrun
  cases h
  have hRb := hR b
  cases hRb
  exact
    { trace := rfl
      algebra := rfl
      ptsLength := by simpa [Reads.ofParts] using hp
      evalsLength := he
      userLength := hu
      qEvalsLength := openT_qEvals hb
      resume := ⟨s₁, s₂, hs, by rw [htr, opening_ofParts p.protocol a b hp]; exact hb, hr⟩ }

end V1

end Midfall.Proofs.Algebra.Stages
