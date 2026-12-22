import Midfall.Proofs.Algebra.Stages.TranscriptVLoops

/-!
# Midfall.Proofs.Algebra.Stages.TranscriptVTrace: `parse_trace` follows the typed walk

## Purpose
From the public data to the challenge `y`, the Reference's `parseTrace` follows the typed walk, and
its trace is `traceOf`. Layer: algebra (SPEC §10), part 2, group V1 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `helpers_eq`: the helpers of the plan are those of the chunks.
* `trace_named`: the trace that the loops build is `traceOf`, for all reads that start with the
  values read.
* `parseTrace_follows'`: **`parseTrace` follows the typed walk**, for every prime `q`.

## Proof strategy
The loops one after the other (TranscriptVLoops.lean). Then the points read, as one list, are the
names of `ProtocolPlan.commitments` in order; both lists are cut at the same places.

## Assumptions
The laws of the point codec, and the facts `TraceKey` of the key.

## Not covered
The code of the contract (`Stages/Transcript/`).

## References
Rust `proofs/src/plonk/verifier.rs:70-215`; `Reference/Exec/Verifier.lean` (`parseTrace`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (ProtocolPlan ProofPoint)

/-- The helpers of the plan are those of the chunks. -/
theorem helpers_eq {F : Type} {ls : List (LogupBatchedArgument F)}
    {cs : List (LogupChunkedArgument F)} {d : ℕ}
    (h : List.Forall₂ (fun l c => l.chunkByDegree d = .ok c) ls cs) :
    ls.map (Schedule.helperCount d) = cs.map (·.numChunks) := by
  induction h with
  | nil => rfl
  | cons h _ ih => rw [List.map_cons, List.map_cons, ih]; simp [Schedule.helperCount, h]

section
variable {q : ℕ} [Fact (Nat.Prime q)] {G : Type} [One G]

/-- **The trace by name.** The typed walk up to `y` has read the points `pa` (the phases), `ms` (the
    multiplicities), `zs` (the permutation products), `lk` (the lookups) and `ts` (the trash
    commitments), and the challenges `ch` of the phases. Then for all reads `rd` that start with
    them, the trace that the loops of the Reference build is `traceOf`. -/
theorem trace_named {F : Features} {vk : VerifyingKey (Fr q) G} {P : ProtocolPlan}
    (hk : TraceKey vk F P) {cs : List (LogupChunkedArgument (Fr q))}
    (hhelp : P.helpers = cs.map (·.numChunks)) {pa ms zs lk ts : List G} {a : FirstReads (Fr q) G}
    (hpts : a.pts = pa ++ ms ++ zs ++ lk ++ ts)
    (hpa : pa.length = (vk.cs.phases.map (Schedule.phaseColumns vk.cs)).flatten.length)
    (hms : ms.length = cs.length) (hzs : zs.length = P.permSets)
    (hlk : lk.length = (ProtocolPlan.lookupComs 0 P.helpers).length) (hts : ts.length = P.trash)
    (hch : a.user.length =
      (vk.cs.phases.map (Midfall.Gen.phaseChallenges vk.cs)).flatten.length) :
    a.pts.length = P.commitments.length ∧ ∀ rd, Extends P a rd →
      (ProtocolPlan.lookupComs 0 P.helpers).map (fun c => rd.ptNamed P (.com c)) = lk ∧
      ((List.range P.trash).map (CommitSlot.trash 0)).map (fun c => rd.ptNamed P (.com c)) = ts ∧
      (⟨#[scatterIndexed vk.cs.numAdviceColumns 1
            ((vk.cs.phases.map (Schedule.phaseColumns vk.cs)).flatten.zip pa)],
        #[((List.zipWith (fun m c => ((⟨m⟩, c) : Logup.CommittedMultiplicities G ×
            LogupChunkedArgument (Fr q))) ms cs).mapIdx fun l e =>
          { multiplicities := e.1.multiplicities
            helperPolys := ((List.range e.2.numChunks).map fun j =>
              rd.ptNamed P (.com (.lookupHelper 0 l j))).toArray
            accumulator := rd.ptNamed P (.com (.lookupAcc 0 l)) }).toArray],
        #[((List.range P.trash).map fun i => ⟨rd.ptNamed P (.com (.trash 0 i))⟩).toArray],
        #[⟨zs.toArray⟩],
        scatterIndexed vk.cs.numChallenges 0
          ((vk.cs.phases.map (Midfall.Gen.phaseChallenges vk.cs)).flatten.zip a.user),
        a.beta, a.gamma, a.theta, a.trash, a.y⟩ : VerifierTrace (Fr q) G) = traceOf P vk rd := by
  have hP : P = ProtocolPlan.ofKey vk F := hk.plan
  have hadv : P.advicePhases = vk.cs.phases.map (Schedule.phaseColumns vk.cs) := by rw [hP]; rfl
  have hchs : P.challengePhases = vk.cs.phases.map (Midfall.Gen.phaseChallenges vk.cs) := by
    rw [hP]; rfl
  have hcoms : P.commitments =
      (vk.cs.phases.map (Schedule.phaseColumns vk.cs)).flatten.map (CommitSlot.advice 0) ++
      (List.range P.helpers.length).map (CommitSlot.lookupM 0) ++
      (List.range P.permSets).map (CommitSlot.permProduct 0) ++
      ProtocolPlan.lookupComs 0 P.helpers ++ (List.range P.trash).map (CommitSlot.trash 0) := by
    rw [← hadv]; rfl
  have hl1 : ms.length = P.helpers.length := by rw [hms, hhelp, List.length_map]
  have hlen : a.pts.length = P.commitments.length := by
    simp [hpts, hcoms, hpa, hl1, hzs, hlk, hts, Function.comp_def]
  refine ⟨hlen, fun rd hrd => ?_⟩
  have hnd : P.points.Nodup := points_nodup (hP ▸ commitments_nodup vk F)
  -- cut the names and the points at the same places
  have hall := prefix_named hnd hrd.length hrd.pts (ns := P.commitments.map .com)
    ⟨_, (List.append_assoc _ _ _).symm⟩ (by rw [hlen, List.length_map])
  rw [List.map_map, hcoms, hpts] at hall
  simp only [List.map_append] at hall
  obtain ⟨hall, nt⟩ := List.append_inj hall
    (by simp [hpa, hl1, hzs, hlk, Function.comp_def])
  obtain ⟨hall, nl⟩ := List.append_inj hall (by simp [hpa, hl1, hzs, Function.comp_def])
  obtain ⟨hall, nz⟩ := List.append_inj hall (by simp [hpa, hl1, Function.comp_def])
  obtain ⟨na, nm⟩ := List.append_inj hall (by simp [hpa, Function.comp_def])
  have nc := user_named (rd := rd) (P := P) (by rw [hchs]; exact challenges_nodup vk.cs)
    (by rw [hrd.user, hchs]; exact hch)
  have hn := hrd.named
  simp only [List.cons.injEq, and_true] at hn
  obtain ⟨n1, n2, n3, n4, n5⟩ := hn
  rw [hrd.user, hchs] at nc
  rw [List.map_map] at na
  refine ⟨nl, nt, ?_⟩
  unfold traceOf
  rw [scatter_named 1 _ na fun i hi => mem_advice vk.cs hk.adviceSize hi,
    scatter_named 0 _ nc fun i hi => mem_challenges vk.cs hk.challengeSize hk.challenges hi]
  refine (VerifierTrace.mk.injEq ..).mpr
    ⟨rfl, ?_, rfl, ?_, rfl, n2.symm, n3.symm, n1.symm, n4.symm, n5.symm⟩
  · refine congrArg (fun l => #[List.toArray l])
      (List.ext_getElem (by simp [hhelp, hms]) fun i h1 h2 => ?_)
    simp only [List.length_mapIdx, List.length_zipWith] at h1
    have h3 : i < ms.length := by omega
    have hm : rd.ptNamed P (.com (.lookupM 0 i)) = ms[i] := by
      rw [← List.getElem_of_eq nm (by simpa [hl1] using h3)]
      simp
    simp [lookupComsOf, hhelp, hm]
  · simp only [permComsOf, ← nz, List.map_map]
    rfl

end

section
variable {q : ℕ} [Fact (Nat.Prime q)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ q] [PrimeOrderWith G₂ q] [PrimeOrderWith Gₜ q]
  [Module (ZMod q) (Additive G₁)] [Module (ZMod q) (Additive G₂)]
  [Module (ZMod q) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv q G₁ G₂ Gₜ} {H : Halo2.Hash}

/-- **`parseTrace` follows the typed walk up to `y`**, for a prime `q` that need not be that of the
    circuit. -/
theorem parseTrace_follows' (hc : G1CodecLaws E.g1) {F : Features}
    {vk : VerifyingKey (Fr q) G₁} {P : ProtocolPlan} (hk : TraceKey vk F P) (inst : Array (Fr q)) :
    Follows E H (fun tr (a : FirstReads (Fr q) G₁) =>
        a.pts.length = P.commitments.length ∧
        a.user.length = P.challengePhases.flatten.length ∧
        ∀ rd, Extends P a rd → tr = traceOf P vk rd)
      (parseTrace E.g1 F vk solCommitted (solInstances inst))
      (do headT E.g1 vk.transcriptRepr inst; traceT E.g1 H P) := by
  have h1 : List.range 1 = [0] := rfl
  have h2 : (solCommitted : Array (Array G₁)) = #[#[1]] := by simp [solCommitted]
  unfold parseTrace
  rw [solInstances_eq, h2, ite_eq_left hk.committed]
  dsimp only
  rw [ite_eq_right (by simp), ite_eq_right (by simp), ite_eq_right (by simp [hk.columns])]
  simp only [List.size_toArray, List.length_singleton, h1, List.forIn_cons, List.forIn_nil,
    bind_assoc, pure_bind, List.foldlM_cons, List.foldlM_nil, List.forIn_toArray]
  have hP : P = ProtocolPlan.ofKey vk F := hk.plan
  have hadv : P.advicePhases = vk.cs.phases.map (Schedule.phaseColumns vk.cs) := by rw [hP]; rfl
  have hch : P.challengePhases = vk.cs.phases.map (Midfall.Gen.phaseChallenges vk.cs) := by
    rw [hP]; rfl
  -- the public data
  unfold headT traceT
  simp only [bind_assoc]
  refine Follows.bind (R := fun _ _ => True) (Follows.common hashableFr _) fun _ _ _ => ?_
  refine Follows.bind (R := fun _ _ => True) (Follows.common (hashableG1 E.g1) _) fun _ _ _ => ?_
  refine Follows.bind (R := fun _ _ => True) (Follows.common hashableFr _) fun _ _ _ => ?_
  rw [← Array.forIn_toList]
  refine Follows.bind (absorb_follows _) fun _ _ _ => ?_
  -- the user phases
  rw [hadv, hch]
  refine Follows.bind (phases_follow hc vk.cs hk.challengeSize vk.cs.phases [] [])
    fun st ph hph => ?_
  obtain ⟨hph1, hph2, rfl⟩ := hph
  dsimp only
  rw [List.foldlM_cons, pure_bind, List.foldlM_nil, pure_bind]
  refine Follows.bind Follows.squeeze fun theta _ h => ?_
  subst h
  -- the multiplicities
  obtain ⟨cs, hcs⟩ : ∃ cs, List.Forall₂ (fun l c => l.chunkByDegree vk.csDegree = .ok c)
      vk.cs.lookups.toList cs := exists_forall₂ _ hk.chunks
  have hhelp : P.helpers = cs.map (·.numChunks) := by rw [hP]; exact helpers_eq hcs
  have hlen : P.helpers.length = cs.length := by rw [hhelp, List.length_map]
  rw [hlen]
  refine Follows.bind (multiplicities_follow hc _ hcs _) fun _ ms hms => ?_
  obtain ⟨hms, rfl⟩ := hms
  refine Follows.bind Follows.squeeze fun beta _ h => ?_
  subst h
  refine Follows.bind Follows.squeeze fun gamma _ h => ?_
  subst h
  -- the permutation products
  have hsets : P.permSets = Schedule.permSets vk := by rw [hP]; rfl
  rw [hsets]
  refine Follows.bind (products_follow hc vk hk.degree) fun _ zs hzs => ?_
  obtain ⟨hzs, rfl⟩ := hzs
  -- the lookups
  generalize hes : List.zipWith (fun m c => ((⟨m⟩, c) :
    Logup.CommittedMultiplicities G₁ × LogupChunkedArgument (Fr q))) ms cs = es
  have hhelp' : P.helpers = es.map fun e => e.2.numChunks := by
    rw [hhelp, ← hes]
    exact List.ext_getElem (by simp [hms]) fun i _ _ => by simp
  rw [lookupsT_eq E.g1 P.helpers 0, Array.empty_append, hhelp']
  refine Follows.bind (lookups_follow (K := fun _ => True) hc es) fun ls lk hlk => ?_
  obtain ⟨hlk, hls⟩ := hlk
  refine Follows.bind Follows.squeeze fun trash _ h => ?_
  subst h
  -- the trash arguments
  have htr : P.trash = ((List.range vk.cs.trashcans.toList.length).map
    (CommitSlot.trash 0)).length := by rw [hP]; simp [ProtocolPlan.ofKey]
  rw [htr]
  refine Follows.bind (trash_follow (K := fun _ => True) hc vk.cs.trashcans.toList)
    fun tcs ts hts => ?_
  obtain ⟨hts, htcs⟩ := hts
  refine Follows.bind Follows.squeeze fun y _ h => Follows.pure ?_
  subst h
  -- everything by name
  rw [← hhelp'] at hlk hls
  rw [← htr] at hts
  obtain ⟨h1, h2⟩ := trace_named hk hhelp rfl hph1 hms (hzs.trans hsets.symm) hlk hts
    (a := ⟨ph.1 ++ ms ++ zs ++ lk ++ ts, ph.2, theta, beta, gamma, trash, y, 0, []⟩) hph2
  refine ⟨h1, hph2, fun rd hrd => ?_⟩
  obtain ⟨h3, h4, h5⟩ := h2 rd hrd
  rw [← h5, hls _ trivial h3, htcs (fun c => rd.ptNamed P (.com c)) trivial
    (by rw [← h4, htr]; simp), hes, htr, List.length_map, List.length_range]
  rfl

end

end Midfall.Proofs.Algebra.Stages
