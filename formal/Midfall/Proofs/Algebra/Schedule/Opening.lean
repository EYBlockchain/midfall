import Midfall.Proofs.Algebra.Schedule.PointSets
import Midfall.Proofs.ZeroSafe.Ties

/-!
# Midfall.Proofs.Algebra.Schedule.Opening: what the second half of the verifier reads

## Purpose
The second half of the run computes the linearization and the opening queries, which reads
nothing, and checks the multi-open proof (`multiPrepare`), which reads one point, one scalar per
point set and one point. This file proves it and joins it with the first half (`Walk.lean`):
the kinds of all messages of a successful run. Algebra layer (docs/SPEC.md §3).

## Main definitions
None.

## Main statements
* `buildQ_size`: the multi-open keeps the number of point sets when it reorders them.
* `reads_multiPrepare`: the kinds read by the multi-open, with the dummy queries off.
* `reads_secondHalfVia`: the kinds read by `prepareFromAlgebraVia`, and that the number of point
  sets is `pointSetsAt vk F x`.
* `run_readsVia`: **the walk through the whole verifier**, whatever way the partial products of a
  lookup are computed (`Midfall/Reference/ZeroSafe.lean`). A successful run has read
  `commitReads ++ evalReads ++ openReads n`, where `n` is the number of point sets at its
  challenge. `run_reads`: the same for the Rust verifier.

## Proof strategy
The calculus of `Reads.lean`, as in `Walk.lean`. Two steps are not instances of its rules. The
second half runs the multi-open as a separate computation to replace its fault; its success is the
success of the inner run (`reads_rerun`). And the number of scalars is the size of a vector that
`buildQ` computed, which is the number of point sets because its loop only replaces entries.

## Assumptions
The dummy queries are off (`dummyQueries = false`). With them on, the verifier reads extra
evaluations before the opening point; the contract's shape has them off (docs/SPEC.md §2.3).

## References
docs/SPEC.md §2.3; Rust: `proofs/src/plonk/verifier.rs:475-651`,
`proofs/src/poly/kzg/mod.rs:321-574`.
-/

set_option autoImplicit false

namespace Midfall.Reference.Schedule

open Midfall Midfall.Halo2 Midfall.Lowering
open Midfall.Proofs (bind_ok sortById_perm)
open Midfall.Proofs.ZeroSafe (prepareVia_rust)

/-! ### The number of sets survives the reordering -/

/-- Reading an array at all of its indices, in some order, gives as many elements. -/
theorem filterMap_index_length {α : Type} (xs : Array α) {l : List Nat}
    (h : ∀ i ∈ l, i < xs.size) : (l.filterMap fun i => xs[i]?).length = l.length := by
  induction l with
  | nil => rfl
  | cons i l ih =>
      rw [List.filterMap_cons, Array.getElem?_eq_getElem (h i List.mem_cons_self)]
      simp [ih fun j hj => h j (List.mem_cons_of_mem i hj)]

/-- A property that every step of a fold in the error monad keeps holds at its end. -/
theorem foldlM_keeps {α β : Type} {f : β → α → Except Fault β} {I : β → Prop} (l : List α)
    (hf : ∀ b x b', I b → f b x = .ok b' → I b') :
    ∀ {b b' : β}, I b → l.foldlM f b = .ok b' → I b' := by
  induction l with
  | nil => intro b b' h hr; rw [List.foldlM_nil] at hr; cases hr; exact h
  | cons a l ih =>
      intro b b' h hr
      rw [List.foldlM_cons] at hr
      obtain ⟨b₁, h₁, hr⟩ := bind_ok hr
      exact ih (hf b a b₁ h h₁) hr

/-- A successful map in the error monad has one result per element. -/
theorem mapM_length {α β : Type} {f : α → Except Fault β} {l : List α} {bs : List β}
    (h : l.mapM f = .ok bs) : bs.length = l.length := by
  have := congrArg List.length
    (mapM_map (g := fun _ => ()) (h := fun _ => ()) h fun _ _ _ _ => rfl)
  simpa using this

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The multi-open has one combined evaluation vector per point set** (`kzg/mod.rs:373-424`). -/
theorem buildQ_size {F : Features} {fc : FieldConsts (Fr p)} {x1 : Fr p}
    {cm : Array (CD (Fr p) G₁)} {pointSets : Array (Array (Fr p))}
    {r : Array (MSMKZG (Fr p) G₁) × Array (Array (Fr p)) × Array (Array (Fr p))}
    (h : MultiPrepare.buildQ (G₂ := G₂) (Gₜ := Gₜ) F fc x1 cm pointSets = .ok r) :
    r.2.1.size = pointSets.size := by
  -- The loop keeps the size of the evaluation vectors, the inner products are one per entry, and
  -- the reordering reads every index once.
  unfold MultiPrepare.buildQ at h
  obtain ⟨⟨qc, qe⟩, hfold, h⟩ := bind_ok h
  have hqe : qe.size = pointSets.size := by
    refine foldlM_keeps (I := fun st => st.2.size = pointSets.size) _ ?_ ?_ hfold
    · intro b cd b' hb hr
      obtain ⟨terms, -, hr⟩ := bind_ok hr
      dsimp only at hr
      split at hr
      · cases hr
        show (arraySetD _ _ _).size = _
        unfold arraySetD
        split <;> simpa using hb
      · cases hr
    · simp [arrayReplicate]
  dsimp only at h
  split at h
  · obtain ⟨qe', hmap, h⟩ := bind_ok h
    cases h
    have hl : qe'.length = pointSets.size := by
      rw [mapM_length hmap, Array.length_toList, hqe]
    show (List.filterMap _ _).toArray.size = _
    rw [List.size_toArray, filterMap_index_length _ fun i hi => ?_]
    · rw [(sortById_perm _ _).length_eq, List.length_range]
    · have := (sortById_perm _ _).mem_iff.mp hi
      rw [List.mem_range] at this
      simpa [hl] using this
  · cases h

/-! ### The multi-open -/

/-- **The multi-open reads one point, one scalar per point set, and one point.** The number `n` of
    point sets is that of the grouping of the given queries, and it exists when the run succeeds.

    * Hypothesis: the dummy queries are off.
    * `hn` names the number of sets; the conclusion returns a grouping, so `hn` is not vacuous. -/
theorem reads_multiPrepare (c : G1Codec G₁) (fc : FieldConsts (Fr p)) (F : Features)
    (qs : Array (VerifierQuery (Fr p) G₁)) (n : Nat)
    (hn : ∀ r, constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .ok r →
      r.2.size = n) :
    Reads (multiPrepare (G₂ := G₂) (Gₜ := Gₜ) c fc F false qs) (openReads n) fun _ =>
      ∃ r, constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .ok r := by
  unfold multiPrepare
  -- (1) the first phase reads nothing and fixes the number of evaluation vectors
  refine Reads.bind₀ (Q₁ := fun a => a.qEvalSets.size = n ∧
    ∃ r, constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .ok r) ?_ ?_
  · unfold phaseA
    refine Reads.bind₀ (Q₁ := fun q => q = qs) (Reads.pure rfl) fun q hq => ?_
    subst hq
    refine Reads.squeeze.bind₀ fun x1 _ => Reads.squeeze.bind₀ fun x2 _ => ?_
    refine Reads.bind₀ (Reads.lift (Q := fun r =>
      constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) q = .ok r) fun _ h => h)
      fun r hr => ?_
    refine Reads.bind₀ (Reads.lift (Q := fun s : Array (MSMKZG (Fr p) G₁) ×
      Array (Array (Fr p)) × Array (Array (Fr p)) => s.2.1.size = r.2.size)
      fun _ h => buildQ_size h) fun s hs => ?_
    exact Reads.pure ⟨hs.trans (hn r hr), r, hr⟩
  -- (2) the second phase reads the point and the scalars, the third the last point
  · rintro a ⟨ha, hr⟩
    unfold openReads
    refine Reads.bind (Q₁ := fun _ => True) ?_ fun b _ => ?_
    · unfold phaseB
      refine (Reads.g1 c).bind fun _ _ => Reads.squeeze.bind₀ fun _ _ => ?_
      refine Reads.bindEnd (Q₁ := fun _ => True) ?_ fun ev _ => ?_
      · refine (Reads.mapM (R := fun _ _ => True) _ fun _ _ => Reads.fr).imp ?_ fun _ _ => trivial
        rw [flatMap_const, List.length_range, ha]
      · exact Reads.bind₀ (Reads.lift (Q := fun _ => True) fun _ _ => trivial) fun _ _ =>
          Reads.pure trivial
    · refine Reads.bindEnd (Q₁ := fun _ => True) ?_ fun _ _ => Reads.pure hr
      unfold phaseC
      refine Reads.squeeze.bind₀ fun _ _ => ?_
      refine Reads.bind₀ (Reads.lift (Q := fun _ => True) fun _ _ => trivial) fun _ _ => ?_
      refine Reads.bind₀ (Reads.lift (Q := fun _ => True) fun _ _ => trivial) fun _ _ => ?_
      exact (Reads.g1 c).bindEnd fun _ _ => Reads.pure trivial

/-! ### The second half -/

/-- Running a computation from the current transcript and replacing its fault reads what the
    computation reads: this is how `prepare` calls the multi-open (`plonk/verifier.rs:649-651`). -/
theorem reads_rerun {α : Type} {m : TranscriptM α} {K : List WireSlot} {Q : α → Prop}
    (h : Reads m K Q) :
    Reads (do
      let t ← StateT.get
      match m.run t with
      | .ok (guard, t2) =>
          StateT.set t2
          pure guard
      | .error (Fault.panic site) => throw (Fault.panic site)
      | .error (Fault.error _) => throw (Fault.error Error.opening)) K Q := by
  -- The outer run is the inner one with its fault replaced (`hrun`). So the outer one succeeds
  -- exactly when the inner one does, with the same result, also over another proof.
  have hrun : ∀ t, StateT.run (do
      let t ← StateT.get
      match m.run t with
      | .ok (guard, t2) =>
          StateT.set t2
          pure guard
      | .error (Fault.panic site) => throw (Fault.panic site)
      | .error (Fault.error _) => throw (Fault.error Error.opening) : TranscriptM α) t =
      (match m.run t with
      | .ok (guard, t2) => (.ok (guard, t2) : Except Fault (α × Transcript))
      | .error (Fault.panic site) => .error (Fault.panic site)
      | .error (Fault.error _) => .error (Fault.error Error.opening)) := by
    intro t
    show (match m.run t with
      | .ok (guard, t2) => (do StateT.set t2; pure guard : TranscriptM α)
      | .error (Fault.panic site) => throw (Fault.panic site)
      | .error (Fault.error _) => throw (Fault.error Error.opening)) t = _
    cases m.run t with
    | ok q => rfl
    | error e => cases e <;> rfl
  intro t t' a hr
  rw [hrun] at hr
  have hm : m.run t = .ok (a, t') := by
    cases hm : m.run t with
    | ok q => rw [hm] at hr; exact hr
    | error e => rw [hm] at hr; cases e <;> cases hr
  obtain ⟨hb, recs, hl, hrec, hq, hrep⟩ := h t t' a hm
  exact ⟨hb, recs, hl, hrec, hq, fun c hc => by rw [hrun, hrep c hc]⟩

/-- **The second half of the verifier** reads the opening proof, with one scalar for each point
    set that the key's queries have at the challenge of the run, whatever way the partial products
    of a lookup are computed (`chunkPartials`): that computation reads nothing.

    * Hypotheses: the trace and the evaluations have the key's sizes, which the first half gives
      (`reads_firstHalf`).
    * The postcondition says that the number exists. -/
theorem reads_secondHalfVia (chunkPartials : ChunkPartials p) (c : G1Codec G₁)
    (fc : FieldConsts (Fr p)) (delta : Fr p) (F : Features)
    {vk : VerifyingKey (Fr p) G₁} (inst : Array (Fr p)) {tr : VerifierTrace (Fr p) G₁}
    (ht : TraceShape vk tr) {alg : Verifier.AlgebraRead (Fr p) G₁}
    (ha : AlgebraShape vk (committedColumns F) alg) :
    Reads (prepareFromAlgebraVia chunkPartials delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) c fc F false) vk solCommitted (solInstances inst) tr alg)
      (openReads ((pointSetsAt vk F alg.x).getD 0))
      fun _ => ∃ n, pointSetsAt vk F alg.x = some n := by
  unfold prepareFromAlgebraVia
  have hc : (if F.committedInstances = true then solCommitted
      else arrayReplicate (solInstances inst).size (#[] : Array G₁)).size = 1 := by
    split <;> rfl
  refine Reads.bind₀ (Reads.lift (Q := fun qs : Array (VerifierQuery (Fr p) G₁) =>
    ∀ r, constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs = .ok r →
      pointSetsAt vk F alg.x = some r.2.size) fun qs h => ?_) fun qs hqs => ?_
  · obtain ⟨h1, h2⟩ := linearizeVia_queries ht ha hc h
    exact fun r hr => pointSetsAt_of_ok h1 h2 hr
  · have h := Reads.imp (Q' := fun _ => ∃ n, pointSetsAt vk F alg.x = some n)
      (reads_multiPrepare (G₂ := G₂) (Gₜ := Gₜ) c fc F qs ((pointSetsAt vk F alg.x).getD 0)
        fun r hr => by rw [hqs r hr]; rfl) rfl fun _ ⟨r, hr⟩ => ⟨_, hqs r hr⟩
    -- the two `match`es on the inner run are compiled differently but agree in every case
    dsimp only [Pcs.kzg]
    convert reads_rerun h using 4 with t
    cases (multiPrepare (G₂ := G₂) (Gₜ := Gₜ) c fc F false qs).run t with
    | ok q => rfl
    | error e => cases e <;> rfl

/-! ### The whole run -/

/-- **One walk through the verifier**, whatever way the partial products of a lookup are computed.
    If the run on the proof `π` succeeds, then for some challenge `x` at which the key has `n` point
    sets, the recorded reads are the slices of `π` with the widths of
    `commitReads ++ evalReads ++ openReads n`, one after the other from the first byte on.

    * Hypothesis: the dummy queries are off.
    * Not claimed: that all of `π` is read; the callers add it (`readMsgs`, `prepareMsgs`).
    * Used by `run_reads`, for the Rust verifier, and by `schedWireVia_schedule` (`Facts.lean`). -/
theorem run_readsVia {chunkPartials : ChunkPartials p} {E : VerifierEnv p G₁ G₂ Gₜ}
    (hE : E.dummyQueries = false) {H : Hash}
    {F : Features} {vk : VerifyingKey (Fr p) G₁} {inst : Array (Fr p)} {π : Bytes}
    {g : DualMSM (Fr p) G₁ G₂ Gₜ} {t : Transcript}
    (h : (prepareVia (Gₜ := Gₜ) chunkPartials E F vk inst).run (Transcript.initWithHash H π) =
      .ok (g, t)) :
    t.buffer = π ∧ ∃ x n, pointSetsAt vk F x = some n ∧
      Records π 0 (commitReads vk F ++ evalReads vk F ++ openReads n) t.log.toList t.pos := by
  -- Split the run at `x`; the first half is `reads_firstHalf`, the second `reads_secondHalfVia` for
  -- the trace and evaluations of the first.
  unfold prepareVia at h
  rw [hE] at h
  have h' : ((prepareUpToAlgebra E.g1 F vk solCommitted (solInstances inst)).run
      (Transcript.initWithHash H π)) >>= (fun q => (prepareFromAlgebraVia chunkPartials E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F false) vk solCommitted (solInstances inst)
          q.1.1 q.1.2).run q.2) = .ok (g, t) := h
  obtain ⟨⟨⟨tr, alg⟩, t₁⟩, h1, h2⟩ := bind_ok h'
  obtain ⟨hb₁, r₁, hl₁, hrec₁, ⟨htr, halg⟩, -⟩ := reads_firstHalf E.g1 F vk inst _ _ _ h1
  obtain ⟨hb₂, r₂, hl₂, hrec₂, ⟨n, hn⟩, -⟩ :=
    reads_secondHalfVia chunkPartials E.g1 E.field E.delta F inst htr halg _ _ _ h2
  refine ⟨hb₂.trans hb₁, alg.x, n, hn, ?_⟩
  rw [hn] at hrec₂
  rw [hb₁] at hrec₂
  have := hrec₁.append hrec₂
  rw [hl₂, hl₁]
  simpa [Transcript.initWithHash] using this

/-- **One walk through the Rust verifier**: `run_readsVia` at Rust's way of computing the partial
    products (`prepareVia_rust`). Used for the facts of `Facts.lean`, and in `Replay.lean`. -/
theorem run_reads {E : VerifierEnv p G₁ G₂ Gₜ} (hE : E.dummyQueries = false) {H : Hash}
    {F : Features} {vk : VerifyingKey (Fr p) G₁} {inst : Array (Fr p)} {π : Bytes}
    {g : DualMSM (Fr p) G₁ G₂ Gₜ} {t : Transcript}
    (h : (Verifier.prepare E.g1 E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk solCommitted
        (solInstances inst)).run (Transcript.initWithHash H π) = .ok (g, t)) :
    t.buffer = π ∧ ∃ x n, pointSetsAt vk F x = some n ∧
      Records π 0 (commitReads vk F ++ evalReads vk F ++ openReads n) t.log.toList t.pos := by
  refine run_readsVia (chunkPartials := rustPartials) (H := H) (inst := inst) hE (g := g) ?_
  rw [prepareVia_rust]
  exact h

end Midfall.Reference.Schedule
