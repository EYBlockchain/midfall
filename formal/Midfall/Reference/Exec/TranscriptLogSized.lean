import Midfall.Reference.Exec.TranscriptLog

/-!
# Midfall.Reference.Exec.TranscriptLogSized: every logged record has its logged width

## Purpose
A fourth invariant of the verifier's read log, in the Reference layer (the Rust verifier as
Lean functions; docs/SPEC.md §2.3, §3), next to the three of `Exec/TranscriptLog.lean`. There,
`Transcript.LogWidths` says which widths are logged; here, `Transcript.LogSized` says that each
record's bytes are exactly as long as the width logged with them, because a read logs the slice
`bytesTake` returned. `Midfall/Reference/Calldata/Codec.lean` imports this file; at present no
theorem outside this file uses its results.

## Main definitions
* `Transcript.LogSized`: every logged record's bytes have the logged width.
* `PresSized`: an action of the transcript monad that keeps `LogSized`.

## Main statements
* `presSized_prepare`: the verifier's `prepare` keeps `LogSized`.
* On the way: one closure lemma per monadic construct (`PresSized.bind`, `PresSized.ite`, the
  loops, ...), one transfer lemma per verifier definition, and the two walks
  `presSized_parseTrace` and `presSized_verifyAlgebraicConstraints`.

## Proof strategy
The same structural induction as `PresWidths` in `Exec/TranscriptLog.lean`, closure lemma by
closure lemma and definition by definition, with one difference at the read step: the size of
the new record comes from `bytesTake` (`bytesTake_size_local`), not from a hypothesis on the
reader, so `PresSized.read` and `PresSized.readN` do not use their allowed-width hypothesis
`_hh`. The hazards recorded in the module docstring of `Exec/TranscriptLog.lean` (the `squeeze`
reduction and the `StateT` unfolding set) apply and are handled the same way.

## Assumptions
None.

## References
docs/SPEC.md §2.3; `proofs/src/transcript/mod.rs:149-154` (`read`); docs/port-audit.md,
"Settled after the audit" (the unused `_hh` hypotheses of `PresSized.read` and `PresSized.readN`).
-/

set_option autoImplicit false

namespace Midfall.Halo2

open Midfall

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- `Except.ok` is injective on pairs. -/
private theorem ok_pair_sized {α : Type} {A B : α × Transcript}
    (h : (Except.ok A : Except Fault (α × Transcript)) = .ok B) : A = B := by
  cases h; rfl

/-- Equal pairs have equal components. -/
private theorem pair_eq_sized {α β : Type} {a a' : α} {b b' : β} (h : (a, b) = (a', b')) :
    a = a' ∧ b = b' := by
  cases h; exact ⟨rfl, rfl⟩

/-- `bytesTake` returns exactly the wanted number of bytes. A local copy of `bytesTake_size`
    (`Midfall/Reference/Calldata/Codec.lean`), which imports this file and so cannot be used
    here. -/
theorem bytesTake_size_local {bs : Bytes} {i n : Nat} {b : Bytes}
    (h : bytesTake bs i n = some b) : b.size = n := by
  -- Unfold `bytesTake` and split on its bound test. In bounds, the result is the extract from `i`
  -- to `i + n`, whose size is `min (i + n) size - i = n`; out of bounds the result is `none`,
  -- contradicting `h`.
  unfold bytesTake at h
  split at h
  · rename_i hle
    cases h
    show (bs.data.extract i (i + n)).size = n
    rw [Array.size_extract]
    have hle' : i + n ≤ bs.data.size := hle
    rw [Nat.min_eq_left hle']
    omega
  · cases h

/-- Every logged record's byte repr has exactly the width the read logged. -/
def Transcript.LogSized (t : Transcript) : Prop :=
  ∀ rec ∈ t.log.toList, rec.2.size = rec.1

namespace Transcript

/-- Replacing the hash state keeps the size condition: the log is untouched. -/
theorem LogSized.replaceState {t : Transcript} {s : Bytes}
    (ht : t.LogSized) : ({ t with state := s }).LogSized := ht

/-- A fresh transcript has an empty log, so it meets the size condition. -/
theorem LogSized.initFromBytes (bytes : Bytes) :
    (Transcript.initFromBytes bytes).LogSized := by
  intro rec hmem
  simp [Transcript.initFromBytes] at hmem

/-- A fresh transcript with a chosen hash has an empty log, so it meets the size condition. -/
theorem LogSized.initWithHash (H : Bytes → H256) (bytes : Bytes) :
    (Transcript.initWithHash H bytes).LogSized := by
  intro rec hmem
  simp [Transcript.initWithHash] at hmem

/-- Absorbing a value keeps the size condition: the log is untouched. -/
theorem LogSized.common {T : Type} (h : Hashable T) {t : Transcript}
    (ht : t.LogSized) (input : T) : (t.common h input).LogSized := ht

/-- Squeezing keeps the size condition: the log is untouched. -/
theorem LogSized.squeeze {t : Transcript} (ht : t.LogSized) :
    (t.squeeze).2.LogSized := by
  cases t with | mk st buf pos h log => exact Transcript.LogSized.replaceState ht

/-- Squeezing a challenge keeps the size condition: the log is untouched. -/
theorem LogSized.squeezeChallenge {p : ℕ} [Fact (Nat.Prime p)]
    {t : Transcript} (ht : t.LogSized) : (t.squeezeChallenge (p := p)).2.LogSized := by
  cases t with | mk st buf pos h log => exact Transcript.LogSized.replaceState ht

/-- A successful read keeps the size condition: the record it logs is the slice `bytesTake`
    returned, of exactly the logged width. -/
theorem LogSized.read {T : Type} (h : Hashable T) {t : Transcript} (ht : t.LogSized)
    {val : T} {t' : Transcript} (hrun : t.read h = .ok (val, t')) : t'.LogSized := by
  -- Case on the slice `bytesTake t.buffer t.pos h.width` and on decoding it; the failing cases make
  -- the read an error, contradicting `hrun`. When both succeed, `t'` is the old transcript with the
  -- record `(h.width, repr)` pushed onto the log and then an absorb (`hteq`). Old records keep
  -- their size by `ht`, and the new one has size `h.width` because it is the slice
  -- (`bytesTake_size_local`).
  cases hbt : bytesTake t.buffer t.pos h.width with
  | none =>
      simp only [Transcript.read, hbt] at hrun
      cases hrun
  | some repr =>
      cases hrr : h.readRepr? repr with
      | none =>
          simp only [Transcript.read, hbt, hrr] at hrun
          cases hrun
      | some val' =>
          have key : t.read h =
              .ok (val', Transcript.common h
                ({ t with pos := t.pos + h.width, log := t.log.push (h.width, repr) }) val') := by
            simp only [Transcript.read, hbt, hrr]
          have hpair : (val, t') = (val', Transcript.common h
              ({ t with pos := t.pos + h.width, log := t.log.push (h.width, repr) }) val') := by
            simpa using hrun.symm.trans key
          have hteq : t' = Transcript.common h
              ({ t with pos := t.pos + h.width, log := t.log.push (h.width, repr) }) val' :=
            congrArg Prod.snd hpair
          subst hteq
          refine Transcript.LogSized.common h ?_ val'
          intro rec hmem
          rw [Array.toList_push] at hmem
          rcases List.mem_append.mp hmem with hold | hnew
          · exact ht rec hold
          · rw [List.mem_singleton] at hnew
            cases hnew
            exact bytesTake_size_local hbt

/-- `n` successful reads keep the size condition. -/
theorem LogSized.readN {T : Type} (h : Hashable T)
    {t : Transcript} (ht : t.LogSized) (n : Nat) {vs : Array T} {t' : Transcript}
    (hrun : t.readN h n = .ok (vs, t')) : t'.LogSized := by
  -- Prove the claim for the loop `readN.go` from any accumulator and transcript (`key`), by
  -- induction on the count: at 0 the loop returns its transcript, and each step is one
  -- `LogSized.read` followed by the induction hypothesis. Apply it from the empty accumulator.
  have key : ∀ (n : Nat) (acc : Array T) (t : Transcript), Transcript.LogSized t →
      ∀ (vs : Array T) (t' : Transcript),
      Transcript.readN.go h t acc n = .ok (vs, t') → Transcript.LogSized t' := by
    intro n
    induction n with
    | zero =>
        intro acc t ht vs t' hrun
        simp only [Transcript.readN.go] at hrun
        obtain ⟨rfl, rfl⟩ := pair_eq_sized (ok_pair_sized hrun)
        exact ht
    | succ n ih =>
        intro acc t ht vs t' hrun
        cases hread : Transcript.read h t with
        | error e =>
            simp only [hread, Transcript.readN.go] at hrun
            cases hrun
        | ok p =>
            cases p with
            | mk v t₂ =>
                simp only [hread, Transcript.readN.go] at hrun
                exact ih (acc.push v) t₂ (Transcript.LogSized.read h ht hread) vs t' hrun
  exact key n #[] t ht vs t' hrun

end Transcript

/-- An action of the transcript monad keeps the size condition: from a transcript whose
    records all have their logged width, every successful run ends in such a transcript. -/
def PresSized {T : Type} (m : TranscriptM T) : Prop :=
  ∀ (t t' : Transcript) (a : T), Transcript.LogSized t →
    m.run t = .ok (a, t') → Transcript.LogSized t'


/-! #### Closure: the same constructs `Pres` is closed under -/

/-- `pure` keeps the size condition. -/
theorem PresSized.pure {T : Type} (x : T) : PresSized (StateT.pure x : TranscriptM T) := by
  intro t t' a ht h
  obtain ⟨rfl, rfl⟩ := pair_eq_sized (ok_pair_sized h)
  exact ht

/-- A lifted `Except` value keeps the size condition. -/
theorem PresSized.lift {T : Type} (e : Except Fault T) : PresSized (StateT.lift e) := by
  intro t t' a ht h
  cases e with
  | error _ => cases h
  | ok x =>
      obtain ⟨rfl, rfl⟩ := pair_eq_sized (ok_pair_sized h)
      exact ht

/-- `get` keeps the size condition. -/
theorem PresSized.get : PresSized (StateT.get : TranscriptM Transcript) := by
  intro t t' a ht h
  obtain ⟨rfl, rfl⟩ := pair_eq_sized (ok_pair_sized h)
  exact ht

/-- `PresSized` is closed under bind. -/
theorem PresSized.bind {α β : Type} {m : TranscriptM α} {f : α → TranscriptM β}
    (hm : PresSized m) (hf : ∀ x, PresSized (f x)) : PresSized (m >>= f) := by
  -- Unfold the bind of `StateT` over `Except` and case on the first computation's run: an error
  -- propagates and contradicts `h`; `ok (a, t₁)` gives `LogSized t₁` by `hm`, and the continuation
  -- `f a` run from `t₁` gives `LogSized t'` by `hf`.
  intro t t' b ht h
  have h2 : m t >>= (fun p : α × Transcript => f p.1 p.2) = (.ok (b, t') :
      Except Fault (β × Transcript)) := h
  cases hmt : m t with
  | error e =>
      rw [hmt] at h2
      have h3 : (.error e : Except Fault (β × Transcript)) = .ok (b, t') := h2
      cases h3
  | ok p =>
      cases p with
      | mk a t₁ =>
          rw [hmt] at h2
          have h3 : f a t₁ = (.ok (b, t') : Except Fault (β × Transcript)) := h2
          exact hf a t₁ t' b (hm t t₁ a ht hmt) h3

/-- `PresSized` is closed under sequencing. -/
theorem PresSized.seq {α β : Type} {m : TranscriptM α} {n : TranscriptM β}
    (hm : PresSized m) (hn : PresSized n) : PresSized (m >>= fun _ => n) :=
  PresSized.bind hm (fun _ => hn)

/-- `PresSized` is closed under `if`. -/
theorem PresSized.ite {α : Type} {c : Prop} [inst : Decidable c] {m n : TranscriptM α}
    (hm : PresSized m) (hn : PresSized n) : PresSized (if c then m else n) := by
  split
  · exact hm
  · exact hn

/-- `PresSized` is closed under mapping a function over the result. -/
theorem PresSized.fmap {α β : Type} (g : α → β) {m : TranscriptM α} (hm : PresSized m) :
    PresSized (g <$> m) := by
  -- Unfold the map and case on the run of `m`: an error propagates and contradicts `h`; on `ok (a,
  -- t₁)` the mapped result is `(g a, t₁)`, so `t' = t₁`, which meets the condition by `hm`.
  intro t t' b ht h
  have h2 : (fun p : α × Transcript => (g p.1, p.2)) <$> m t =
      (.ok (b, t') : Except Fault (β × Transcript)) := h
  cases hrun : m t with
  | error e =>
      rw [hrun] at h2
      have h3 : (.error e : Except Fault (β × Transcript)) = .ok (b, t') := h2
      cases h3
  | ok p =>
      cases p with
      | mk a t₁ =>
          rw [hrun] at h2
          have h3 : (.ok (g a, t₁) : Except Fault (β × Transcript)) = .ok (b, t') := h2
          obtain ⟨h1, rfl⟩ := pair_eq_sized (ok_pair_sized h3)
          subst h1
          exact hm t t₁ a ht hrun

/-- A guard that throws in one branch: the throwing arm never returns, so the
    continuation is proved once. Same shape as `Pres.guard`. -/
theorem PresSized.guard {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : PresSized k) (h : α → PresSized k) :
    PresSized (if c then ((throw f : TranscriptM α) >>= fun _ => k) else k) :=
  PresSized.ite (α := β) (c := c) (PresSized.bind (PresSized.lift (Except.error f)) h) hk

/-- The unless form. -/
theorem PresSized.guard' {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : PresSized k) (h : α → PresSized k) :
    PresSized (if c then k else ((throw f : TranscriptM α) >>= fun _ => k)) :=
  PresSized.ite (α := β) (c := c) hk (PresSized.bind (PresSized.lift (Except.error f)) h)

/-- A read keeps the size condition. The allowed-width hypothesis `_hh` is not used: `bytesTake`
    fixes the size whatever the width. -/
theorem PresSized.read {T : Type} (h : Hashable T) (_hh : h.AllowedWidth) :
    PresSized (tmRead h) := by
  intro s t' a ht hrun
  cases s with
  | mk st buf pos hash log =>
      rw [tmRead_run_fields h st buf pos hash log] at hrun
      exact Transcript.LogSized.read h ht hrun

/-- `n` reads keep the size condition. The allowed-width hypothesis `_hh` is not used. -/
theorem PresSized.readN {T : Type} (h : Hashable T) (_hh : h.AllowedWidth) (n : Nat) :
    PresSized (tmReadN h n) := by
  intro s t' a ht hrun
  cases s with
  | mk st buf pos hash log =>
      rw [tmReadN_run_fields h st buf pos hash log n] at hrun
      exact Transcript.LogSized.readN h ht n hrun

/-- Absorbing a value keeps the size condition. -/
theorem PresSized.common {T : Type} (h : Hashable T) (input : T) :
    PresSized (tmCommon h input) := by
  intro s t' a ht hrun
  cases s with
  | mk st buf pos hash log =>
      rw [tmCommon_run_fields h st buf pos hash log input] at hrun
      obtain ⟨rfl, rfl⟩ := pair_eq_sized (ok_pair_sized hrun)
      exact Transcript.LogSized.common h ht input

/-- Squeezing a challenge keeps the size condition. -/
theorem PresSized.squeezeChallenge {p : ℕ} [Fact (Nat.Prime p)] :
    PresSized (tmSqueezeChallenge (p := p)) := by
  intro s t' a ht hrun
  cases s with
  | mk st buf pos hash log =>
      rw [tmSqueeze_run_fields (p := p) st buf pos hash log] at hrun
      obtain ⟨rfl, rfl⟩ := pair_eq_sized (ok_pair_sized hrun)
      exact Transcript.LogSized.squeezeChallenge ht

/-- A monadic left fold over a list keeps the size condition when every step does. -/
theorem PresSized.listFoldlM {α β : Type} {f : β → α → TranscriptM β}
    (hf : ∀ b x, PresSized (f b x)) :
    ∀ (l : List α) (init : β), PresSized (List.foldlM (init := init) f l) := by
  intro l
  induction l with
  | nil => intro init; exact PresSized.pure _
  | cons a t ih =>
      intro init
      rw [List.foldlM_cons]
      refine PresSized.bind (hf init _) (fun b => ih b)

/-- A monadic map over a list keeps the size condition when every step does. -/
theorem PresSized.listMapM {α β : Type} (l : List α) {f : α → TranscriptM β}
    (hf : ∀ x, PresSized (f x)) : PresSized (List.mapM f l) := by
  induction l with
  | nil => exact PresSized.pure _
  | cons a t ih =>
      rw [List.mapM_cons]
      refine PresSized.bind (hf _) (fun _ => ?_)
      refine PresSized.bind ih (fun _ => PresSized.pure _)

/-- A monadic left fold over an array keeps the size condition when every step does. -/
theorem PresSized.arrayFoldlM {α β : Type} {f : β → α → TranscriptM β}
    (hf : ∀ b x, PresSized (f b x)) (init : β) (as : Array α) :
    PresSized (Array.foldlM (init := init) f as) := by
  rw [← Array.foldlM_toList]
  exact PresSized.listFoldlM hf as.toList init

/-- A monadic map over an array keeps the size condition when every step does. -/
theorem PresSized.arrayMapM {α β : Type} (as : Array α) {f : α → TranscriptM β}
    (hf : ∀ x, PresSized (f x)) : PresSized (Array.mapM f as) := by
  rw [Array.mapM_eq_foldlM]
  refine PresSized.arrayFoldlM (fun bs a => PresSized.fmap _ (hf a)) #[] as

/-- A `for` loop over a list keeps the size condition when every iteration does. -/
theorem PresSized.listForIn {α β : Type} (l : List α) (init : β)
    {f : α → β → TranscriptM (ForInStep β)} (hf : ∀ x b, PresSized (f x b)) :
    PresSized (forIn l init f) := by
  classical
  rw [List.forIn_eq_foldlM]
  refine PresSized.fmap _ (PresSized.listFoldlM ?_ l (ForInStep.yield init))
  intro b x
  cases b with
  | yield b => exact hf x b
  | done b => exact PresSized.pure _

/-- A `for` loop over an array keeps the size condition when every iteration does. -/
theorem PresSized.arrayForIn {α β : Type} (as : Array α) (init : β)
    {f : α → β → TranscriptM (ForInStep β)} (hf : ∀ x b, PresSized (f x b)) :
    PresSized (forIn as init f) := by
  rw [← Array.forIn_toList]
  exact PresSized.listForIn as.toList init hf


/-! #### Transfer: the pipeline definitions, bottom-up

    The same definitions as the `PresWidths` transfer lemmas of `Exec/TranscriptLog.lean`.
    Where a read site takes its hashable as a parameter (`Logup.readMultiplicities argument
    h`), the lemma carries `h.AllowedWidth` because the `PresSized` read lemmas take it, even
    though they do not use it; on the verifier path every such caller passes `hashableG1`,
    for which `hashableG1_allowed` discharges it. `Verifier.parseTrace` and
    `Verifier.verifyAlgebraicConstraints` are walked in the next section. -/

/-- Reading a lookup's multiplicity commitment with a reader of allowed width keeps the size
    condition. -/
theorem PresSized.readMultiplicities {F : Type} {G₁ : Type}
    (argument : LogupChunkedArgument F) (h : Hashable G₁) (hh : h.AllowedWidth) :
    PresSized (Logup.readMultiplicities argument h) := by
  unfold Logup.readMultiplicities
  refine PresSized.bind (PresSized.read h hh) (fun _ => PresSized.pure _)

/-- Reading a trash argument's commitment with a reader of allowed width keeps the size
    condition. -/
theorem PresSized.trashReadCommitted {F : Type} {G₁ : Type}
    (argument : TrashArgument F) (h : Hashable G₁) (hh : h.AllowedWidth) :
    PresSized (Trash.readCommitted argument h) := by
  unfold Trash.readCommitted
  refine PresSized.bind (PresSized.read h hh) (fun _ => PresSized.pure _)

/-- Reading a lookup's commitments with a reader of allowed width keeps the size condition. -/
theorem PresSized.readCommitment {G₁ : Type}
    (cm : Logup.CommittedMultiplicities G₁) (nbChunks : Nat) (h : Hashable G₁)
    (hh : h.AllowedWidth) :
    PresSized (Logup.CommittedMultiplicities.readCommitment cm nbChunks h) := by
  unfold Logup.CommittedMultiplicities.readCommitment
  refine PresSized.bind (PresSized.readN h hh _) (fun _ => ?_)
  refine PresSized.bind (PresSized.read h hh) (fun _ => PresSized.pure _)

/-- Absorbing the verifying key keeps the size condition. -/
theorem PresSized.hashInto {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type} [Group G₁]
    [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (vk : VerifyingKey (Fr p) G₁) : PresSized (VerifyingKey.hashInto vk) := by
  unfold VerifyingKey.hashInto
  exact PresSized.common hashableFr vk.transcriptRepr

/-- Reading the permutation product commitments with a reader of allowed width keeps the size
    condition. -/
theorem PresSized.permReadProductCommitments {G₁ : Type} (perm : PermutationArgument)
    (csDegree : Nat) (h : Hashable G₁) (hh : h.AllowedWidth) :
    PresSized (Permutation.readProductCommitments perm csDegree h) := by
  unfold Permutation.readProductCommitments
  refine PresSized.ite ?_ ?_
  · refine PresSized.bind (PresSized.readN h hh _) (fun _ => PresSized.pure _)
  · intro t t' a ht h
    cases h

/-- Reading the permutation verifying key's evaluations keeps the size condition. -/
theorem PresSized.permVKevaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (vk : Permutation.VerifyingKey G₁) :
    PresSized (Permutation.VerifyingKey.evaluate (p := p) vk) := by
  unfold Permutation.VerifyingKey.evaluate
  refine PresSized.bind
    (PresSized.readN (hashableFr (p := p)) hashableFr_allowed _) (fun _ => PresSized.pure _)

/-- Reading the evaluations of the permutation product polynomials keeps the size condition. -/
theorem PresSized.permCommittedEvaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (coms : Permutation.Committed G₁) :
    PresSized (Permutation.Committed.evaluate (p := p) coms) := by
  unfold Permutation.Committed.evaluate
  refine PresSized.bind (PresSized.listForIn (List.range coms.permutationProductCommitments.size)
      (#[] : Array (Permutation.SetEvaluated (Fr p))) (fun i s => ?_)) (fun _ => PresSized.pure _)
  refine PresSized.bind (PresSized.read (hashableFr (p := p)) hashableFr_allowed) (fun _ => ?_)
  refine PresSized.bind (PresSized.read (hashableFr (p := p)) hashableFr_allowed) (fun _ => ?_)
  refine PresSized.ite
      (PresSized.bind (PresSized.read (hashableFr (p := p)) hashableFr_allowed)
        (fun _ => PresSized.pure _)) (PresSized.pure _)

/-- Reading a lookup's evaluations keeps the size condition. -/
theorem PresSized.logupEvaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (coms : Logup.Committed G₁) : PresSized (Logup.Committed.evaluate (p := p) coms) := by
  unfold Logup.Committed.evaluate
  refine PresSized.bind (PresSized.read (hashableFr (p := p)) hashableFr_allowed) (fun _ => ?_)
  refine PresSized.bind
    (PresSized.readN (hashableFr (p := p)) hashableFr_allowed _) (fun _ => ?_)
  refine PresSized.bind (PresSized.read (hashableFr (p := p)) hashableFr_allowed) (fun _ => ?_)
  refine PresSized.bind (PresSized.read (hashableFr (p := p)) hashableFr_allowed)
    (fun _ => PresSized.pure _)

/-- Reading a trash argument's evaluation keeps the size condition. -/
theorem PresSized.trashEvaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (coms : Trash.Committed G₁) : PresSized (Trash.Committed.evaluate (p := p) coms) := by
  unfold Trash.Committed.evaluate
  refine PresSized.bind (PresSized.read (hashableFr (p := p)) hashableFr_allowed)
    (fun _ => PresSized.pure _)

/-- Reading the evaluations of the dummy queries keeps the size condition. -/
theorem PresSized.addDummies {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (queries : Array (VerifierQuery (Fr p) G₁)) :
    PresSized (MultiPrepare.addDummies (G₂ := G₂) (Gₜ := Gₜ) g1 queries) := by
  -- Unfold `addDummies`: a `lift`, then a fold over the dummy queries (`listFoldlM`). Each step
  -- reads one evaluation (`PresSized.read` at `hashableFr`) and then looks the query up: a missing
  -- query throws (`lift` of an error) and a found one returns (`pure`).
  unfold MultiPrepare.addDummies
  refine PresSized.bind (PresSized.lift _) (fun dummies => ?_)
  refine PresSized.listFoldlM (fun qs x => ?_) dummies queries
  refine PresSized.bind (PresSized.read (hashableFr (p := p)) hashableFr_allowed)
    (fun eval => ?_)
  cases hq : qs[x.1]? with
  | none =>
      show PresSized (throw (Fault.panic "proofs/src/poly/kzg/mod.rs:349"))
      exact (PresSized.lift (Except.error (Fault.panic "proofs/src/poly/kzg/mod.rs:349"))
        : PresSized (throw (Fault.panic "proofs/src/poly/kzg/mod.rs:349")))
  | some o =>
      exact PresSized.pure _

/-- Phase A of the KZG multi-open preparation keeps the size condition. -/
theorem PresSized.phaseA {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (dummyQueries : Bool) (queries : Array (VerifierQuery (Fr p) G₁)) :
    PresSized (phaseA (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat dummyQueries queries) := by
  -- Unfold `phaseA` and split on `dummyQueries` (`ite`). Both branches are a chain of binds closed
  -- by the closure lemmas: the dummy queries (`addDummies`) or `pure`, two squeezes, and two
  -- `lift`s.
  unfold Midfall.Halo2.phaseA
  refine PresSized.ite (α := MultiPrepare.PhaseA (Fr p) G₁)
      (c := dummyQueries) ?_ ?_
  · refine PresSized.bind (PresSized.addDummies g1 queries) (fun _ => ?_)
    refine PresSized.bind PresSized.squeezeChallenge (fun _ => ?_)
    refine PresSized.bind PresSized.squeezeChallenge (fun _ => ?_)
    refine PresSized.bind (PresSized.lift _) (fun _ => ?_)
    refine PresSized.bind (PresSized.lift _) (fun _ => PresSized.pure _)
  · refine PresSized.bind (PresSized.pure queries) (fun _ => ?_)
    refine PresSized.bind PresSized.squeezeChallenge (fun _ => ?_)
    refine PresSized.bind PresSized.squeezeChallenge (fun _ => ?_)
    refine PresSized.bind (PresSized.lift _) (fun _ => ?_)
    refine PresSized.bind (PresSized.lift _) (fun _ => PresSized.pure _)

/-- Phase B of the KZG multi-open preparation keeps the size condition. -/
theorem PresSized.phaseB {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (a : MultiPrepare.PhaseA (Fr p) G₁) :
    PresSized (phaseB g1 fc feat a) := by
  unfold Midfall.Halo2.phaseB
  refine PresSized.bind (PresSized.read (hashableG1 g1) (hashableG1_allowed g1)) (fun _ => ?_)
  refine PresSized.bind PresSized.squeezeChallenge (fun _ => ?_)
  refine PresSized.bind (PresSized.listMapM (List.range a.qEvalSets.size)
      (fun _ => PresSized.read (hashableFr (p := p)) hashableFr_allowed)) (fun _ => ?_)
  refine PresSized.bind (PresSized.lift _) (fun _ => PresSized.pure _)

/-- Phase C of the KZG multi-open preparation keeps the size condition. -/
theorem PresSized.phaseC {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁) :
    PresSized (phaseC (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat a b) := by
  unfold Midfall.Halo2.phaseC
  refine PresSized.bind PresSized.squeezeChallenge (fun _ => ?_)
  refine PresSized.bind (PresSized.lift _) (fun _ => ?_)
  refine PresSized.bind (PresSized.lift _) (fun _ => ?_)
  refine PresSized.bind (PresSized.read (hashableG1 g1) (hashableG1_allowed g1))
    (fun _ => PresSized.pure _)

/-- The whole KZG multi-open preparation keeps the size condition. -/
theorem PresSized.multiPrepare {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (dummyQueries : Bool) (queries : Array (VerifierQuery (Fr p) G₁)) :
    PresSized (multiPrepare (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat dummyQueries
      queries) := by
  unfold Midfall.Halo2.multiPrepare
  refine PresSized.bind (PresSized.phaseA g1 fc feat dummyQueries queries)
    (fun _ => ?_)
  refine PresSized.bind (PresSized.phaseB g1 fc feat _) (fun _ => ?_)
  refine PresSized.bind (PresSized.phaseC g1 fc feat _ _) (fun _ => PresSized.pure _)


/-- Reading the fixed-column evaluations keeps the size condition. -/
theorem PresSized.readFixedEvals {p : ℕ} [Fact (Nat.Prime p)]
    (cs : ConstraintSystem (Fr p)) :
    PresSized (Verifier.readFixedEvals (p := p) cs) := by
  -- Unfold `readFixedEvals`; its guard is closed by `PresSized.guard`, so the same continuation is
  -- proved in both goals: `n` scalar reads (`readN` at `hashableFr`), then a fold over the fixed
  -- queries whose step is an `if` between a `lift` and a `pure`.
  unfold Verifier.readFixedEvals
  apply PresSized.guard
  · refine PresSized.bind
      (PresSized.readN (hashableFr (p := p)) hashableFr_allowed _) (fun read => ?_)
    refine PresSized.bind (PresSized.listFoldlM (fun acc step => ?_)
        (List.zip (List.range cs.fixedQueries.size) cs.fixedQueries.toList) read.toList)
        (fun _ => PresSized.pure _)
    refine PresSized.ite (α := List (Fr p)) (c := cs.hasSimpleSelectorCol step.2.1.index)
      (PresSized.lift _) (PresSized.pure _)
  · intro z
    refine PresSized.bind
      (PresSized.readN (hashableFr (p := p)) hashableFr_allowed _) (fun read => ?_)
    refine PresSized.bind (PresSized.listFoldlM (fun acc step => ?_)
        (List.zip (List.range cs.fixedQueries.size) cs.fixedQueries.toList) read.toList)
        (fun _ => PresSized.pure _)
    refine PresSized.ite (α := List (Fr p)) (c := cs.hasSimpleSelectorCol step.2.1.index)
      (PresSized.lift _) (PresSized.pure _)

/-- Reading every evaluation the algebraic check needs keeps the size condition. -/
theorem PresSized.readAlgebra {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (g1 : G1Codec G₁) (feat : Features) (vk : VerifyingKey (Fr p) G₁)
    (permutations : Array (Permutation.Committed G₁))
    (lookups : Array (Array (Logup.Committed G₁)))
    (trashcans : Array (Array (Trash.Committed G₁)))
    (nbCommitted numProofs : Nat) (instances : Array (Array (Array (Fr p)))) :
    PresSized (Verifier.readAlgebra (p := p) g1 feat vk permutations lookups trashcans
      nbCommitted numProofs instances) := by
  -- Unfold `readAlgebra` and walk its binds in order: the G1 reads (`readN` at `hashableG1`), a
  -- squeeze, a `lift`, the instance evaluations (a scalar read, or a lookup that throws or passes a
  -- guard), then the advice evaluations, `readFixedEvals`, and the permutation, lookup and trash
  -- evaluations, each closed by its own `PresSized` lemma.
  unfold Verifier.readAlgebra
  refine PresSized.bind
    (PresSized.readN (hashableG1 g1) (hashableG1_allowed g1) _) (fun _ => ?_)
  refine PresSized.bind PresSized.squeezeChallenge (fun _ => ?_)
  refine PresSized.bind (PresSized.lift _) (fun _ => ?_)
  refine PresSized.bind (PresSized.listMapM instances.toList (fun row =>
      PresSized.listMapM vk.cs.instanceQueries.toList (fun q => ?_))) (fun _ => ?_)
  · refine PresSized.ite (α := Fr p) (c := q.1.index < nbCommitted)
      (PresSized.read (hashableFr (p := p)) hashableFr_allowed) ?_
    dsimp only
    cases hq : row[q.1.index - nbCommitted]? with
    | none =>
        exact (PresSized.lift (Except.error (Fault.panic "proofs/src/plonk/verifier.rs:366"))
          : PresSized (throw (Fault.panic "proofs/src/plonk/verifier.rs:366")))
    | some col =>
        dsimp only
        apply PresSized.guard'
        · exact PresSized.lift _
        · intro z
          exact PresSized.lift _
  refine PresSized.bind (PresSized.listMapM (List.range numProofs)
      (fun _ => PresSized.readN (hashableFr (p := p)) hashableFr_allowed _)) (fun _ => ?_)
  refine PresSized.bind (PresSized.readFixedEvals vk.cs) (fun _ => ?_)
  refine PresSized.bind (PresSized.permVKevaluate vk.permutation) (fun _ => ?_)
  refine PresSized.bind (PresSized.listMapM permutations.toList (fun pc =>
      PresSized.permCommittedEvaluate pc)) (fun _ => ?_)
  refine PresSized.bind (PresSized.listMapM lookups.toList (fun row =>
      PresSized.listMapM row.toList (fun l => PresSized.logupEvaluate l))) (fun _ => ?_)
  refine PresSized.bind (PresSized.listMapM trashcans.toList (fun row =>
      PresSized.listMapM row.toList (fun t => PresSized.trashEvaluate t)))
      (fun _ => PresSized.pure _)


/-! #### The two do-block walks and the pipeline

    As in `Exec/TranscriptLog.lean`: the opening guards of `parseTrace` are closed by
    `PresSized.guardWhen`, the `StateT.set` of `verifyAlgebraicConstraints` by case analysis
    on the run in the goal (`PresSized.congr_of_run_eq`), and the `Pcs` hypothesis `hpcs` is
    discharged for `Pcs.kzg` in `presSized_prepare`. -/

/-- The single-hypothesis form of `PresSized.guard`: the continuation is proved once. -/
theorem PresSized.guardWhen {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : PresSized k) :
    PresSized (if c then ((throw f : TranscriptM α) >>= fun _ => k) else k) :=
  PresSized.ite (α := β) (c := c)
    (PresSized.bind (PresSized.lift (Except.error f)) (fun _ => hk)) hk

/-- Pointwise equality of runs transfers `PresSized`. -/
theorem PresSized.congr_of_run_eq {α : Type} {m n : TranscriptM α}
    (h : ∀ s, m.run s = n.run s) (hm : PresSized m) : PresSized n := by
  intro t t' a ht hrun
  exact hm t t' a ht ((h t).trans hrun)

/-- `parseTrace` keeps the size condition. -/
theorem presSized_parseTrace     (g1 : G1Codec G₁) (feat : Features) (vk : VerifyingKey (Fr p) G₁)
    (committed₀ : Array (Array G₁)) (inst : Array (Array (Array (Fr p)))) :
    PresSized (parseTrace g1 feat vk committed₀ inst) := by
  -- Unfold `parseTrace` and walk its do-block in program order, closing each bind by the closure
  -- lemma of its construct. The three opening guards are closed by `guardWhen`. `for` loops are
  -- `forIn` over a List or an Array (`listForIn`/`arrayForIn`), accumulating loops `listFoldlM`.
  -- Every read is a G1 commitment read (`hashableG1_allowed`); the rest are absorbs, squeezes and
  -- `pure`s.
  unfold parseTrace
  -- (1) the three opening guards of `parseTrace`
  apply PresSized.guardWhen
  · apply PresSized.guardWhen
    · apply PresSized.guardWhen
      -- (2) absorb the verifying key
      · refine PresSized.bind (PresSized.hashInto vk) (fun _ => ?_)
        -- (3) absorb the committed instance commitments
        refine PresSized.bind ?_ (fun _ => ?_)
        · apply PresSized.listForIn
          · intro row __s
            refine PresSized.bind ?_ (fun _ => PresSized.pure _)
            · apply PresSized.arrayForIn
              · intro com __s
                exact PresSized.bind (PresSized.common (hashableG1 g1) com) (fun _ => PresSized.pure _)
        -- (4) absorb each instance column's length then its values
        · refine PresSized.bind ?_ (fun _ => ?_)
          · apply PresSized.listForIn
            · intro row __s
              refine PresSized.bind ?_ (fun _ => PresSized.pure _)
              · apply PresSized.arrayForIn
                · intro col __s
                  refine PresSized.bind (PresSized.common hashableFr (Nat.cast col.size)) (fun _ => ?_)
                  refine PresSized.bind ?_ (fun _ => PresSized.pure _)
                  · apply PresSized.arrayForIn
                    · intro v __s
                      exact PresSized.bind (PresSized.common hashableFr v) (fun _ => PresSized.pure _)
          -- (5) the phase loop: per phase, read the advice commitments, then squeeze its challenges
          · refine PresSized.bind ?_ (fun x => ?_)
            · apply PresSized.listFoldlM
              · intro st ph
                dsimp only []
                refine PresSized.bind ?_ (fun adv => ?_)
                · apply PresSized.listFoldlM
                  · intro acc k
                    refine PresSized.bind (PresSized.readN (hashableG1 g1) (hashableG1_allowed g1) _) (fun _ => PresSized.pure _)
                · refine PresSized.bind ?_ (fun chals => PresSized.pure _)
                  · apply PresSized.listFoldlM
                    · intro acc e
                      apply PresSized.ite
                      · refine PresSized.bind PresSized.squeezeChallenge (fun _ => PresSized.pure _)
                      · exact PresSized.pure _
            · cases x with
              | mk advPairs chalPairs =>
                -- (6) collect the advice commitments (a pure fold), squeeze theta, read the lookup
                -- multiplicities
                refine PresSized.bind ?_ (fun adviceCommitments => ?_)
                · apply PresSized.listFoldlM
                  · intro acc pairs
                    exact PresSized.pure _
                · refine PresSized.bind PresSized.squeezeChallenge (fun theta => ?_)
                  refine PresSized.bind ?_ (fun lookupMultiplicities => ?_)
                  · apply PresSized.listFoldlM
                    · intro acc x
                      refine PresSized.bind ?_ (fun row => PresSized.pure _)
                      · apply PresSized.listFoldlM
                        · intro acc' l
                          refine PresSized.bind (PresSized.lift (l.chunkByDegree vk.csDegree))
                            (fun chunked => ?_)
                          refine PresSized.bind (PresSized.readMultiplicities chunked (hashableG1 g1) (hashableG1_allowed g1))
                            (fun m => PresSized.pure _)
                  -- (7) squeeze beta and gamma, read the permutation product commitments
                  refine PresSized.bind PresSized.squeezeChallenge (fun beta => ?_)
                  refine PresSized.bind PresSized.squeezeChallenge (fun gamma => ?_)
                  refine PresSized.bind ?_ (fun permutations => ?_)
                  · apply PresSized.listFoldlM
                    · intro acc x
                      refine PresSized.bind
                          (PresSized.permReadProductCommitments vk.cs.permutation vk.csDegree (hashableG1 g1) (hashableG1_allowed g1)) (fun _ => PresSized.pure _)
                  -- (8) read each lookup's helper and accumulator commitments
                  refine PresSized.bind ?_ (fun lookups => ?_)
                  · apply PresSized.listFoldlM
                    · intro acc row
                      refine PresSized.bind ?_ (fun out => PresSized.pure _)
                      · apply PresSized.listFoldlM
                        · intro acc' x
                          cases x with
                          | mk m chunked =>
                            refine PresSized.bind
                                (PresSized.readCommitment m chunked.numChunks (hashableG1 g1) (hashableG1_allowed g1))
                                (fun _ => PresSized.pure _)
                  -- (9) squeeze the trash challenge and read the trash commitments
                  refine PresSized.bind PresSized.squeezeChallenge (fun trashChallenge => ?_)
                  refine PresSized.bind ?_ (fun trashcans => ?_)
                  · apply PresSized.listFoldlM
                    · intro acc x
                      refine PresSized.bind ?_ (fun row => PresSized.pure _)
                      · apply PresSized.listFoldlM
                        · intro acc' t
                          refine PresSized.bind (PresSized.trashReadCommitted t (hashableG1 g1) (hashableG1_allowed g1))
                            (fun _ => PresSized.pure _)
                  -- (10) squeeze y and return the trace
                  refine PresSized.bind PresSized.squeezeChallenge (fun y => ?_)
                  exact PresSized.pure _


/-- `verifyAlgebraicConstraints` keeps the size condition, provided the `Pcs`'s `multiPrepare`
    does for every query list (`hpcs`). -/
theorem presSized_verifyAlgebraicConstraints     (g1 : G1Codec G₁) (delta : Fr p) (feat : Features) (pcs : Pcs p G₁ G₂ Gₜ)
    (vk : VerifyingKey (Fr p) G₁) (trace : VerifierTrace (Fr p) G₁)
    (committedInstances : Array (Array G₁))
    (instances : Array (Array (Array (Fr p))))
    (hpcs : ∀ queries, PresSized (pcs.multiPrepare queries)) :
    PresSized (Verifier.verifyAlgebraicConstraints (p := p) g1 delta feat pcs vk trace
      committedInstances instances) := by
  -- Unfold the definition; its guard is closed by `guardWhen`. `readAlgebra` and the query `lift`
  -- are closed by their lemmas. The last step runs `pcs.multiPrepare` and stores its result: case
  -- on the run, where `ok` gives the claim by `hpcs` and each kind of error contradicts the success
  -- `h`.
  unfold Verifier.verifyAlgebraicConstraints
  apply PresSized.guardWhen
  · refine PresSized.bind ?_ (fun alg => ?_)
    · apply PresSized.readAlgebra
    · refine PresSized.bind ?_ (fun queries => ?_)
      · apply PresSized.lift
      · intro t t' b ht h
        simp only [StateT.run, StateT.bind, StateT.get, Bind.bind, Pure.pure, Except.bind,
          Except.pure] at h
        cases hrun : (pcs.multiPrepare queries).run t with
        | ok p =>
            cases p with
            | mk a s' =>
                simp only [StateT.run] at hrun
                simp only [StateT.bind, StateT.set, StateT.pure,
                  Bind.bind, Pure.pure, Except.bind, Except.pure, hrun] at h
                cases h
                exact (hpcs queries) t t' b ht hrun
        | error f =>
            cases f with
            | panic site =>
                simp only [StateT.run] at hrun
                simp only [hrun] at h
                cases h
            | error er =>
                simp only [StateT.run] at hrun
                simp only [hrun] at h
                cases h




/-- The whole `prepare` pipeline (trace parsing, then the algebraic check with the KZG multi-
    open) keeps the size condition. -/
theorem presSized_prepare (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (committed : List (List G₁))
    (inst : List (List (List (Fr p)))) :
    PresSized (prepare (Gₜ := Gₜ) E F vk committed inst) := by
  unfold prepare prepareWith Verifier.prepare
  refine PresSized.bind ?_ (fun trace => ?_)
  · apply presSized_parseTrace
  · refine presSized_verifyAlgebraicConstraints E.g1 E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk trace _ _ ?_
    intro queries
    exact PresSized.multiPrepare E.g1 E.field F E.dummyQueries queries

end Midfall.Halo2
