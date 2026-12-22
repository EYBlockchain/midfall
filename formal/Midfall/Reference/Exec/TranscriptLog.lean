import Midfall.Reference.Exec.Native
import Midfall.Spec.Assumptions.Codec

/-!
# Midfall.Reference.Exec.TranscriptLog: what the verifier's read log records

## Purpose
The transcript theory of the port, in the Reference layer (the Rust verifier as Lean
functions; docs/SPEC.md §2.3, §3). `Transcript.read` records every read as (width, bytes) in the
transcript's log (`Exec/Transcript.lean`), and `decodeRust` turns the log into messages
(`Exec/Native.lean`). This file proves what that needs: after a run of `prepare`, the log is the
consumed prefix of the proof cut into records, every record has a width the decoder dispatches
on, every record decodes, and re-encoding the decoded messages gives the recorded bytes back.
`Exec/NativeIffMsgs.lean` combines these into the equivalence of the byte-level and the
message-level verifier; `Exec/TranscriptLogSized.lean` adds a fourth invariant;
`Midfall/Reference/Verdict.lean` and `Midfall/Spec/Exclusions.lean` use the lemmas directly.

The Rust facts the invariant rests on (`proofs/src/transcript/mod.rs`): `CircuitTranscript` is a
hash state and a cursor over the proof bytes (`:107-112`); `read` is `T::read` on the cursor
followed by `common` of the value (`:149-154`), so the cursor advances by exactly the width of
the representation and nothing else moves it on the verifier path; `common` only absorbs
(`:143-147`); squeezing replaces the hash state (`implementors.rs:199-212`); `assert_empty`
compares the buffer length with the cursor position (`:166-175`). So the cursor is the sum of
the widths of the reads that succeeded, and the bytes at those positions are what was read.

## Main definitions
* `Transcript.recorded`, `Transcript.Tiled`: the concatenation of the logged bytes; the tiling
  invariant, that it equals the proof bytes up to the cursor.
* `Pres`: an action of the transcript monad preserves the tiling and the buffer.
* `Hashable.AllowedWidth`, `Transcript.LogWidths`, `PresWidths`: a width the decoder dispatches
  on (32 for a scalar, 48 for a compressed point); every logged width is one; an action
  preserves that.
* `logDispatch`: the per-record decoder `decodeRust` maps over the log.
* `Hashable.Dispatchable`, `Transcript.LogDecoded`, `PresDecoded`: whatever a reader accepts,
  `logDispatch` accepts at its width; every logged record decodes; an action preserves that.
* `verifyShape`: the composition both `verifyNative` and `verifyMsgs` are: run, require the
  transcript empty, run the opening check.
* Executable checks: `transcriptLogKats_ok`, `transcriptLogWidthsKats_ok`, `foldLemmaKat_ok`,
  `logDecodedKat_ok`, and the toy readers `widthKatCodec`, `alwaysAccepts32`.

## Main statements
* `transcript_log_concat`, `transcript_log_concat_hash`: for an action that preserves the
  tiling, run from a fresh transcript on the proof bytes, the recorded bytes are the proof
  bytes up to the final cursor (with Keccak; with any hash).
* `pres_prepare`, `presWidths_prepare`, `presDecoded_prepare`: the verifier's `prepare`
  preserves the tiling, the width condition and decodability.
* `logDispatch_recorded`, `decodeRust_recorded`: if the log decodes record by record to some
  messages, and the G1 codec round-trips, the messages re-encode to the recorded bytes.
* `decodeRust_eq_mapM`, `decodeRust_some`: `decodeRust` is the log's decode exactly when the run
  succeeds and consumes all of the proof.
* `logDecoded_mapM_some`: a decodable log has a decoded message list.
* `verifyNative_eq_verifyShape`, `verifyMsgs_eq_verifyShape`: both verifiers are `verifyShape`
  of a run of `prepare`, on the proof bytes and on the re-encoded messages.
* Witnesses and refutations, so that no predicate holds vacuously or trivially:
  `transcriptLogRefutesUntiled`, `transcriptLogWidths_refutesU32Read`,
  `logWidths_not_logDecoded` (the width condition does not imply decodability),
  `set_not_Pres`, `set_not_PresWidths`, `set_not_PresDecoded` (no predicate is closed under
  installing an arbitrary state), `dispatchable_refutesOtherReader`, and the others in the
  sections so named.

## Proof strategy
Each invariant is proved the same way. A predicate on transcripts (`Tiled`, `LogWidths`,
`LogDecoded`) is shown to be kept by each primitive: `common` and `squeeze` leave the log
alone, and `read` appends one record, the slice of the buffer at the cursor. A predicate on
actions (`Pres`, `PresWidths`, `PresDecoded`) says that a successful run keeps the transcript
predicate. Each has a closure lemma per construct the verifier is written with (`pure`, `lift`,
`get`, `bind`, `ite`, `fmap`, the guards, `foldlM`, `mapM` and `forIn` over lists and arrays),
then one transfer lemma per verifier definition, bottom-up, ending at `prepare`.

Three points need care in the walks.
* `StateT.set` installs an arbitrary transcript, so no predicate is closed under it (`set_not_*`).
  `verifyAlgebraicConstraints` installs the transcript that `pcs.multiPrepare` produced from the
  state it read. It is handled by case analysis on the run in the goal (`Pres.congr_of_run_eq`
  and its twins); a case split on a hypothesis fails, because after unfolding, the do-block's own
  `StateT.get` binder shadows the state and there is no occurrence to abstract.
* `Pcs` is a structure whose `multiPrepare` is an arbitrary function, so the walks of
  `verifyAlgebraicConstraints` take the predicate for it as a hypothesis (`hpcs`), discharged
  for `Pcs.kzg`, the only instance `prepare` uses.
* `Dispatchable E (hashableG1 c)` holds for the environment's codec `c = E.g1` and need not for
  another, so the G1-reading lemmas carry it as a hypothesis (`hg1`), discharged at
  `presDecoded_prepare`.

Two hazards of the Lean side shape the proofs.
* `Transcript.squeeze` computes `wordToBytesBE (t.hash t.state)`, and reducing that to weak
  head normal form with a symbolic state does not finish within the default budget: both
  `example : (t.squeeze).2.Tiled := ht` and `(t.squeeze).2.log = t.log := rfl` time out at
  200000 heartbeats in `whnf`. So the proofs never ask for it: the squeeze steps use
  `Transcript.Tiled.replaceState` (and its twins), which state the fact with the new state as a
  variable, after `cases t with | mk st buf pos h log`, and the exhibits build their
  transcripts by hand.
* Some `StateT.run_*` equation lemmas of core do not match the elaborated do-blocks:
  `rw [StateT.run_get]` finds no `get.run s`, because the term holds `StateT.get`. The proofs
  unfold with an explicit set instead (`StateT.run`, `StateT.bind`, `StateT.get`, `StateT.set`,
  `StateT.lift`, `StateT.pure`, `Bind.bind`, `Pure.pure`, `Except.bind`, `Except.pure`), as in
  `tmRead_run_fields`.

## Assumptions
None in the definitions. The re-encoding lemmas take the G1 codec law
`E.g1.compressedRoundtrip` as a hypothesis; the scalar half of the round trip is the theorem
`Midfall.Assumptions.frOfRepr_frToRepr_bytes` (`Midfall/Spec/Assumptions/Codec.lean`). Nothing is
assumed of the hash.

## References
docs/SPEC.md §2.3; `proofs/src/transcript/mod.rs:107-184`,
`proofs/src/transcript/implementors.rs:199-212`; docs/port-audit.md, review table
"Exec/Native.lean, NativeIffMsgs.lean, TranscriptLog*.lean" (the definitions were sampled; the
proofs were not audited).
-/

namespace Midfall.Halo2
open Midfall

/-! ### Byte arithmetic the tiling step needs -/

/-- Converting a byte list to an array and back gives the list. -/
private theorem list_toArray_toList (l : List UInt8) : l.toArray.toList = l := by
  induction l with
  | nil => rfl
  | cons a t ih => simp

/-- Converting a byte array to a list and back gives the array. -/
private theorem array_toList_toArray (a : Array UInt8) : a.toList.toArray = a := by
  cases a with | mk l => simp

/-- Slicing a list at two increasing offsets tiles it. -/
theorem list_extract_tile {α : Type} (l : List α) {i j : Nat} (hij : i ≤ j) :
    l.extract 0 i ++ l.extract i j = l.extract 0 j := by
  have h1 : l.extract 0 i = l.take i := by rw [List.extract_eq_take_drop]; simp
  have h2 : l.extract i j = (l.drop i).take (j - i) := List.extract_eq_take_drop
  have h3 : l.extract 0 j = l.take j := by rw [List.extract_eq_take_drop]; simp
  rw [h1, h2, h3, ← List.take_add, Nat.add_sub_of_le hij]

/-! ### The invariant -/

/-- The bytes the transcript log has recorded, concatenated in read order. -/
def Transcript.recordedList (t : Transcript) : List UInt8 :=
  t.log.toList.foldl (init := []) fun acc r => acc ++ r.2.data.toList

/-- The same, as a ByteArray. -/
def Transcript.recorded (t : Transcript) : Bytes :=
  ByteArray.mk (t.recordedList.toArray)

/-- The underlying array of `recorded` is the recorded list as an array. -/
@[simp] theorem Transcript.data_recorded (t : Transcript) :
    t.recorded.data = t.recordedList.toArray := rfl

/-- **The transcript-log tiling invariant.** -/
def Transcript.Tiled (t : Transcript) : Prop :=
  t.recordedList = t.buffer.data.toList.extract 0 t.pos

/-- The ByteArray spelling. -/
theorem Transcript.recorded_eq_extract (t : Transcript) :
    t.recorded = t.buffer.extract 0 t.pos ↔ t.Tiled := by
  -- Both directions pass through the underlying arrays and lists. Forward: apply `ByteArray.data`
  -- then `Array.toList` to the hypothesis and rewrite with `data_recorded`,
  -- `ByteArray.data_extract` and `Array.toList_extract`, which leaves exactly the list equation
  -- `Tiled`. Backward: rebuild the byte array with `ByteArray.ext`, write the extracted array as
  -- its list turned back into an array (`array_toList_toArray`), and rewrite with `Tiled`.
  constructor
  · intro h
    have h1 := congrArg ByteArray.data h
    rw [Transcript.data_recorded, ByteArray.data_extract] at h1
    have h2 := congrArg Array.toList h1
    rw [list_toArray_toList, Array.toList_extract] at h2
    exact h2
  · intro h
    apply ByteArray.ext
    rw [Transcript.data_recorded, ByteArray.data_extract]
    rw [← array_toList_toArray (a := t.buffer.data.extract 0 t.pos)]
    show t.recordedList.toArray = (t.buffer.data.extract 0 t.pos).toList.toArray
    rw [h, Array.toList_extract]

/-- The invariant sees three fields and nothing else. -/
theorem Transcript.Tiled.congr {x y : Transcript} (hl : x.log = y.log)
    (hb : x.buffer = y.buffer) (hp : x.pos = y.pos) (hx : x.Tiled) : y.Tiled := by
  unfold Transcript.Tiled Transcript.recordedList at *
  show y.log.toList.foldl (init := []) (fun acc r => acc ++ r.2.data.toList) = _
  rw [← hl, hx, hb, hp]

/-- Replacing the hasher state cannot touch the tiling. -/
theorem Transcript.Tiled.replaceState {t : Transcript} {s : Bytes} (ht : t.Tiled) :
    ({ t with state := s }).Tiled := ht

/-- A freshly initialised transcript is tiled: its log is empty and its cursor is at 0. -/
theorem Transcript.tiled_initFromBytes (bytes : Bytes) :
    (Transcript.initFromBytes bytes).Tiled := by
  show ([] : List UInt8) = bytes.data.toList.extract 0 0
  rw [List.extract_eq_take_drop]
  simp

/-- The hash-initialiser at Keccak is the byte-initialiser, definitionally. This is what lets
    `prepareMsgs` (which uses `initWithHash`) and `verifyNative` (which uses
    `initFromBytes`) execute literally the same run. -/
theorem Transcript.initWithHash_keccak (bytes : Bytes) :
    Transcript.initWithHash keccak256 bytes = Transcript.initFromBytes bytes := rfl

/-- A transcript freshly initialised with any hash is tiled, as for `initFromBytes`. -/
theorem Transcript.tiled_initWithHash (H : Bytes → H256) (bytes : Bytes) :
    (Transcript.initWithHash H bytes).Tiled := by
  show ([] : List UInt8) = bytes.data.toList.extract 0 0
  rw [List.extract_eq_take_drop]
  simp

/-- Absorbing a value keeps the tiling: `common` changes only the hasher state. -/
theorem Transcript.Tiled.common {T : Type} (h : Hashable T) {t : Transcript}
    (ht : t.Tiled) (input : T) : (t.common h input).Tiled := ht

/-- Squeezing keeps the tiling: `squeeze` changes only the hasher state. -/
theorem Transcript.Tiled.squeeze {t : Transcript} (ht : t.Tiled) :
    (t.squeeze).2.Tiled := by
  cases t with | mk st buf pos h log => exact Transcript.Tiled.replaceState ht

/-- Squeezing a challenge keeps the tiling, as for `squeeze`. -/
theorem Transcript.Tiled.squeezeChallenge {p : ℕ} [Fact (Nat.Prime p)]
    {t : Transcript} (ht : t.Tiled) : (t.squeezeChallenge (p := p)).2.Tiled := by
  cases t with | mk st buf pos h log => exact Transcript.Tiled.replaceState ht

/-- **The step.** A read that succeeds extends the tiling by exactly the repr it
    logged: the slice of the buffer at the old cursor position, of the hashable's width.
    This is `proofs/src/transcript/mod.rs:149-154` and `Transcript.read`
    (`Exec/Transcript.lean`). -/
theorem Transcript.Tiled.read {T : Type} (h : Hashable T) {t : Transcript} (ht : t.Tiled)
    {val : T} {t' : Transcript} (hrun : t.read h = .ok (val, t')) : t'.Tiled := by
  -- Case on the two places `read` can fail, `bytesTake` at the cursor and `readRepr?`; both `none`
  -- cases contradict `hrun`. On success `t'` is `common` (which leaves the log alone) of `t2`, the
  -- transcript with the cursor advanced by the width and the record pushed. `bytesTake` succeeding
  -- gives `pos + width ≤ size` and makes the record the buffer slice at the cursor (`hrepr`), and
  -- `list_extract_tile` glues the old prefix to that slice.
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
          let t2 : Transcript := { t with pos := t.pos + h.width, log := t.log.push (h.width, repr) }
          have key : t.read h = .ok (val', t2.common h val') := by
            simp only [Transcript.read, hbt, hrr]
            rfl
          have hpair : (val, t') = (val', t2.common h val') := by
            simpa using hrun.symm.trans key
          have hteq : t' = t2.common h val' := congrArg Prod.snd hpair
          subst hteq
          have hsize : t.pos + h.width ≤ t.buffer.size := by
            by_contra hne
            rw [bytesTake, ite_eq_right hne] at hbt
            cases hbt
          have hrepr : repr.data.toList =
              t.buffer.data.toList.extract t.pos (t.pos + h.width) := by
            rw [bytesTake, ite_eq_left hsize] at hbt
            cases hbt
            rw [Array.toList_extract]
          have hsing : ∀ (b : List UInt8), List.foldl (init := b)
              (fun acc r => acc ++ r.2.data.toList) [(h.width, repr)]
              = b ++ repr.data.toList := fun _ => rfl
          have hstep : t2.Tiled := by
            unfold Transcript.Tiled Transcript.recordedList at ht ⊢
            rw [Array.toList_push, List.foldl_append, hsing, hrepr, ht]
            exact list_extract_tile t.buffer.data.toList (by omega)
          exact Transcript.Tiled.common h hstep val'


/-- The companion of the step lemma: a successful read leaves the buffer alone. -/
theorem Transcript.read_ok_buffer {T : Type} (h : Hashable T) {t : Transcript}
    {val : T} {t' : Transcript} (hrun : t.read h = .ok (val, t')) : t'.buffer = t.buffer := by
  -- Same case split as `Transcript.Tiled.read`, on `bytesTake` then `readRepr?`; the failing cases
  -- contradict `hrun`. On success `t'` is a record update of `t` that does not set `buffer`, so
  -- `rfl` closes the goal.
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
          have key : t.read h = .ok (val', Transcript.common h ({ t with pos := t.pos + h.width, log := t.log.push (h.width, repr) }) val') := by
            simp only [Transcript.read, hbt, hrr]
          have hpair : (val, t') = (val', Transcript.common h ({ t with pos := t.pos + h.width, log := t.log.push (h.width, repr) }) val') := by
            simpa using hrun.symm.trans key
          have hteq : t' = Transcript.common h ({ t with pos := t.pos + h.width, log := t.log.push (h.width, repr) }) val' :=
            congrArg Prod.snd hpair
          rw [hteq]
          rfl

/-! ### The transfer predicate -/

/-- An action of the transcript monad that preserves the tiling invariant: from a tiled
    state, every run that succeeds leaves a tiled state over the same buffer. The buffer
    conjunct is what turns "tiles the consumed prefix of the final buffer" into "tiles the
    consumed prefix of the proof stream", which is the form decodeRust needs. Every
    construct the pipeline is built from has a closure lemma below, so proving an action
    Pres is a structural walk of its definition, not a re-derivation of the pipeline. -/
def Pres {α : Type} (m : TranscriptM α) : Prop :=
  ∀ (t t' : Transcript) (a : α), Transcript.Tiled t →
    m.run t = .ok (a, t') → Transcript.Tiled t' ∧ t'.buffer = t.buffer

/-- Injectivity of `Except.ok` on a value paired with a transcript. -/
private theorem ok_pair {α : Type} {A B : α × Transcript}
    (h : (Except.ok A : Except Fault (α × Transcript)) = .ok B) : A = B := by
  cases h; rfl

/-- Equal pairs have equal components. -/
private theorem pair_eq {α β : Type} {a a' : α} {b b' : β} (h : (a, b) = (a', b')) :
    a = a' ∧ b = b' := by
  cases h; exact ⟨rfl, rfl⟩

/-- Reading off `Pres`: a successful run from a tiled state ends in a tiled state. -/
theorem Pres.of_run {α : Type} {m : TranscriptM α} (hm : Pres m) {t t' : Transcript}
    {a : α} (ht : Transcript.Tiled t) (hrun : m.run t = .ok (a, t')) : Transcript.Tiled t' :=
  (hm t t' a ht hrun).1

/-- Reading off `Pres`: a successful run from a tiled state leaves the buffer unchanged. -/
theorem Pres.buffer {α : Type} {m : TranscriptM α} (hm : Pres m) {t t' : Transcript}
    {a : α} (ht : Transcript.Tiled t) (hrun : m.run t = .ok (a, t')) : t'.buffer = t.buffer :=
  (hm t t' a ht hrun).2

/-- `pure` preserves the tiling: it returns the state it was given. -/
theorem Pres.pure {α : Type} (x : α) : Pres (pure x : TranscriptM α) := by
  intro t t' a ht h
  obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair h)
  exact ⟨ht, rfl⟩

/-- A lifted `Except` value preserves the tiling: it fails or returns the state unchanged. -/
theorem Pres.lift {α : Type} (e : Except Fault α) : Pres (StateT.lift e) := by
  intro t t' a ht h
  cases e with
  | error _ => cases h
  | ok x =>
      obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair h)
      exact ⟨ht, rfl⟩

/-- `get` preserves the tiling: it returns the state it was given. -/
theorem Pres.get : Pres (StateT.get : TranscriptM Transcript) := by
  intro t t' a ht h
  obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair h)
  exact ⟨ht, rfl⟩

/-- `Pres` is closed under bind: if `m` and every continuation `f x` preserve the tiling, so does
    `m >>= f`. -/
theorem Pres.bind {α β : Type} {m : TranscriptM α} {f : α → TranscriptM β}
    (hm : Pres m) (hf : ∀ x, Pres (f x)) : Pres (m >>= f) := by
  -- The run of `m >>= f` is the `Except` bind of `m t` with the continuation. Case on `m t`: an
  -- error cannot produce `.ok`. On `.ok (a, t₁)`, `hm` gives `t₁` tiled over `t`'s buffer and `hf
  -- a` gives `t'` tiled over `t₁`'s buffer; chain the two buffer equalities.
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
          have hm' := hm t t₁ a ht hmt
          have hf' := hf a t₁ t' b hm'.1 h3
          exact ⟨hf'.1, hf'.2.trans hm'.2⟩

/-- `Pres` is closed under sequencing, the special case of `Pres.bind` that ignores the value. -/
theorem Pres.seq {α β : Type} {m : TranscriptM α} {n : TranscriptM β}
    (hm : Pres m) (hn : Pres n) : Pres (m >>= fun _ => n) :=
  Pres.bind hm (fun _ => hn)

/-- `Pres` is closed under `if`: each branch preserves the tiling, so the choice does. -/
theorem Pres.ite {α : Type} {c : Prop} [inst : Decidable c] {m n : TranscriptM α}
    (hm : Pres m) (hn : Pres n) : Pres (if c then m else n) := by
  split
  · exact hm
  · exact hn

/-- `Pres` is closed under mapping a function over the result. -/
theorem Pres.fmap {α β : Type} (g : α → β) {m : TranscriptM α} (hm : Pres m) :
    Pres (g <$> m) := by
  -- The run of `g <$> m` is `m t` with `g` applied to the value. Case on `m t`: an error cannot
  -- produce `.ok`; in the ok case the final state is `m`'s own, so `hm` applies directly.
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
          obtain ⟨h1, rfl⟩ := pair_eq (ok_pair h3)
          subst h1
          exact hm t t₁ a ht hrun

/-! #### Running the four transcript primitives -/

/-- On a state given field by field, running tmRead h is exactly reading h. The
    unfolding needs the explicit StateT delta rules: the StateT.run_* equation lemmas
    do not match the elaborated term (see the module docstring). -/
theorem tmRead_run_fields {T : Type} (h : Hashable T) (st buf : Bytes) (pos : Nat)
    (hash : Bytes → H256) (log : Array (Nat × Bytes)) :
    (tmRead h).run (Transcript.mk st buf pos hash log)
    = (Transcript.mk st buf pos hash log).read h := by
  -- Unfold both sides and the StateT/Except plumbing with the explicit delta set (the
  -- `StateT.run_*` lemmas do not match the elaborated term, see the module docstring). Both
  -- sides then branch on `bytesTake` and on `readRepr?`; case on each, and `simp only` closes
  -- every branch.
  unfold tmRead Transcript.read
  simp only [StateT.run, StateT.bind, StateT.get, StateT.set, StateT.lift, StateT.pure,
    Bind.bind, Pure.pure, Except.bind, Except.pure]
  cases hbt : bytesTake buf pos h.width with
  | none => simp only
  | some repr =>
      cases hrr : h.readRepr? repr with
      | none => simp only [hrr]
      | some val => simp only [hrr]

/-- On a state given field by field, running `tmReadN h n` is exactly `readN h n`. -/
theorem tmReadN_run_fields {T : Type} (h : Hashable T) (st buf : Bytes) (pos : Nat)
    (hash : Bytes → H256) (log : Array (Nat × Bytes)) (n : Nat) :
    (tmReadN h n).run (Transcript.mk st buf pos hash log)
    = (Transcript.mk st buf pos hash log).readN h n := by
  unfold tmReadN
  simp only [StateT.run, StateT.bind, StateT.get, StateT.set, StateT.lift, StateT.pure,
    Bind.bind, Pure.pure, Except.bind, Except.pure]
  cases hr : (Transcript.mk st buf pos hash log).readN h n with
  | error e => simp only
  | ok p => cases p with | mk vs t₂ => simp only

/-- On a state given field by field, running `tmCommon h input` absorbs `input` and returns unit. -/
theorem tmCommon_run_fields {T : Type} (h : Hashable T) (st buf : Bytes) (pos : Nat)
    (hash : Bytes → H256) (log : Array (Nat × Bytes)) (input : T) :
    (tmCommon h input).run (Transcript.mk st buf pos hash log)
    = .ok ((), (Transcript.mk st buf pos hash log).common h input) := rfl

/-- On a state given field by field, running `tmSqueezeChallenge` is exactly `squeezeChallenge`. -/
theorem tmSqueeze_run_fields {p : ℕ} [Fact (Nat.Prime p)] (st buf : Bytes) (pos : Nat)
    (hash : Bytes → H256) (log : Array (Nat × Bytes)) :
    (tmSqueezeChallenge (p := p)).run (Transcript.mk st buf pos hash log)
    = .ok ((Transcript.mk st buf pos hash log).squeezeChallenge (p := p).1,
          (Transcript.mk st buf pos hash log).squeezeChallenge (p := p).2) := by
  cases hs : Transcript.squeezeChallenge (p := p) (Transcript.mk st buf pos hash log) with
  | mk c t₂ => simp only [tmSqueezeChallenge, StateT.run, StateT.bind, StateT.get, StateT.set,
      StateT.pure, Bind.bind, Pure.pure, Except.bind, Except.pure, hs]

/-- A read of any hashable preserves the tiling (`Transcript.Tiled.read` and
    `Transcript.read_ok_buffer`). -/
theorem Pres.read {T : Type} (h : Hashable T) : Pres (tmRead h) := by
  intro s t' a ht hrun
  cases s with | mk st buf pos hash log =>
    rw [tmRead_run_fields h st buf pos hash log] at hrun
    refine ⟨Transcript.Tiled.read h ht hrun, Transcript.read_ok_buffer h hrun⟩

/-- read_n: n reads in order, the whole thing failing if any one fails (mod.rs:178-184). -/
theorem Transcript.Tiled.readN {T : Type} (h : Hashable T) {t : Transcript}
    (ht : t.Tiled) (n : Nat) {vs : Array T} {t' : Transcript}
    (hrun : t.readN h n = .ok (vs, t')) : t'.Tiled := by
  -- Generalise the loop `readN.go` over the counter, the accumulator and the transcript (`key`) and
  -- induct on the counter. Zero returns the state unchanged. In the successor case, case on the
  -- first `read`: an error contradicts the run, and a success is tiled by `Tiled.read`, after which
  -- the induction hypothesis handles the remaining reads. Apply `key` at the empty accumulator.
  have key : ∀ (n : Nat) (acc : Array T) (t : Transcript), Transcript.Tiled t →
      ∀ (vs : Array T) (t' : Transcript),
      Transcript.readN.go h t acc n = .ok (vs, t') → Transcript.Tiled t' := by
    intro n
    induction n with
    | zero =>
        intro acc t ht vs t' hrun
        simp only [Transcript.readN.go] at hrun
        obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair hrun)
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
                exact ih (acc.push v) t₂ (Transcript.Tiled.read h ht hread) vs t' hrun
  exact key n #[] t ht vs t' hrun

/-- The companion of readN: n successful reads leave the buffer alone. -/
theorem readN_ok_buffer {T : Type} (h : Hashable T) {t : Transcript} (n : Nat)
    {vs : Array T} {t' : Transcript} (hrun : t.readN h n = .ok (vs, t')) :
    t'.buffer = t.buffer := by
  -- As `Transcript.Tiled.readN`: generalise `readN.go` over counter, accumulator and transcript,
  -- induct on the counter, and chain `Transcript.read_ok_buffer` for the first read with the
  -- induction hypothesis for the rest.
  have key : ∀ (n : Nat) (acc : Array T) (t : Transcript) (vs : Array T) (t' : Transcript),
      Transcript.readN.go h t acc n = .ok (vs, t') → t'.buffer = t.buffer := by
    intro n
    induction n with
    | zero =>
        intro acc t vs t' hrun
        simp only [Transcript.readN.go] at hrun
        obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair hrun)
        rfl
    | succ n ih =>
        intro acc t vs t' hrun
        cases hread : Transcript.read h t with
        | error e =>
            simp only [hread, Transcript.readN.go] at hrun
            cases hrun
        | ok p =>
            cases p with
            | mk v t₂ =>
                simp only [hread, Transcript.readN.go] at hrun
                exact ((ih (acc.push v) t₂ vs t' hrun).trans (Transcript.read_ok_buffer h hread))
  exact key n #[] t vs t' hrun

/-- `n` reads of any hashable preserve the tiling. -/
theorem Pres.readN {T : Type} (h : Hashable T) (n : Nat) : Pres (tmReadN h n) := by
  intro s t' a ht hrun
  cases s with | mk st buf pos hash log =>
    rw [tmReadN_run_fields h st buf pos hash log n] at hrun
    refine ⟨Transcript.Tiled.readN h ht n hrun, readN_ok_buffer h n hrun⟩

/-- Absorbing a value preserves the tiling. -/
theorem Pres.common {T : Type} (h : Hashable T) (input : T) : Pres (tmCommon h input) := by
  intro s t' a ht hrun
  cases s with | mk st buf pos hash log =>
    rw [tmCommon_run_fields h st buf pos hash log input] at hrun
    obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair hrun)
    exact ⟨Transcript.Tiled.common h ht input, rfl⟩

/-- Squeezing a challenge preserves the tiling. -/
theorem Pres.squeezeChallenge {p : ℕ} [Fact (Nat.Prime p)] :
    Pres (tmSqueezeChallenge (p := p)) := by
  intro s t' a ht hrun
  cases s with | mk st buf pos hash log =>
    rw [tmSqueeze_run_fields (p := p) st buf pos hash log] at hrun
    obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair hrun)
    exact ⟨Transcript.Tiled.squeezeChallenge ht, rfl⟩

/-! ### Closure under the loops the pipeline uses -/

/-- A monadic left fold over a list preserves the tiling when every step does. -/
theorem Pres.listFoldlM {α β : Type} {f : β → α → TranscriptM β}
    (hf : ∀ b x, Pres (f b x)) :
    ∀ (l : List α) (init : β), Pres (List.foldlM (init := init) f l) := by
  intro l
  induction l with
  | nil => intro init; exact Pres.pure _
  | cons a t ih =>
      intro init
      rw [List.foldlM_cons]
      refine Pres.bind (hf init _) (fun b => ih b)

/-- A monadic map over a list preserves the tiling when every step does. -/
theorem Pres.listMapM {α β : Type} (l : List α) {f : α → TranscriptM β}
    (hf : ∀ x, Pres (f x)) : Pres (List.mapM f l) := by
  induction l with
  | nil => exact Pres.pure _
  | cons a t ih =>
      rw [List.mapM_cons]
      refine Pres.bind (hf _) (fun _ => ?_)
      refine Pres.bind ih (fun _ => Pres.pure _)

/-- A monadic left fold over an array preserves the tiling when every step does. -/
theorem Pres.arrayFoldlM {α β : Type} {f : β → α → TranscriptM β}
    (hf : ∀ b x, Pres (f b x)) (init : β) (as : Array α) :
    Pres (Array.foldlM (init := init) f as) := by
  rw [← Array.foldlM_toList]
  exact Pres.listFoldlM hf as.toList init

/-- A monadic map over an array preserves the tiling when every step does. -/
theorem Pres.arrayMapM {α β : Type} (as : Array α) {f : α → TranscriptM β}
    (hf : ∀ x, Pres (f x)) : Pres (Array.mapM f as) := by
  rw [Array.mapM_eq_foldlM]
  refine Pres.arrayFoldlM (fun bs a => Pres.fmap _ (hf a)) #[] as

/-- A `for` loop over a list preserves the tiling when every iteration does. -/
theorem Pres.listForIn {α β : Type} (l : List α) (init : β)
    {f : α → β → TranscriptM (ForInStep β)} (hf : ∀ x b, Pres (f x b)) :
    Pres (forIn l init f) := by
  classical
  rw [List.forIn_eq_foldlM]
  refine Pres.fmap _ (Pres.listFoldlM ?_ l (ForInStep.yield init))
  intro b x
  cases b with
  | yield b => exact hf x b
  | done b => exact Pres.pure _

/-- A `for` loop over an array preserves the tiling when every iteration does. -/
theorem Pres.arrayForIn {α β : Type} (as : Array α) (init : β)
    {f : α → β → TranscriptM (ForInStep β)} (hf : ∀ x b, Pres (f x b)) :
    Pres (forIn as init f) := by
  rw [← Array.forIn_toList]
  exact Pres.listForIn as.toList init hf

/-! ### Transfer: the leaf read sites -/

/-- Reading a lookup's multiplicity commitment preserves the tiling. -/
theorem pres_readMultiplicities {F : Type} {G₁ : Type} (argument : LogupChunkedArgument F)
    (h : Hashable G₁) : Pres (Logup.readMultiplicities argument h) := by
  unfold Logup.readMultiplicities
  refine Pres.bind (Pres.read _) (fun _ => Pres.pure _)

/-- Reading a trash argument's commitment preserves the tiling. -/
theorem pres_trashReadCommitted {F : Type} {G₁ : Type} (argument : TrashArgument F)
    (h : Hashable G₁) : Pres (Trash.readCommitted argument h) := by
  unfold Trash.readCommitted
  refine Pres.bind (Pres.read _) (fun _ => Pres.pure _)

/-- Reading a lookup's helper and accumulator commitments preserves the tiling. -/
theorem pres_readCommitment {G₁ : Type} (cm : Logup.CommittedMultiplicities G₁)
    (nbChunks : Nat) (h : Hashable G₁) : Pres (Logup.CommittedMultiplicities.readCommitment cm nbChunks h) := by
  unfold Logup.CommittedMultiplicities.readCommitment
  refine Pres.bind (Pres.readN _ _) (fun _ => ?_)
  refine Pres.bind (Pres.read _) (fun _ => Pres.pure _)

/-- Absorbing the verifying key preserves the tiling. -/
theorem pres_hashInto {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type} [Group G₁]
    [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (vk : VerifyingKey (Fr p) G₁) : Pres (VerifyingKey.hashInto vk) := by
  unfold VerifyingKey.hashInto
  exact Pres.common hashableFr vk.transcriptRepr

/-- Reading the permutation product commitments preserves the tiling. -/
theorem pres_permReadProductCommitments {G₁ : Type} (perm : PermutationArgument)
    (csDegree : Nat) (h : Hashable G₁) :
    Pres (Permutation.readProductCommitments perm csDegree h) := by
  unfold Permutation.readProductCommitments
  refine Pres.ite ?_ ?_
  · refine Pres.bind (Pres.readN _ _) (fun _ => Pres.pure _)
  · intro t t' a ht h
    cases h

/-- Reading the permutation verifying key's evaluations preserves the tiling. -/
theorem pres_permVKevaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (vk : Permutation.VerifyingKey G₁) :
    Pres (Permutation.VerifyingKey.evaluate (p := p) vk) := by
  unfold Permutation.VerifyingKey.evaluate
  refine Pres.bind (Pres.readN _ _) (fun _ => Pres.pure _)

/-- Reading the evaluations of the permutation product polynomials preserves the tiling. -/
theorem pres_permCommittedEvaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (coms : Permutation.Committed G₁) :
    Pres (Permutation.Committed.evaluate (p := p) coms) := by
  unfold Permutation.Committed.evaluate
  refine Pres.bind (Pres.listForIn (List.range coms.permutationProductCommitments.size)
      (#[] : Array (Permutation.SetEvaluated (Fr p))) (fun i s => ?_)) (fun _ => Pres.pure _)
  refine Pres.bind (Pres.read _) (fun _ => ?_)
  refine Pres.bind (Pres.read _) (fun _ => ?_)
  refine Pres.ite (Pres.bind (Pres.read _) (fun _ => Pres.pure _)) (Pres.pure _)

/-- Reading a lookup's evaluations preserves the tiling. -/
theorem pres_logupEvaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (coms : Logup.Committed G₁) : Pres (Logup.Committed.evaluate (p := p) coms) := by
  unfold Logup.Committed.evaluate
  refine Pres.bind (Pres.read _) (fun _ => ?_)
  refine Pres.bind (Pres.readN _ _) (fun _ => ?_)
  refine Pres.bind (Pres.read _) (fun _ => ?_)
  refine Pres.bind (Pres.read _) (fun _ => Pres.pure _)

/-- Reading a trash argument's evaluation preserves the tiling. -/
theorem pres_trashEvaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (coms : Trash.Committed G₁) : Pres (Trash.Committed.evaluate (p := p) coms) := by
  unfold Trash.Committed.evaluate
  refine Pres.bind (Pres.read _) (fun _ => Pres.pure _)

/-! ### Transfer: the KZG multi-open half -/

/-- Reading the evaluations of the dummy queries (KZG multi-open) preserves the tiling. -/
theorem pres_addDummies {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (queries : Array (VerifierQuery (Fr p) G₁)) :
    Pres (MultiPrepare.addDummies (G₂ := G₂) (Gₜ := Gₜ) g1 queries) := by
  -- `addDummies` is a `lift` producing the dummy list, then a `List.foldlM` over it. Each fold step
  -- is a scalar `read` followed by a lookup `qs[x.1]?`: case on the lookup; `none` is a thrown
  -- panic, which is `Pres.lift` of an error, and `some` is a `pure`.
  unfold MultiPrepare.addDummies
  refine Pres.bind (Pres.lift _) (fun dummies => ?_)
  refine Pres.listFoldlM (fun qs x => ?_) dummies queries
  refine Pres.bind (Pres.read _) (fun eval => ?_)
  cases hq : qs[x.1]? with
  | none =>
      show Pres (throw (Fault.panic "proofs/src/poly/kzg/mod.rs:349"))
      exact (Pres.lift (Except.error (Fault.panic "proofs/src/poly/kzg/mod.rs:349"))
        : Pres (throw (Fault.panic "proofs/src/poly/kzg/mod.rs:349")))
  | some o =>
      show Pres (pure (qs.push { point := x.2, commitmentLabel := o.commitmentLabel, commitment := o.commitment, eval := eval }))
      exact Pres.pure _

/-- Phase A of the KZG multi-open preparation preserves the tiling. -/
theorem pres_phaseA {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (dummyQueries : Bool) (queries : Array (VerifierQuery (Fr p) G₁)) :
    Pres (phaseA (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat dummyQueries queries) := by
  -- Split on the `dummyQueries` flag with `Pres.ite`. Both branches are the same chain of binds
  -- (the dummy-query step or `pure queries`, two challenge squeezes, two `lift`s, a final `pure`),
  -- each closed by its closure lemma.
  unfold phaseA
  refine Pres.ite (α := MultiPrepare.PhaseA (Fr p) G₁)
      (c := dummyQueries) ?_ ?_
  · refine Pres.bind (pres_addDummies g1 queries) (fun _ => ?_)
    refine Pres.bind Pres.squeezeChallenge (fun _ => ?_)
    refine Pres.bind Pres.squeezeChallenge (fun _ => ?_)
    refine Pres.bind (Pres.lift _) (fun _ => ?_)
    refine Pres.bind (Pres.lift _) (fun _ => Pres.pure _)
  · refine Pres.bind (Pres.pure queries) (fun _ => ?_)
    refine Pres.bind Pres.squeezeChallenge (fun _ => ?_)
    refine Pres.bind Pres.squeezeChallenge (fun _ => ?_)
    refine Pres.bind (Pres.lift _) (fun _ => ?_)
    refine Pres.bind (Pres.lift _) (fun _ => Pres.pure _)

/-- Phase B of the KZG multi-open preparation preserves the tiling. -/
theorem pres_phaseB {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (a : MultiPrepare.PhaseA (Fr p) G₁) :
    Pres (phaseB g1 fc feat a) := by
  unfold phaseB
  refine Pres.bind (Pres.read _) (fun _ => ?_)
  refine Pres.bind Pres.squeezeChallenge (fun _ => ?_)
  refine Pres.bind (Pres.listMapM (List.range a.qEvalSets.size) (fun _ => Pres.read _)) (fun _ => ?_)
  refine Pres.bind (Pres.lift _) (fun _ => Pres.pure _)

/-- Phase C of the KZG multi-open preparation preserves the tiling. -/
theorem pres_phaseC {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁) :
    Pres (phaseC (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat a b) := by
  unfold phaseC
  refine Pres.bind Pres.squeezeChallenge (fun _ => ?_)
  refine Pres.bind (Pres.lift _) (fun _ => ?_)
  refine Pres.bind (Pres.lift _) (fun _ => ?_)
  refine Pres.bind (Pres.read _) (fun _ => Pres.pure _)

/-- The whole KZG multi-open preparation preserves the tiling. -/
theorem pres_multiPrepare {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (dummyQueries : Bool) (queries : Array (VerifierQuery (Fr p) G₁)) :
    Pres (multiPrepare (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat dummyQueries queries) := by
  unfold multiPrepare
  refine Pres.bind (pres_phaseA g1 fc feat dummyQueries queries) (fun _ => ?_)
  refine Pres.bind (pres_phaseB g1 fc feat _) (fun _ => ?_)
  refine Pres.bind (pres_phaseC g1 fc feat _ _) (fun _ => Pres.pure _)

/-! ### transcript_log_concat -/

/-- **transcript_log_concat** - the log's reprs concatenate to the consumed transcript
    prefix.

    Stated for an arbitrary transcript action that preserves the invariant (every
    pipeline action does, by the transfer lemmas above), over the proof stream `pi` the
    transcript was initialised with. This is the fact `decodeRust` and `verifyMsgs`
    need: the messages `decodeRust` recovers are the log entries re-decoded, so their
    re-serialisation is the concatenation of the log reprs, which by this lemma is
    exactly the prefix of `pi` the pipeline consumed - and when `assertEmpty` has
    fired, all of `pi`.

    It is stated with `extract` rather than `take` because `ByteArray` has no `take`. -/
theorem transcript_log_concat {α : Type} {m : TranscriptM α} (hm : Pres m) (pi : Bytes)
    {a : α} {t : Transcript}
    (hrun : m.run (Transcript.initFromBytes pi) = .ok (a, t)) :
    t.recorded = pi.extract 0 t.pos := by
  have h1 : Transcript.Tiled t := Pres.of_run hm (Transcript.tiled_initFromBytes pi) hrun
  have h2 : t.buffer = pi := Pres.buffer hm (Transcript.tiled_initFromBytes pi) hrun
  rw [← Transcript.recorded_eq_extract] at h1
  rw [h1, h2]

/-- The same for a transcript initialised with an explicit hash, which is the
    `prepareMsgs` side of the codec equivalence. -/
theorem transcript_log_concat_hash {α : Type} {m : TranscriptM α} (hm : Pres m)
    (H : Bytes → H256) (pi : Bytes) {a : α} {t : Transcript}
    (hrun : m.run (Transcript.initWithHash H pi) = .ok (a, t)) :
    t.recorded = pi.extract 0 t.pos := by
  have h1 : Transcript.Tiled t := Pres.of_run hm (Transcript.tiled_initWithHash H pi) hrun
  have h2 : t.buffer = pi := Pres.buffer hm (Transcript.tiled_initWithHash H pi) hrun
  rw [← Transcript.recorded_eq_extract] at h1
  rw [h1, h2]

/-! ### Witnesses and refutations for the tiling -/

/-- The invariant can fail: a transcript whose cursor disagrees with its log is not
    tiled. This is the only shape it can fail at, and it is what makes the lemma say
    something. -/
theorem transcriptLogRefutesUntiled : ∃ t : Transcript, ¬ Transcript.Tiled t := by
  refine ⟨Transcript.mk Bytes.empty (natToBytesLE 7 4) 3 keccak256 #[], ?_⟩
  unfold Transcript.Tiled Transcript.recordedList
  decide

/-- Satisfiability, computed: one real read of a real buffer tiles exactly the consumed
    prefix. -/
def transcriptLogKat_tiles : Bool :=
  match (Transcript.initFromBytes (natToBytesLE 7 4)).read hashableU32 with
  | .ok (v, t) =>
      v == 7 && t.pos == 4 && t.recorded == natToBytesLE 7 4 &&
        t.recorded == t.buffer.extract 0 t.pos
  | .error _ => false

/-- Satisfiability over two reads: the concatenation is in read order. -/
def transcriptLogKat_twoReads : Bool :=
  match (Transcript.initFromBytes (natToBytesLE 7 4 ++ natToBytesLE 9 4)).read hashableU32 >>=
        (fun p => p.2.read hashableU32) with
  | .ok (v, t) =>
      v == 9 && t.pos == 8 && t.recorded == (natToBytesLE 7 4 ++ natToBytesLE 9 4) &&
        t.recorded == t.buffer.extract 0 t.pos
  | .error _ => false

/-- Falsifiability, computed: with a byte left unconsumed the concatenation is a strict
    prefix of the stream. Without this the lemma could be read as saying the log
    concatenates to the whole buffer, which is exactly what decodeRust's trailing-bytes
    check exists to reject. -/
def transcriptLogKat_strictPrefix : Bool :=
  match (Transcript.initFromBytes (natToBytesLE 7 4 ++ natToBytesLE 1 1)).read hashableU32 with
  | .ok (_, t) => t.recorded.size == 4 && t.buffer.size == 5 &&
      t.recorded ≠ t.buffer && t.recorded == t.buffer.extract 0 t.pos
  | .error _ => false

/-- Falsifiability of the invariant itself, computed: a hand-built transcript whose
    cursor disagrees with its log fails the tiling. -/
def transcriptLogKat_untiled : Bool :=
  let t : Transcript := Transcript.mk Bytes.empty (natToBytesLE 7 4) 3 keccak256 #[]
  !(t.recorded == t.buffer.extract 0 t.pos)

def transcriptLogKats_ok : Bool :=
  [ transcriptLogKat_tiles, transcriptLogKat_twoReads,
    transcriptLogKat_strictPrefix, transcriptLogKat_untiled ].all id

#guard transcriptLogKats_ok
/-! ### Transfer: the algebraic half -/

/-- A guard that throws in one branch preserves the invariant: the throwing branch never
    returns, and the other branch is the rest of the block. This is what 'if c then throw
    f' and 'unless c do throw f' desugar to in a do-block: the if wraps the continuation
    in both branches, so the continuation is proved once and passed twice. -/
theorem Pres.guard {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : Pres k) (h : α → Pres k) :
    Pres (if c then ((throw f : TranscriptM α) >>= fun _ => k) else k) :=
  Pres.ite (α := β) (c := c) (Pres.bind (Pres.lift (Except.error f)) h) hk

/-- The unless form: the throwing branch is the else one. -/
theorem Pres.guard' {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : Pres k) (h : α → Pres k) :
    Pres (if c then k else ((throw f : TranscriptM α) >>= fun _ => k)) :=
  Pres.ite (α := β) (c := c) hk (Pres.bind (Pres.lift (Except.error f)) h)

/-- Reading the fixed-column evaluations preserves the tiling. -/
theorem pres_readFixedEvals {p : ℕ} [Fact (Nat.Prime p)]
    (cs : ConstraintSystem (Fr p)) : Pres (Verifier.readFixedEvals (p := p) cs) := by
  -- `readFixedEvals` is a throwing guard (`Pres.guard`) over a continuation that reads the fixed
  -- evaluations with `readN` and then folds over the fixed queries, each step an `if` between a
  -- `lift` and a `pure`. The continuation is proved twice, once per argument of `Pres.guard`, by
  -- the same chain of closure lemmas.
  unfold Verifier.readFixedEvals
  apply Pres.guard
  · refine Pres.bind (Pres.readN _ _) (fun read => ?_)
    refine Pres.bind (Pres.listFoldlM (fun acc step => ?_)
        (List.zip (List.range cs.fixedQueries.size) cs.fixedQueries.toList) read.toList)
        (fun _ => Pres.pure _)
    refine Pres.ite (α := List (Fr p)) (c := cs.hasSimpleSelectorCol step.2.1.index)
      (Pres.lift _) (Pres.pure _)
  · intro z
    refine Pres.bind (Pres.readN _ _) (fun read => ?_)
    refine Pres.bind (Pres.listFoldlM (fun acc step => ?_)
        (List.zip (List.range cs.fixedQueries.size) cs.fixedQueries.toList) read.toList)
        (fun _ => Pres.pure _)
    refine Pres.ite (α := List (Fr p)) (c := cs.hasSimpleSelectorCol step.2.1.index)
      (Pres.lift _) (Pres.pure _)

/-- The single-hypothesis form of the two guards: the continuation is proved once, which
    is what makes parseTrace's three guards linear instead of exponential. -/
theorem Pres.guardWhen {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : Pres k) :
    Pres (if c then ((throw f : TranscriptM α) >>= fun _ => k) else k) :=
  Pres.ite (α := β) (c := c) (Pres.bind (Pres.lift (Except.error f)) (fun _ => hk)) hk

/-- The single-hypothesis form of `Pres.guard'`: the continuation is proved once. -/
theorem Pres.guardUnless {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : Pres k) :
    Pres (if c then k else ((throw f : TranscriptM α) >>= fun _ => k)) :=
  Pres.ite (α := β) (c := c) hk (Pres.bind (Pres.lift (Except.error f)) (fun _ => hk))

/-- Reading every evaluation the algebraic check needs preserves the tiling. -/
theorem pres_readAlgebra {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (g1 : G1Codec G₁) (feat : Features) (vk : VerifyingKey (Fr p) G₁)
    (permutations : Array (Permutation.Committed G₁))
    (lookups : Array (Array (Logup.Committed G₁)))
    (trashcans : Array (Array (Trash.Committed G₁)))
    (nbCommitted numProofs : Nat) (instances : Array (Array (Array (Fr p)))) :
    Pres (Verifier.readAlgebra (p := p) g1 feat vk permutations lookups trashcans
      nbCommitted numProofs instances) := by
  -- Walk the binds of `readAlgebra` in order with `Pres.bind`, closing each by its closure lemma:
  -- vanishing commitments (`readN`), a challenge, a `lift`, the instance evaluations (nested
  -- `listMapM`), the advice evaluations, then the fixed, permutation, lookup and trash evaluation
  -- lemmas. The one structured step is an instance query: a `read` if its column is committed, else
  -- a row lookup whose `none` arm is a thrown panic and whose `some` arm is a guarded `lift`.
  unfold Verifier.readAlgebra
  refine Pres.bind (Pres.readN _ _) (fun _ => ?_)
  refine Pres.bind Pres.squeezeChallenge (fun _ => ?_)
  refine Pres.bind (Pres.lift _) (fun _ => ?_)
  refine Pres.bind (Pres.listMapM instances.toList (fun row =>
      Pres.listMapM vk.cs.instanceQueries.toList (fun q => ?_))) (fun _ => ?_)
  · refine Pres.ite (α := Fr p) (c := q.1.index < nbCommitted) (Pres.read _) ?_
    dsimp only
    cases hq : row[q.1.index - nbCommitted]? with
    | none =>
        exact (Pres.lift (Except.error (Fault.panic "proofs/src/plonk/verifier.rs:366"))
          : Pres (throw (Fault.panic "proofs/src/plonk/verifier.rs:366")))
    | some col =>
        dsimp only
        apply Pres.guard'
        · exact Pres.lift _
        · intro z
          exact Pres.lift _
  refine Pres.bind (Pres.listMapM (List.range numProofs) (fun _ => Pres.readN _ _)) (fun _ => ?_)
  refine Pres.bind (pres_readFixedEvals vk.cs) (fun _ => ?_)
  refine Pres.bind (pres_permVKevaluate vk.permutation) (fun _ => ?_)
  refine Pres.bind (Pres.listMapM permutations.toList (fun pc =>
      pres_permCommittedEvaluate pc)) (fun _ => ?_)
  refine Pres.bind (Pres.listMapM lookups.toList (fun row =>
      Pres.listMapM row.toList (fun l => pres_logupEvaluate l))) (fun _ => ?_)
  refine Pres.bind (Pres.listMapM trashcans.toList (fun row =>
      Pres.listMapM row.toList (fun t => pres_trashEvaluate t))) (fun _ => Pres.pure _)


/-! ### The width condition on transcript log entries

    `decodeRust` (`Exec/Native.lean`) maps every log record by

        if rec.1 == wG1 then ... else if rec.1 == wFr then ... else none

    with `wG1 = (hashableG1 E.g1).width` and `wFr = (hashableFr (p := p)).width`.
    Because of the `else none` arm, if any verifier-path read logged a third width,
    `verifyNative` could accept while `decodeRust = none`, and the right-hand side of
    `verifyNative_iff_msgs_codec` would be empty: the equivalence would be false. So the
    width condition is needed by that theorem.

    The three `Hashable`s the tree defines have widths 32 (`hashableFr`, every `p`),
    `g1CompressedWidth` = 48 (`hashableG1`, every codec, so the codec parameter cannot move
    the width) and 4 (`hashableU32`). The condition is therefore that no verifier-path read
    uses `hashableU32`. It is stated as a predicate (`Transcript.LogWidths`), proved for the
    whole pipeline (`presWidths_prepare`), and the `hashableU32` case is refuted as a theorem
    (`hashableU32_not_allowed`).

    The `squeeze` hazard of the module docstring applies here: `Transcript.LogWidths.squeeze`
    is proved through `Transcript.LogWidths.replaceState`, with the new state a variable. -/

/-- A logged width `decodeRust` can dispatch on: a scalar repr, or a compressed G1
    point. Exactly the two arms of its `if` chain. -/
def Hashable.AllowedWidth {T : Type} (h : Hashable T) : Prop :=
  h.width = 32 ∨ h.width = g1CompressedWidth

/-- The three widths, pinned as theorems rather than as prose: 32 for every scalar
    field, `g1CompressedWidth` for every G1 codec (so no codec choice can move it),
    and 4 for the u32 reader that must never appear on the verifier path. -/
theorem hashableFr_width {p : ℕ} [Fact (Nat.Prime p)] :
    (hashableFr (p := p)).width = 32 := rfl

/-- The compressed-G1 reader has width `g1CompressedWidth`, whatever the codec. -/
theorem hashableG1_width {G₁ : Type} (c : G1Codec G₁) :
    (hashableG1 c).width = g1CompressedWidth := rfl

/-- The u32 reader has width 4. -/
theorem hashableU32_width : hashableU32.width = 4 := rfl

/-- The scalar reader's width is one the decoder dispatches on. -/
theorem hashableFr_allowed {p : ℕ} [Fact (Nat.Prime p)] :
    (hashableFr (p := p)).AllowedWidth := Or.inl rfl

/-- The compressed-G1 reader's width is one the decoder dispatches on, whatever the codec. -/
theorem hashableG1_allowed {G₁ : Type} (c : G1Codec G₁) :
    (hashableG1 c).AllowedWidth := Or.inr rfl

/-- `hashableU32` is the one reader whose width the decoder cannot dispatch on, which is
    why no verifier-path read may use it (docs/port-audit.md F12g: it is not on the
    verifier path). -/
theorem hashableU32_not_allowed : ¬ hashableU32.AllowedWidth := by
  intro h
  cases h with
  | inl h => exact absurd h (by decide)
  | inr h => exact absurd h (by decide)

/-- **The width condition.** Every width the transcript has logged is one the decoder
    dispatches on. -/
def Transcript.LogWidths (t : Transcript) : Prop :=
  ∀ rec ∈ t.log.toList, rec.1 = 32 ∨ rec.1 = g1CompressedWidth

/-- Replacing the hasher state cannot touch the logged widths - the same shape, and
    for the same reason, as `Transcript.Tiled.replaceState`. -/
theorem Transcript.LogWidths.replaceState {t : Transcript} {s : Bytes}
    (ht : t.LogWidths) : ({ t with state := s }).LogWidths := ht

/-- A freshly initialised transcript satisfies the width condition: its log is empty. -/
theorem Transcript.LogWidths.initFromBytes (bytes : Bytes) :
    (Transcript.initFromBytes bytes).LogWidths := by
  intro rec hmem
  simp [Transcript.initFromBytes] at hmem

/-- A transcript freshly initialised with any hash satisfies the width condition. -/
theorem Transcript.LogWidths.initWithHash (H : Bytes → H256) (bytes : Bytes) :
    (Transcript.initWithHash H bytes).LogWidths := by
  intro rec hmem
  simp [Transcript.initWithHash] at hmem

/-- Absorb logs nothing: only `Transcript.read` writes `log` (`Exec/Transcript.lean`). -/
theorem Transcript.LogWidths.common {T : Type} (h : Hashable T) {t : Transcript}
    (ht : t.LogWidths) (input : T) : (t.common h input).LogWidths := ht

/-- Squeezing keeps the width condition: `squeeze` changes only the hasher state. -/
theorem Transcript.LogWidths.squeeze {t : Transcript} (ht : t.LogWidths) :
    (t.squeeze).2.LogWidths := by
  cases t with | mk st buf pos h log => exact Transcript.LogWidths.replaceState ht

/-- Squeezing a challenge keeps the width condition. -/
theorem Transcript.LogWidths.squeezeChallenge {p : ℕ} [Fact (Nat.Prime p)]
    {t : Transcript} (ht : t.LogWidths) : (t.squeezeChallenge (p := p)).2.LogWidths := by
  cases t with | mk st buf pos h log => exact Transcript.LogWidths.replaceState ht

/-- **The step.** A successful read extends the logged widths by exactly the hashable
    it read, and by nothing else. This is the only place a width enters the log. -/
theorem Transcript.LogWidths.read {T : Type} (h : Hashable T) (hh : h.AllowedWidth)
    {t : Transcript} (ht : t.LogWidths) {val : T} {t' : Transcript}
    (hrun : t.read h = .ok (val, t')) : t'.LogWidths := by
  -- Same case split as `Transcript.Tiled.read`, on `bytesTake` then `readRepr?`, the failing cases
  -- contradicting `hrun`. On success the new log is the old one with one record pushed: a record of
  -- the old log is allowed by `ht`, and the new record has the hashable's width, allowed by `hh`.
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
          refine Transcript.LogWidths.common h ?_ val'
          intro rec hmem
          rw [Array.toList_push] at hmem
          rcases List.mem_append.mp hmem with hold | hnew
          · exact ht rec hold
          · rw [List.mem_singleton] at hnew
            cases hnew
            exact hh

/-- n reads in order log n allowed widths and nothing else. -/
theorem Transcript.LogWidths.readN {T : Type} (h : Hashable T) (hh : h.AllowedWidth)
    {t : Transcript} (ht : t.LogWidths) (n : Nat) {vs : Array T} {t' : Transcript}
    (hrun : t.readN h n = .ok (vs, t')) : t'.LogWidths := by
  -- As `Transcript.Tiled.readN`: generalise `readN.go` over counter, accumulator and transcript,
  -- induct on the counter, and use `Transcript.LogWidths.read` for the first read.
  have key : ∀ (n : Nat) (acc : Array T) (t : Transcript), Transcript.LogWidths t →
      ∀ (vs : Array T) (t' : Transcript),
      Transcript.readN.go h t acc n = .ok (vs, t') → Transcript.LogWidths t' := by
    intro n
    induction n with
    | zero =>
        intro acc t ht vs t' hrun
        simp only [Transcript.readN.go] at hrun
        obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair hrun)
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
                exact ih (acc.push v) t₂ (Transcript.LogWidths.read h hh ht hread) vs t' hrun
  exact key n #[] t ht vs t' hrun

/-- An action that never logs a width the decoder cannot dispatch on: the companion
    of `Pres`, and discharged by the same structural walk. `Pres` says where the
    cursor got to; this says what the decoder can read back. Neither implies the
    other, so the codec lemma needs both. -/
def PresWidths {T : Type} (m : TranscriptM T) : Prop :=
  ∀ (t t' : Transcript) (a : T), Transcript.LogWidths t →
    m.run t = .ok (a, t') → Transcript.LogWidths t'


/-! #### Closure: the same constructs `Pres` is closed under -/

/-- `pure` keeps the width condition. -/
theorem PresWidths.pure {T : Type} (x : T) : PresWidths (StateT.pure x : TranscriptM T) := by
  intro t t' a ht h
  obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair h)
  exact ht

/-- A lifted `Except` value keeps the width condition. -/
theorem PresWidths.lift {T : Type} (e : Except Fault T) : PresWidths (StateT.lift e) := by
  intro t t' a ht h
  cases e with
  | error _ => cases h
  | ok x =>
      obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair h)
      exact ht

/-- `get` keeps the width condition. -/
theorem PresWidths.get : PresWidths (StateT.get : TranscriptM Transcript) := by
  intro t t' a ht h
  obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair h)
  exact ht

/-- `PresWidths` is closed under bind. -/
theorem PresWidths.bind {α β : Type} {m : TranscriptM α} {f : α → TranscriptM β}
    (hm : PresWidths m) (hf : ∀ x, PresWidths (f x)) : PresWidths (m >>= f) := by
  -- As `Pres.bind` without the buffer: case on `m t`; an error cannot produce `.ok`, and on `.ok
  -- (a, t₁)` chain `hm` and `hf a`.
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

/-- `PresWidths` is closed under sequencing. -/
theorem PresWidths.seq {α β : Type} {m : TranscriptM α} {n : TranscriptM β}
    (hm : PresWidths m) (hn : PresWidths n) : PresWidths (m >>= fun _ => n) :=
  PresWidths.bind hm (fun _ => hn)

/-- `PresWidths` is closed under `if`. -/
theorem PresWidths.ite {α : Type} {c : Prop} [inst : Decidable c] {m n : TranscriptM α}
    (hm : PresWidths m) (hn : PresWidths n) : PresWidths (if c then m else n) := by
  split
  · exact hm
  · exact hn

/-- `PresWidths` is closed under mapping a function over the result. -/
theorem PresWidths.fmap {α β : Type} (g : α → β) {m : TranscriptM α} (hm : PresWidths m) :
    PresWidths (g <$> m) := by
  -- As `Pres.fmap`: case on `m t`; the error case cannot produce `.ok`, and in the ok case the
  -- final state is `m`'s own, so `hm` applies.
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
          obtain ⟨h1, rfl⟩ := pair_eq (ok_pair h3)
          subst h1
          exact hm t t₁ a ht hrun

/-- A guard that throws in one branch: the throwing arm never returns, so the
    continuation is proved once. Same shape as `Pres.guard`. -/
theorem PresWidths.guard {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : PresWidths k) (h : α → PresWidths k) :
    PresWidths (if c then ((throw f : TranscriptM α) >>= fun _ => k) else k) :=
  PresWidths.ite (α := β) (c := c) (PresWidths.bind (PresWidths.lift (Except.error f)) h) hk

/-- The unless form. -/
theorem PresWidths.guard' {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : PresWidths k) (h : α → PresWidths k) :
    PresWidths (if c then k else ((throw f : TranscriptM α) >>= fun _ => k)) :=
  PresWidths.ite (α := β) (c := c) hk (PresWidths.bind (PresWidths.lift (Except.error f)) h)

/-- A read of a hashable of allowed width keeps the width condition. -/
theorem PresWidths.read {T : Type} (h : Hashable T) (hh : h.AllowedWidth) :
    PresWidths (tmRead h) := by
  intro s t' a ht hrun
  cases s with
  | mk st buf pos hash log =>
      rw [tmRead_run_fields h st buf pos hash log] at hrun
      exact Transcript.LogWidths.read h hh ht hrun

/-- `n` reads of a hashable of allowed width keep the width condition. -/
theorem PresWidths.readN {T : Type} (h : Hashable T) (hh : h.AllowedWidth) (n : Nat) :
    PresWidths (tmReadN h n) := by
  intro s t' a ht hrun
  cases s with
  | mk st buf pos hash log =>
      rw [tmReadN_run_fields h st buf pos hash log n] at hrun
      exact Transcript.LogWidths.readN h hh ht n hrun

/-- Absorbing a value keeps the width condition. -/
theorem PresWidths.common {T : Type} (h : Hashable T) (input : T) :
    PresWidths (tmCommon h input) := by
  intro s t' a ht hrun
  cases s with
  | mk st buf pos hash log =>
      rw [tmCommon_run_fields h st buf pos hash log input] at hrun
      obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair hrun)
      exact Transcript.LogWidths.common h ht input

/-- Squeezing a challenge keeps the width condition. -/
theorem PresWidths.squeezeChallenge {p : ℕ} [Fact (Nat.Prime p)] :
    PresWidths (tmSqueezeChallenge (p := p)) := by
  intro s t' a ht hrun
  cases s with
  | mk st buf pos hash log =>
      rw [tmSqueeze_run_fields (p := p) st buf pos hash log] at hrun
      obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair hrun)
      exact Transcript.LogWidths.squeezeChallenge ht

/-- A monadic left fold over a list keeps the width condition when every step does. -/
theorem PresWidths.listFoldlM {α β : Type} {f : β → α → TranscriptM β}
    (hf : ∀ b x, PresWidths (f b x)) :
    ∀ (l : List α) (init : β), PresWidths (List.foldlM (init := init) f l) := by
  intro l
  induction l with
  | nil => intro init; exact PresWidths.pure _
  | cons a t ih =>
      intro init
      rw [List.foldlM_cons]
      refine PresWidths.bind (hf init _) (fun b => ih b)

/-- A monadic map over a list keeps the width condition when every step does. -/
theorem PresWidths.listMapM {α β : Type} (l : List α) {f : α → TranscriptM β}
    (hf : ∀ x, PresWidths (f x)) : PresWidths (List.mapM f l) := by
  induction l with
  | nil => exact PresWidths.pure _
  | cons a t ih =>
      rw [List.mapM_cons]
      refine PresWidths.bind (hf _) (fun _ => ?_)
      refine PresWidths.bind ih (fun _ => PresWidths.pure _)

/-- A monadic left fold over an array keeps the width condition when every step does. -/
theorem PresWidths.arrayFoldlM {α β : Type} {f : β → α → TranscriptM β}
    (hf : ∀ b x, PresWidths (f b x)) (init : β) (as : Array α) :
    PresWidths (Array.foldlM (init := init) f as) := by
  rw [← Array.foldlM_toList]
  exact PresWidths.listFoldlM hf as.toList init

/-- A monadic map over an array keeps the width condition when every step does. -/
theorem PresWidths.arrayMapM {α β : Type} (as : Array α) {f : α → TranscriptM β}
    (hf : ∀ x, PresWidths (f x)) : PresWidths (Array.mapM f as) := by
  rw [Array.mapM_eq_foldlM]
  refine PresWidths.arrayFoldlM (fun bs a => PresWidths.fmap _ (hf a)) #[] as

/-- A `for` loop over a list keeps the width condition when every iteration does. -/
theorem PresWidths.listForIn {α β : Type} (l : List α) (init : β)
    {f : α → β → TranscriptM (ForInStep β)} (hf : ∀ x b, PresWidths (f x b)) :
    PresWidths (forIn l init f) := by
  classical
  rw [List.forIn_eq_foldlM]
  refine PresWidths.fmap _ (PresWidths.listFoldlM ?_ l (ForInStep.yield init))
  intro b x
  cases b with
  | yield b => exact hf x b
  | done b => exact PresWidths.pure _

/-- A `for` loop over an array keeps the width condition when every iteration does. -/
theorem PresWidths.arrayForIn {α β : Type} (as : Array α) (init : β)
    {f : α → β → TranscriptM (ForInStep β)} (hf : ∀ x b, PresWidths (f x b)) :
    PresWidths (forIn as init f) := by
  rw [← Array.forIn_toList]
  exact PresWidths.listForIn as.toList init hf


/-! #### Transfer: the same pipeline definitions `Pres` reaches

    Every definition below is one whose `Pres` lemma is above; the width proof is the same
    structural walk with the hashable named, because the width hypothesis has to be
    discharged and `Pres` never needed it. `Verifier.parseTrace` and
    `Verifier.verifyAlgebraicConstraints` are walked in their own section below.
    Where a read site takes its hashable as a parameter
    (`Logup.readMultiplicities argument h`), the lemma carries `h.AllowedWidth` rather than
    proving it, because the caller decides. On the verifier path every such caller passes
    `hashableG1`, whose width is 48 for every codec (`hashableG1_allowed`), so the hypothesis
    is discharged at the call site without knowing the codec. -/

/-- Reading a lookup's multiplicity commitment with a reader of allowed width keeps the width
    condition. -/
theorem PresWidths.readMultiplicities {F : Type} {G₁ : Type}
    (argument : LogupChunkedArgument F) (h : Hashable G₁) (hh : h.AllowedWidth) :
    PresWidths (Logup.readMultiplicities argument h) := by
  unfold Logup.readMultiplicities
  refine PresWidths.bind (PresWidths.read h hh) (fun _ => PresWidths.pure _)

/-- Reading a trash argument's commitment with a reader of allowed width keeps the width
    condition. -/
theorem PresWidths.trashReadCommitted {F : Type} {G₁ : Type}
    (argument : TrashArgument F) (h : Hashable G₁) (hh : h.AllowedWidth) :
    PresWidths (Trash.readCommitted argument h) := by
  unfold Trash.readCommitted
  refine PresWidths.bind (PresWidths.read h hh) (fun _ => PresWidths.pure _)

/-- Reading a lookup's commitments with a reader of allowed width keeps the width condition. -/
theorem PresWidths.readCommitment {G₁ : Type}
    (cm : Logup.CommittedMultiplicities G₁) (nbChunks : Nat) (h : Hashable G₁)
    (hh : h.AllowedWidth) :
    PresWidths (Logup.CommittedMultiplicities.readCommitment cm nbChunks h) := by
  unfold Logup.CommittedMultiplicities.readCommitment
  refine PresWidths.bind (PresWidths.readN h hh _) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.read h hh) (fun _ => PresWidths.pure _)

/-- Absorbing the verifying key keeps the width condition. -/
theorem PresWidths.hashInto {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type} [Group G₁]
    [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (vk : VerifyingKey (Fr p) G₁) : PresWidths (VerifyingKey.hashInto vk) := by
  unfold VerifyingKey.hashInto
  exact PresWidths.common hashableFr vk.transcriptRepr

/-- Reading the permutation product commitments with a reader of allowed width keeps the width
    condition. -/
theorem PresWidths.permReadProductCommitments {G₁ : Type} (perm : PermutationArgument)
    (csDegree : Nat) (h : Hashable G₁) (hh : h.AllowedWidth) :
    PresWidths (Permutation.readProductCommitments perm csDegree h) := by
  unfold Permutation.readProductCommitments
  refine PresWidths.ite ?_ ?_
  · refine PresWidths.bind (PresWidths.readN h hh _) (fun _ => PresWidths.pure _)
  · intro t t' a ht h
    cases h

/-- Reading the permutation verifying key's evaluations keeps the width condition. -/
theorem PresWidths.permVKevaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (vk : Permutation.VerifyingKey G₁) :
    PresWidths (Permutation.VerifyingKey.evaluate (p := p) vk) := by
  unfold Permutation.VerifyingKey.evaluate
  refine PresWidths.bind
    (PresWidths.readN (hashableFr (p := p)) hashableFr_allowed _) (fun _ => PresWidths.pure _)

/-- Reading the evaluations of the permutation product polynomials keeps the width condition. -/
theorem PresWidths.permCommittedEvaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (coms : Permutation.Committed G₁) :
    PresWidths (Permutation.Committed.evaluate (p := p) coms) := by
  unfold Permutation.Committed.evaluate
  refine PresWidths.bind (PresWidths.listForIn (List.range coms.permutationProductCommitments.size)
      (#[] : Array (Permutation.SetEvaluated (Fr p))) (fun i s => ?_)) (fun _ => PresWidths.pure _)
  refine PresWidths.bind (PresWidths.read (hashableFr (p := p)) hashableFr_allowed) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.read (hashableFr (p := p)) hashableFr_allowed) (fun _ => ?_)
  refine PresWidths.ite
      (PresWidths.bind (PresWidths.read (hashableFr (p := p)) hashableFr_allowed)
        (fun _ => PresWidths.pure _)) (PresWidths.pure _)

/-- Reading a lookup's evaluations keeps the width condition. -/
theorem PresWidths.logupEvaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (coms : Logup.Committed G₁) : PresWidths (Logup.Committed.evaluate (p := p) coms) := by
  unfold Logup.Committed.evaluate
  refine PresWidths.bind (PresWidths.read (hashableFr (p := p)) hashableFr_allowed) (fun _ => ?_)
  refine PresWidths.bind
    (PresWidths.readN (hashableFr (p := p)) hashableFr_allowed _) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.read (hashableFr (p := p)) hashableFr_allowed) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.read (hashableFr (p := p)) hashableFr_allowed)
    (fun _ => PresWidths.pure _)

/-- Reading a trash argument's evaluation keeps the width condition. -/
theorem PresWidths.trashEvaluate {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (coms : Trash.Committed G₁) : PresWidths (Trash.Committed.evaluate (p := p) coms) := by
  unfold Trash.Committed.evaluate
  refine PresWidths.bind (PresWidths.read (hashableFr (p := p)) hashableFr_allowed)
    (fun _ => PresWidths.pure _)

/-- Reading the evaluations of the dummy queries keeps the width condition. -/
theorem PresWidths.addDummies {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (queries : Array (VerifierQuery (Fr p) G₁)) :
    PresWidths (MultiPrepare.addDummies (G₂ := G₂) (Gₜ := Gₜ) g1 queries) := by
  -- As `pres_addDummies`: a `lift`, then a fold whose step is a scalar read (allowed by
  -- `hashableFr_allowed`) followed by a lookup whose `none` arm is a thrown panic and whose `some`
  -- arm is a `pure`.
  unfold MultiPrepare.addDummies
  refine PresWidths.bind (PresWidths.lift _) (fun dummies => ?_)
  refine PresWidths.listFoldlM (fun qs x => ?_) dummies queries
  refine PresWidths.bind (PresWidths.read (hashableFr (p := p)) hashableFr_allowed)
    (fun eval => ?_)
  cases hq : qs[x.1]? with
  | none =>
      show PresWidths (throw (Fault.panic "proofs/src/poly/kzg/mod.rs:349"))
      exact (PresWidths.lift (Except.error (Fault.panic "proofs/src/poly/kzg/mod.rs:349"))
        : PresWidths (throw (Fault.panic "proofs/src/poly/kzg/mod.rs:349")))
  | some o =>
      exact PresWidths.pure _

/-- Phase A of the KZG multi-open preparation keeps the width condition. -/
theorem PresWidths.phaseA {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (dummyQueries : Bool) (queries : Array (VerifierQuery (Fr p) G₁)) :
    PresWidths (phaseA (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat dummyQueries queries) := by
  -- As `pres_phaseA`: split on `dummyQueries` and close both chains of binds by the closure lemmas.
  unfold Midfall.Halo2.phaseA
  refine PresWidths.ite (α := MultiPrepare.PhaseA (Fr p) G₁)
      (c := dummyQueries) ?_ ?_
  · refine PresWidths.bind (PresWidths.addDummies g1 queries) (fun _ => ?_)
    refine PresWidths.bind PresWidths.squeezeChallenge (fun _ => ?_)
    refine PresWidths.bind PresWidths.squeezeChallenge (fun _ => ?_)
    refine PresWidths.bind (PresWidths.lift _) (fun _ => ?_)
    refine PresWidths.bind (PresWidths.lift _) (fun _ => PresWidths.pure _)
  · refine PresWidths.bind (PresWidths.pure queries) (fun _ => ?_)
    refine PresWidths.bind PresWidths.squeezeChallenge (fun _ => ?_)
    refine PresWidths.bind PresWidths.squeezeChallenge (fun _ => ?_)
    refine PresWidths.bind (PresWidths.lift _) (fun _ => ?_)
    refine PresWidths.bind (PresWidths.lift _) (fun _ => PresWidths.pure _)

/-- Phase B of the KZG multi-open preparation keeps the width condition. -/
theorem PresWidths.phaseB {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (a : MultiPrepare.PhaseA (Fr p) G₁) :
    PresWidths (phaseB g1 fc feat a) := by
  unfold Midfall.Halo2.phaseB
  refine PresWidths.bind (PresWidths.read (hashableG1 g1) (hashableG1_allowed g1)) (fun _ => ?_)
  refine PresWidths.bind PresWidths.squeezeChallenge (fun _ => ?_)
  refine PresWidths.bind (PresWidths.listMapM (List.range a.qEvalSets.size)
      (fun _ => PresWidths.read (hashableFr (p := p)) hashableFr_allowed)) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.lift _) (fun _ => PresWidths.pure _)

/-- Phase C of the KZG multi-open preparation keeps the width condition. -/
theorem PresWidths.phaseC {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁) :
    PresWidths (phaseC (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat a b) := by
  unfold Midfall.Halo2.phaseC
  refine PresWidths.bind PresWidths.squeezeChallenge (fun _ => ?_)
  refine PresWidths.bind (PresWidths.lift _) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.lift _) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.read (hashableG1 g1) (hashableG1_allowed g1))
    (fun _ => PresWidths.pure _)

/-- The whole KZG multi-open preparation keeps the width condition. -/
theorem PresWidths.multiPrepare {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (dummyQueries : Bool) (queries : Array (VerifierQuery (Fr p) G₁)) :
    PresWidths (multiPrepare (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat dummyQueries
      queries) := by
  unfold Midfall.Halo2.multiPrepare
  refine PresWidths.bind (PresWidths.phaseA g1 fc feat dummyQueries queries)
    (fun _ => ?_)
  refine PresWidths.bind (PresWidths.phaseB g1 fc feat _) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.phaseC g1 fc feat _ _) (fun _ => PresWidths.pure _)


/-- Reading the fixed-column evaluations keeps the width condition. -/
theorem PresWidths.readFixedEvals {p : ℕ} [Fact (Nat.Prime p)]
    (cs : ConstraintSystem (Fr p)) :
    PresWidths (Verifier.readFixedEvals (p := p) cs) := by
  -- As `pres_readFixedEvals`: the guard's continuation, proved for both arguments of
  -- `PresWidths.guard`, is a scalar `readN` (allowed by `hashableFr_allowed`) then a fold of
  -- `lift`/`pure` steps.
  unfold Verifier.readFixedEvals
  apply PresWidths.guard
  · refine PresWidths.bind
      (PresWidths.readN (hashableFr (p := p)) hashableFr_allowed _) (fun read => ?_)
    refine PresWidths.bind (PresWidths.listFoldlM (fun acc step => ?_)
        (List.zip (List.range cs.fixedQueries.size) cs.fixedQueries.toList) read.toList)
        (fun _ => PresWidths.pure _)
    refine PresWidths.ite (α := List (Fr p)) (c := cs.hasSimpleSelectorCol step.2.1.index)
      (PresWidths.lift _) (PresWidths.pure _)
  · intro z
    refine PresWidths.bind
      (PresWidths.readN (hashableFr (p := p)) hashableFr_allowed _) (fun read => ?_)
    refine PresWidths.bind (PresWidths.listFoldlM (fun acc step => ?_)
        (List.zip (List.range cs.fixedQueries.size) cs.fixedQueries.toList) read.toList)
        (fun _ => PresWidths.pure _)
    refine PresWidths.ite (α := List (Fr p)) (c := cs.hasSimpleSelectorCol step.2.1.index)
      (PresWidths.lift _) (PresWidths.pure _)

/-- Reading every evaluation the algebraic check needs keeps the width condition. -/
theorem PresWidths.readAlgebra {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}
    (g1 : G1Codec G₁) (feat : Features) (vk : VerifyingKey (Fr p) G₁)
    (permutations : Array (Permutation.Committed G₁))
    (lookups : Array (Array (Logup.Committed G₁)))
    (trashcans : Array (Array (Trash.Committed G₁)))
    (nbCommitted numProofs : Nat) (instances : Array (Array (Array (Fr p)))) :
    PresWidths (Verifier.readAlgebra (p := p) g1 feat vk permutations lookups trashcans
      nbCommitted numProofs instances) := by
  -- As `pres_readAlgebra`, step for step, with each read's width discharged by `hashableG1_allowed`
  -- (the vanishing commitments) or `hashableFr_allowed` (every evaluation).
  unfold Verifier.readAlgebra
  refine PresWidths.bind
    (PresWidths.readN (hashableG1 g1) (hashableG1_allowed g1) _) (fun _ => ?_)
  refine PresWidths.bind PresWidths.squeezeChallenge (fun _ => ?_)
  refine PresWidths.bind (PresWidths.lift _) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.listMapM instances.toList (fun row =>
      PresWidths.listMapM vk.cs.instanceQueries.toList (fun q => ?_))) (fun _ => ?_)
  · refine PresWidths.ite (α := Fr p) (c := q.1.index < nbCommitted)
      (PresWidths.read (hashableFr (p := p)) hashableFr_allowed) ?_
    dsimp only
    cases hq : row[q.1.index - nbCommitted]? with
    | none =>
        exact (PresWidths.lift (Except.error (Fault.panic "proofs/src/plonk/verifier.rs:366"))
          : PresWidths (throw (Fault.panic "proofs/src/plonk/verifier.rs:366")))
    | some col =>
        dsimp only
        apply PresWidths.guard'
        · exact PresWidths.lift _
        · intro z
          exact PresWidths.lift _
  refine PresWidths.bind (PresWidths.listMapM (List.range numProofs)
      (fun _ => PresWidths.readN (hashableFr (p := p)) hashableFr_allowed _)) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.readFixedEvals vk.cs) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.permVKevaluate vk.permutation) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.listMapM permutations.toList (fun pc =>
      PresWidths.permCommittedEvaluate pc)) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.listMapM lookups.toList (fun row =>
      PresWidths.listMapM row.toList (fun l => PresWidths.logupEvaluate l))) (fun _ => ?_)
  refine PresWidths.bind (PresWidths.listMapM trashcans.toList (fun row =>
      PresWidths.listMapM row.toList (fun t => PresWidths.trashEvaluate t)))
      (fun _ => PresWidths.pure _)


/-! #### The consequence `decodeRust` needs, with witnesses and refutations -/

/-- **The width condition in the form `decodeRust` consumes it.** Its map over the log is
    `if rec.1 == wG1 then ... else if rec.1 == wFr then ... else none`. If every logged
    width is 32 or `g1CompressedWidth`, the third arm is unreachable: the three-arm
    dispatch is the two-arm one, record by record. So a proof of `PresWidths` for the
    whole pipeline is what turns "the log tiles the consumed prefix"
    (`transcript_log_concat` above) into "the messages `decodeRust` returns re-serialise to
    that prefix". -/
theorem widthDispatch_exhaustive {T : Type} (f g : Bytes → Option T) (rec : Nat × Bytes)
    (h : rec.1 = 32 ∨ rec.1 = g1CompressedWidth) :
    (if rec.1 == g1CompressedWidth then f rec.2
      else if rec.1 == 32 then g rec.2 else none) =
      (if rec.1 == g1CompressedWidth then f rec.2 else g rec.2) := by
  cases h with
  | inl h32 => rw [h32]; rfl
  | inr h48 => rw [h48]; rfl

/-- The whole-log form: with every width allowed, `decodeRust` can fail on a record only
    if that record's own decoder fails - never on the width test. -/
theorem widthDispatch_exhaustive_list {T : Type} (f g : Bytes → Option T)
    (l : List (Nat × Bytes)) (h : ∀ rec ∈ l, rec.1 = 32 ∨ rec.1 = g1CompressedWidth) :
    l.mapM (fun rec => if rec.1 == g1CompressedWidth then f rec.2
        else if rec.1 == 32 then g rec.2 else none)
      = l.mapM (fun rec => if rec.1 == g1CompressedWidth then f rec.2 else g rec.2) := by
  induction l with
  | nil => rfl
  | cons a t ih =>
      rw [List.mapM_cons, List.mapM_cons,
        widthDispatch_exhaustive f g a (h a List.mem_cons_self),
        ih (fun rec hmem => h rec (List.mem_cons_of_mem a hmem))]

/-- Refutation: the third arm is not decoration. A record of the width a real
    `hashableU32` read logs is dropped by the dispatch even though the read succeeded, which
    is how `verifyNative` could accept while `decodeRust` is `none`, and so how the
    equivalence `verifyNative_iff_msgs_codec` would be false without the width condition. -/
theorem widthDispatch_refutesOtherWidth :
    ∃ (rec : Nat × Bytes),
      (if rec.1 == g1CompressedWidth then (some 1 : Option Nat)
        else if rec.1 == 32 then some 2 else none) = none ∧
      rec.1 = hashableU32.width ∧ rec.1 ≠ 32 ∧ rec.1 ≠ g1CompressedWidth := by
  refine ⟨(hashableU32.width, Bytes.empty), rfl, rfl, by decide, by decide⟩

/-- Refutation: the width condition can fail, and it fails at the
    shape a real read produces - one logged record, of width 4. -/
theorem transcriptLogWidths_refutesU32Read :
    ∃ (t : Transcript), ¬ Transcript.LogWidths t := by
  refine ⟨Transcript.mk Bytes.empty (natToBytesLE 7 4) 4 keccak256
      #[(hashableU32.width, natToBytesLE 7 4)], ?_⟩
  intro h
  have h1 : hashableU32.width = 32 ∨ hashableU32.width = g1CompressedWidth :=
    h (hashableU32.width, natToBytesLE 7 4) (by simp)
  exact hashableU32_not_allowed h1

/-- A toy G1 codec for the width checks: it accepts exactly the 48-byte strings, so the
    read succeeds and the width it logs is the codec-independent `g1CompressedWidth`, which
    is the point: no choice of codec can move a G1 read off 48. -/
def widthKatCodec : G1Codec Nat where
  ofCompressed? := fun b => if b.size == 48 then some 1 else none
  toCompressed := fun _ => natToBytesLE 1 48
  toEip := fun _ => natToBytesLE 1 128
  ofEip? := fun _ => none

local instance fact17logw : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- Witness: the condition is inhabited (an empty log
    satisfies it), and both verifier-path readers preserve it - the scalar reader for
    every field and the compressed-G1 reader for every codec. -/
theorem transcriptLogWidths_witness (bytes : Bytes) :
    Transcript.LogWidths (Transcript.initFromBytes bytes) ∧
      PresWidths (tmRead (hashableFr (p := 17))) ∧
      PresWidths (tmRead (hashableG1 widthKatCodec)) ∧
      PresWidths (tmReadN (hashableFr (p := 17)) 3) :=
  ⟨Transcript.LogWidths.initFromBytes bytes,
   PresWidths.read (hashableFr (p := 17)) hashableFr_allowed,
   PresWidths.read (hashableG1 widthKatCodec) (hashableG1_allowed widthKatCodec),
   PresWidths.readN (hashableFr (p := 17)) hashableFr_allowed 3⟩

/-- Witness, computed: real reads of real buffers log exactly the widths the
    decoder dispatches on, in read order, and the cursor advances by the same amounts. The
    last conjunct is the falsification, computed: the u32 reader logs 4, which is neither. -/
def transcriptLogWidthsKats_ok : Bool :=
  (match (Transcript.initFromBytes (frToRepr (p := 17) (5 : Fr 17))).read
        (hashableFr (p := 17)) with
   | .ok (_, t) => t.log.toList.map (fun r => r.1) == [32] && t.pos == 32
   | .error _ => false) &&
  (match (Transcript.initFromBytes (natToBytesLE 1 48)).read (hashableG1 widthKatCodec) with
   | .ok (_, t) => t.log.toList.map (fun r => r.1) == [g1CompressedWidth] &&
       t.pos == g1CompressedWidth
   | .error _ => false) &&
  (let buf := frToRepr (p := 17) (5 : Fr 17) ++ natToBytesLE 1 48
   match ((Transcript.initFromBytes buf).read (hashableFr (p := 17)) >>=
          fun p => p.2.read (hashableG1 widthKatCodec)) with
   | .ok (_, t) =>
       t.log.toList.map (fun r => r.1) == [32, g1CompressedWidth] &&
         t.pos == 32 + g1CompressedWidth &&
         (List.mapM (fun rec =>
             if rec.1 == g1CompressedWidth then some 1
             else if rec.1 == 32 then some 2 else none) t.log.toList).isSome
   | .error _ => false) &&
  (match (Transcript.initFromBytes (natToBytesLE 7 4)).read hashableU32 with
   | .ok (_, t) =>
       t.log.toList.map (fun r => r.1) == [hashableU32.width] &&
         (List.mapM (fun rec =>
             if rec.1 == g1CompressedWidth then some 1
             else if rec.1 == 32 then some 2 else none) t.log.toList) == none
   | .error _ => false) &&
  (g1CompressedWidth == 48) && (hashableU32.width == 4)

#guard transcriptLogWidthsKats_ok
/-! ### The fold lemma: `decodeRust`'s messages re-encode to the log

    The link between `transcript_log_concat` and `verifyNative_iff_msgs_codec`.
    `decodeRust` (`Exec/Native.lean`) turns the transcript log into messages by a
    per-record `List.mapM`; `prepareMsgs` turns messages back into bytes by a `foldl` of
    `ByteArray.append` over `msgWire`; `Transcript.recorded` is a `foldl` over
    `Array.toList` inside `Transcript.recordedList`. These are three different folds, and
    the round trip through them is the identity record by record, each half from a different
    source: the scalar arm from `Midfall.Assumptions.frOfRepr_frToRepr_bytes`
    (`Midfall/Spec/Assumptions/Codec.lean`), the G1 arm from the codec law
    `compressedRoundtrip` (the only codec law the statement carries), and the third arm is
    dead by `widthDispatch_exhaustive`.

    The `squeeze` hazard of the module docstring is avoided: nothing below reduces
    `natToBytesLowFirst` with a symbolic argument. `Transcript.recorded_eq_fold` is proved by
    pushing the equality down to `List UInt8` (`bytes_eq_of_toList`) and one induction over
    the log with the accumulator as a variable. The exhibits at the end of the section build
    transcripts by hand rather than by running a read whose `squeeze` would have to be
    normalised. -/

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]

/-- Two byte arrays with the same list of bytes are equal. -/
private theorem bytes_eq_of_toList {x y : Bytes} (h : x.data.toList = y.data.toList) : x = y := by
  apply ByteArray.ext
  rw [← Array.toList_inj]
  exact h

/-- A left fold of list appends started from `init` is `init` followed by the fold started from
    the empty list. -/
private theorem foldl_shift (l : List Bytes) (init : List UInt8) :
    l.foldl (init := init) (fun xs b => xs ++ b.data.toList)
      = init ++ l.foldl (init := ([] : List UInt8)) (fun xs b => xs ++ b.data.toList) := by
  induction l generalizing init with
  | nil => simp
  | cons b t ih =>
      rw [List.foldl_cons, List.foldl_cons, List.nil_append, ih, ih (b.data.toList),
        List.append_assoc]

/-- The bytes of a left fold of `ByteArray.append` are the accumulator's bytes followed by the
    list-level fold of the appended arrays. -/
private theorem foldl_append_data_toList (l : List Bytes) (acc : Bytes) :
    (l.foldl (init := acc) (fun x b => ByteArray.append x b)).data.toList
      = acc.data.toList ++ l.foldl (init := ([] : List UInt8)) (fun xs b => xs ++ b.data.toList) := by
  induction l generalizing acc with
  | nil => simp
  | cons b t ih =>
      rw [List.foldl_cons, ih,
        show (ByteArray.append acc b).data.toList = acc.data.toList ++ b.data.toList from rfl,
        List.foldl_cons, List.nil_append]
      rw [foldl_shift t (b.data.toList), List.append_assoc]

/-- `recorded`, spelled as the `ByteArray.append` fold of the log's reprs - the shape
    `prepareMsgs` builds and the shape `decodeRust` has to reproduce. The two definitions
    are written with different folds (`List.foldl` over `List UInt8` in `recordedList`,
    `ByteArray.append` over `Bytes` at the call site), which is why this lemma is needed. -/
theorem Transcript.recorded_eq_fold (t : Transcript) :
    (t.log.toList.map Prod.snd).foldl (init := Bytes.empty)
        (fun x b => ByteArray.append x b) = t.recorded := by
  apply bytes_eq_of_toList
  show ((t.log.toList.map Prod.snd).foldl (init := Bytes.empty)
      (fun x b => ByteArray.append x b)).data.toList = t.recordedList
  rw [foldl_append_data_toList, Transcript.recordedList]
  have h0 : (Bytes.empty : Bytes).data.toList = ([] : List UInt8) := rfl
  rw [h0, List.nil_append, List.foldl_map]

/-- **The fold shape.** A successful `List.mapM` whose per-element decoder round trips
    against a re-encoder recovers the source list's second components in order. It is what
    turns "the log tiles the consumed prefix" into "the decoded messages re-encode to the
    consumed prefix". -/
theorem list_mapM_roundtrip_snd {β : Type} (f : (Nat × Bytes) → Option β) (wire : β → Bytes)
    (l : List (Nat × Bytes)) (ms : List β) (h : l.mapM f = some ms)
    (hrt : ∀ rec ∈ l, ∀ a, f rec = some a → wire a = rec.2) :
    ms.map wire = l.map Prod.snd := by
  -- Induction on `l`, generalising `ms`. In the cons case, case on `f` of the head and on the
  -- `mapM` of the tail: a `none` in either makes the `mapM` `none`, contradicting `h`. Otherwise
  -- `ms` is the head's value consed onto the tail's list; the head re-encodes to its bytes by `hrt`
  -- and the tail by the induction hypothesis.
  induction l generalizing ms with
  | nil => cases h; rfl
  | cons a t ih =>
      cases hfa : f a with
      | none => rw [List.mapM_cons, hfa] at h; simp at h
      | some v =>
          cases hmt : t.mapM f with
          | none => rw [List.mapM_cons, hfa, hmt] at h; simp at h
          | some vs =>
              rw [List.mapM_cons, hfa, hmt] at h
              simp at h
              rw [← h]
              show wire v :: vs.map wire = a.2 :: t.map Prod.snd
              rw [ih vs hmt (fun rec hrec y hy => hrt rec (List.mem_cons_of_mem a hrec) y hy),
                hrt a List.mem_cons_self v hfa]

/-- The per-record dispatch `decodeRust` runs over the transcript log, named so that it
    can be spoken about. Its three arms are exactly `decodeRust`'s. -/
def logDispatch (E : VerifierEnv p G₁ G₂ Gₜ) : (Nat × Bytes) → Option (Msg (Fr p) G₁) :=
  fun rec =>
    if rec.1 == (hashableG1 E.g1).width then (E.g1.ofCompressed? rec.2).map Msg.g1
    else if rec.1 == (hashableFr (p := p)).width then (frOfRepr? (p := p) rec.2).map Msg.fr
    else none

/-- `decodeRust` is the log's `mapM` over `logDispatch`, whenever the run succeeds and
    the cursor has eaten the whole stream. -/
theorem decodeRust_eq_mapM (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes)
    (d : DualMSM (Fr p) G₁ G₂ Gₜ) (t : Transcript)
    (hrun : (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
        (Transcript.initFromBytes π) = .ok (d, t))
    (hpos : t.pos = t.buffer.size) :
    decodeRust (Gₜ := Gₜ) E F vk inst π = t.log.toList.mapM (logDispatch E) := by
  unfold decodeRust
  dsimp only []
  rw [hrun]
  simp only [Except.toOption, Bind.bind, Option.bind_some]
  rw [ite_eq_right (by omega : ¬ (t.buffer.size ≠ t.pos))]
  rfl

/-- **Per-record round trip.** A log record whose width the decoder dispatches on decodes
    to a message whose wire encoding is the record's own bytes. Two arms, two sources:
    `compressedRoundtrip` for G1, `frOfRepr_frToRepr_bytes` for Fr; the third arm is dead
    by `widthDispatch_exhaustive`, which is what the `hw` hypothesis buys. -/
theorem msgWire_logDispatch (E : VerifierEnv p G₁ G₂ Gₜ) (hc : E.g1.compressedRoundtrip)
    (rec : Nat × Bytes) (m : Msg (Fr p) G₁)
    (hw : rec.1 = 32 ∨ rec.1 = g1CompressedWidth)
    (h : logDispatch E rec = some m) : msgWire E m = rec.2 := by
  -- First collapse the three-arm dispatch to two arms with `widthDispatch_exhaustive`, which is
  -- where `hw` is used (`htwo`). Then split on the G1 width test. In the G1 arm the message is
  -- `Msg.g1 P` with `ofCompressed? rec.2 = some P`, and `hc` re-encodes `P` to `rec.2`; in the
  -- scalar arm it is `Msg.fr x` with `frOfRepr? rec.2 = some x`, and `frOfRepr_frToRepr_bytes` re-
  -- encodes `x` to `rec.2`.
  have htwo : logDispatch E rec =
      (if rec.1 == (hashableG1 E.g1).width then (E.g1.ofCompressed? rec.2).map Msg.g1
        else (frOfRepr? (p := p) rec.2).map Msg.fr) := by
    unfold logDispatch
    rw [hashableG1_width, hashableFr_width]
    exact widthDispatch_exhaustive (fun b => (E.g1.ofCompressed? b).map Msg.g1)
      (fun b => (frOfRepr? (p := p) b).map Msg.fr) rec hw
  rw [htwo] at h
  by_cases hg1 : rec.1 == (hashableG1 E.g1).width
  · rw [ite_eq_left hg1] at h
    cases hP : E.g1.ofCompressed? rec.2 with
    | none => rw [hP, Option.map_none] at h; cases h
    | some P =>
        rw [hP, Option.map_some] at h
        obtain rfl := Option.some.inj h
        show E.g1.toCompressed P = rec.2
        exact hc rec.2 P hP
  · rw [ite_eq_right hg1] at h
    cases hfr : frOfRepr? (p := p) rec.2 with
    | none => rw [hfr, Option.map_none] at h; cases h
    | some x =>
        rw [hfr, Option.map_some] at h
        obtain rfl := Option.some.inj h
        show Midfall.frToRepr x = rec.2
        exact Midfall.Assumptions.frOfRepr_frToRepr_bytes hfr

/-- **The fold lemma.** If the log's per-record decode round trips against the wire
    encoder, then re-encoding the decoded messages and concatenating is exactly the recorded
    prefix. Stated with an abstract `wire`/`dispatch` pair so that the exhibit below needs no
    pairing model; `logDispatch_recorded` and `decodeRust_recorded` are the instances. -/
theorem recorded_fold_of_mapM (t : Transcript) {α : Type} (wire : α → Bytes)
    (dispatch : (Nat × Bytes) → Option α) (ms : List α)
    (hmap : t.log.toList.mapM dispatch = some ms)
    (hround : ∀ rec ∈ t.log.toList, ∀ a, dispatch rec = some a → wire a = rec.2) :
    ms.foldl (init := Bytes.empty) (fun acc m => ByteArray.append acc (wire m))
      = t.recorded := by
  have hmap' : ms.map wire = t.log.toList.map Prod.snd :=
    list_mapM_roundtrip_snd dispatch wire t.log.toList ms hmap hround
  have hfold : ms.foldl (init := Bytes.empty) (fun acc m => ByteArray.append acc (wire m))
      = (ms.map wire).foldl (init := Bytes.empty) (fun x b => ByteArray.append x b) := by
    rw [← List.foldl_map]
  rw [hfold, hmap']
  exact Transcript.recorded_eq_fold t

/-- **The fold lemma for any transcript, whatever its hash.** If the per-record decode
    `logDispatch E` succeeds on every record of `t`'s log with the messages `ms`, and every
    logged width is one the decoder dispatches on, then re-encoding `ms` and concatenating
    gives exactly the bytes `t` recorded.

    Nothing here mentions how `t` was initialised: in particular not its hash. It is the
    hash-generic core of `decodeRust_recorded` (the Keccak run, through `decodeRust`), and
    `Midfall.Reference.verify_iff_msgs` uses it for a run initialised with any hash.
    Hypothesis `hc`: the G1 codec round-trips, which is what makes a decoded point
    re-encode to the bytes read (`msgWire_logDispatch`). -/
theorem logDispatch_recorded (E : VerifierEnv p G₁ G₂ Gₜ) (hc : E.g1.compressedRoundtrip)
    (t : Transcript) (hw : Transcript.LogWidths t) (ms : List (Msg (Fr p) G₁))
    (hmap : t.log.toList.mapM (logDispatch E) = some ms) :
    ms.foldl (init := Bytes.empty) (fun acc m => ByteArray.append acc (msgWire E m))
      = t.recorded := by
  refine recorded_fold_of_mapM t (msgWire E) (logDispatch E) ms hmap ?_
  intro rec hmem a ha
  exact msgWire_logDispatch (p := p) E hc rec a (hw rec hmem) ha

/-- **The fold lemma in the shape the codec lemma consumes.** `decodeRust` returns messages
    whose re-serialisation is the recorded prefix of the stream. Chain it with
    `transcript_log_concat` and `Transcript.Tiled` to get
    "= `pi.extract 0 t.pos`", and with `assertEmpty` to get "= `pi`".

    The Keccak (`decodeRust`) instance of the hash-generic `logDispatch_recorded`. -/
theorem decodeRust_recorded (E : VerifierEnv p G₁ G₂ Gₜ) (hc : E.g1.compressedRoundtrip)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes)
    (d : DualMSM (Fr p) G₁ G₂ Gₜ) (t : Transcript)
    (hrun : (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
        (Transcript.initFromBytes π) = .ok (d, t))
    (hpos : t.pos = t.buffer.size) (hw : Transcript.LogWidths t)
    (ms : List (Msg (Fr p) G₁)) (hdec : decodeRust (Gₜ := Gₜ) E F vk inst π = some ms) :
    ms.foldl (init := Bytes.empty) (fun acc m => ByteArray.append acc (msgWire E m))
      = t.recorded :=
  logDispatch_recorded (p := p) E hc t hw ms
    ((decodeRust_eq_mapM (p := p) E F vk inst π d t hrun hpos).symm.trans hdec)

/-! #### Witnesses and refutations for the fold lemma -/

/-- Witness: the fold lemma's hypotheses are inhabited, by a
    transcript of exactly the shape a real read leaves - two records, the two allowed
    widths, a cursor that has eaten the whole buffer - and the conclusion is a fact about
    a specific byte string, not a vacuity. -/
theorem fold_lemma_witness :
    ∃ (t : Transcript) (ms : List Bytes),
      t.log.toList.mapM (fun rec => some rec.2) = some ms ∧
        ms.foldl (init := Bytes.empty) (fun acc m => ByteArray.append acc m) = t.recorded ∧
        t.LogWidths ∧ t.Tiled ∧
        t.recorded = frToRepr (p := 17) (5 : Fr 17) ++ natToBytesLE 1 48 := by
  -- Give the two-record transcript and its byte list explicitly; the `mapM`, the fold equation and
  -- the last conjunct hold by `rfl`. `LogWidths` is checked record by record after computing the
  -- log's list, and `Tiled` reduces with `show` to an equation between concrete lists that `rfl`
  -- decides.
  refine ⟨Transcript.mk Bytes.empty
      (frToRepr (p := 17) (5 : Fr 17) ++ natToBytesLE 1 48)
      (32 + g1CompressedWidth) keccak256
      #[(32, frToRepr (p := 17) (5 : Fr 17)), (g1CompressedWidth, natToBytesLE 1 48)],
      [frToRepr (p := 17) (5 : Fr 17), natToBytesLE 1 48], rfl, rfl, ?_, ?_, rfl⟩
  · intro rec hmem
    have hlist : ((#[(32, frToRepr (p := 17) (5 : Fr 17)),
        (g1CompressedWidth, natToBytesLE 1 48)] : Array (Nat × Bytes)).toList)
        = [(32, frToRepr (p := 17) (5 : Fr 17)), (g1CompressedWidth, natToBytesLE 1 48)] := rfl
    rw [hlist] at hmem
    simp at hmem
    rcases hmem with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · show ((#[(32, frToRepr (p := 17) (5 : Fr 17)),
        (g1CompressedWidth, natToBytesLE 1 48)] : Array (Nat × Bytes)).toList).foldl
        (init := []) (fun acc r => acc ++ r.2.data.toList)
      = (ByteArray.append (frToRepr (p := 17) (5 : Fr 17)) (natToBytesLE 1 48)).data.toList
    rfl

/-- Refutation: the per-record round trip is what makes the fold lemma
    true, and it is exactly what `compressedRoundtrip` supplies. Here is a log whose one
    record is a NON-canonical scalar repr: the dispatch succeeds (the width is allowed),
    so `mapM` is `some ms`, but the re-encoding is the canonical repr of the decoded
    value and not the bytes that were read. A codec that maps two byte strings to the
    same point breaks the fold lemma, which is why the codec law is a hypothesis of
    `verifyNative_iff_msgs_codec` and not decoration. -/
theorem fold_lemma_refutesNonRoundtrip :
    ∃ (t : Transcript) (ms : List Nat) (wire : Nat → Bytes)
        (dispatch : (Nat × Bytes) → Option Nat),
      t.log.toList.mapM dispatch = some ms ∧
        (∀ rec ∈ t.log.toList, rec.1 = 32 ∨ rec.1 = g1CompressedWidth) ∧
        ms.foldl (init := Bytes.empty) (fun acc m => ByteArray.append acc (wire m))
          ≠ t.recorded := by
  -- Exhibit a one-record log holding 17 written on 32 bytes, a dispatch that returns 0 and a wire
  -- that returns the canonical repr of 5. The `mapM` holds by `rfl`, the fold differs from
  -- `recorded` by `decide`, and the width condition is checked on the computed one-element list.
  refine ⟨Transcript.mk Bytes.empty (natToBytesLE 17 32) 32 keccak256
      #[(32, natToBytesLE 17 32)], [0], (fun _ => frToRepr (p := 17) (5 : Fr 17)),
      (fun _ => some 0), rfl, ?_, by decide⟩
  · intro rec hmem
    have hlist : ((#[ (32, natToBytesLE 17 32) ] : Array (Nat × Bytes)).toList)
        = [(32, natToBytesLE 17 32)] := rfl
    rw [hlist] at hmem
    simp at hmem
    rcases hmem with rfl
    exact Or.inl rfl

/-- Refutation: without the width condition there is no message list at
    all. A log carrying one record of the width a real `hashableU32` read produces makes
    the dispatch's third arm fire, so the `mapM` is `none` and the fold lemma's hypothesis
    is uninhabited - which is exactly how `verifyNative` could accept while `decodeRust`
    is `none`. Compare `widthDispatch_refutesOtherWidth`, which refutes the same arm at
    the level of one record rather than of the whole fold. -/
theorem fold_lemma_refutesOtherWidth :
    ∃ (t : Transcript), ¬ ∃ (ms : List Bytes),
        t.log.toList.mapM (fun rec =>
          if rec.1 == g1CompressedWidth then some rec.2
          else if rec.1 == 32 then some rec.2 else none) = some ms := by
  refine ⟨Transcript.mk Bytes.empty (natToBytesLE 7 4) 4 keccak256
      #[(hashableU32.width, natToBytesLE 7 4)], ?_⟩
  intro ⟨ms, h⟩
  have hlist : ((#[ (hashableU32.width, natToBytesLE 7 4) ] : Array (Nat × Bytes)).toList)
      = [(hashableU32.width, natToBytesLE 7 4)] := rfl
  rw [hlist] at h
  simp at h
  cases h

/-- Witness, computed: two real reads of a real buffer, in order, through the two
    verifier-path hashables; the fold of the log's reprs is the recorded prefix, the
    recorded prefix is the whole buffer, and the cursor agrees. -/
def foldLemmaKat_ok : Bool :=
  let buf := frToRepr (p := 17) (5 : Fr 17) ++ natToBytesLE 1 48
  match ((Transcript.initFromBytes buf).read (hashableFr (p := 17)) >>=
          fun q => q.2.read (hashableG1 widthKatCodec)) with
  | .ok (_, t) =>
      t.log.toList.map (fun r => r.1) == [32, g1CompressedWidth] &&
        (t.log.toList.mapM (fun rec => some rec.2)) == some (t.log.toList.map Prod.snd) &&
        (t.log.toList.map Prod.snd).foldl (init := Bytes.empty)
            (fun x b => ByteArray.append x b) == t.recorded &&
        t.recorded == buf && t.pos == buf.size && t.recorded == t.buffer.extract 0 t.pos
  | .error _ => false

#guard foldLemmaKat_ok
/-! ### The two do-block walks and the pipeline

    `StateT.set` is not `Pres`-closed and not `PresWidths`-closed: `set` installs an
    arbitrary transcript, which need not be tiled and may carry any log, so no
    `Pres.set`/`PresWidths.set` closure lemma is stated, and `set_not_Pres` and
    `set_not_PresWidths` refute the claim as theorems. What `verifyAlgebraicConstraints`
    needs is narrower: the transcript it installs is the one `pcs.multiPrepare` produced
    from the state it was given, which is the state the preceding `StateT.get` read.

    That is handled by case analysis on `m.run s` where the goal carries the scrutinee. The
    hypothesis form does not work: after `unfold`, the do-block's own `let t ← StateT.get`
    binder shadows `s`, so `cases h : m.run s` finds no occurrence to abstract and dependent
    elimination fails. `Pres.congr_of_run_eq` / `PresWidths.congr_of_run_eq` are the
    transfer principles that make the method reusable; the walks below use them where the
    term is a definition and the inline case split where it is not.

    The `parseTrace` walks are long (about 95 lines each) because `parseTrace` has about 20
    monadic steps over nested `for` loops, which desugar to `forIn` over both `List` and
    `Array`, each needing the right variant. The `refine` holes for `listForIn`/`listFoldlM`
    need `intro` without `dsimp` (the beta redex is already reduced) while the fold bodies
    need the opposite.

    `Pcs` is a structure whose `multiPrepare` field is an arbitrary function, so
    `Pres (pcs.multiPrepare queries)` is not provable for a general `pcs`. Both walks
    therefore carry `hpcs : ∀ queries, Pres (pcs.multiPrepare queries)` (resp.
    `PresWidths`), discharged at the call site by `pres_multiPrepare` for `Pcs.kzg`, the
    only instance `verifyNative` uses. -/


/-- The single-hypothesis guard form for the widths predicate: the twin of
    `Pres.guardWhen`. -/
theorem PresWidths.guardWhen {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : PresWidths k) :
    PresWidths (if c then ((throw f : TranscriptM α) >>= fun _ => k) else k) :=
  PresWidths.ite (α := β) (c := c)
    (PresWidths.bind (PresWidths.lift (Except.error f)) (fun _ => hk)) hk

/-- Pointwise equality of runs transfers `Pres`. -/
theorem Pres.congr_of_run_eq {α : Type} {m n : TranscriptM α}
    (h : ∀ s, m.run s = n.run s) (hm : Pres m) : Pres n := by
  intro t t' a ht hrun
  exact hm t t' a ht ((h t).trans hrun)

/-- Pointwise equality of runs transfers `PresWidths`. -/
theorem PresWidths.congr_of_run_eq {α : Type} {m n : TranscriptM α}
    (h : ∀ s, m.run s = n.run s) (hm : PresWidths m) : PresWidths n := by
  intro t t' a ht hrun
  exact hm t t' a ht ((h t).trans hrun)

/-- Refutation: `Pres` is not closed under `StateT.set`. -/
theorem set_not_Pres : ∃ (x : Transcript), ¬ Pres (StateT.set x) := by
  refine ⟨Transcript.mk Bytes.empty (natToBytesLE 7 4) 3 keccak256 #[], ?_⟩
  intro h
  have h1 := (h (Transcript.initFromBytes Bytes.empty) _ ()
    (Transcript.tiled_initFromBytes _) rfl).1
  have hn : ¬ Transcript.Tiled (Transcript.mk Bytes.empty (natToBytesLE 7 4) 3 keccak256 #[]) := by
    show ¬ ([] : List UInt8) = (natToBytesLE 7 4).data.toList.extract 0 3
    decide
  exact absurd h1 hn

/-- Refutation: `PresWidths` is not closed under `StateT.set`. -/
theorem set_not_PresWidths : ∃ (x : Transcript), ¬ PresWidths (StateT.set x) := by
  refine ⟨Transcript.mk Bytes.empty (natToBytesLE 7 4) 4 keccak256
      #[(hashableU32.width, natToBytesLE 7 4)], ?_⟩
  intro h
  have h1 := h (Transcript.initFromBytes Bytes.empty) _ ()
    (Transcript.LogWidths.initFromBytes _) rfl
  exact hashableU32_not_allowed (h1 (hashableU32.width, natToBytesLE 7 4) (by simp))

/-- `parseTrace` keeps the width condition: every read it makes is a compressed-G1 read. -/
theorem presWidths_parseTrace     (g1 : G1Codec G₁) (feat : Features) (vk : VerifyingKey (Fr p) G₁)
    (committed₀ : Array (Array G₁)) (inst : Array (Array (Array (Fr p)))) :
    PresWidths (parseTrace g1 feat vk committed₀ inst) := by
  -- Unfold `parseTrace` and walk its do-block in program order, closing each bind by the closure
  -- lemma of its construct. The three opening `if c then throw` guards are closed by `guardWhen`,
  -- so the rest is proved once. `for` loops are `forIn` over a List or an Array (`listForIn`/
  -- `arrayForIn`), accumulating loops `listFoldlM`. Every read is a G1 commitment read, allowed by
  -- `hashableG1_allowed`. All other steps are absorbs, squeezes, `lift`s and `pure`s.
  unfold parseTrace
  -- (1) the three opening guards of `parseTrace`
  apply PresWidths.guardWhen
  · apply PresWidths.guardWhen
    · apply PresWidths.guardWhen
      -- (2) absorb the verifying key
      · refine PresWidths.bind (PresWidths.hashInto vk) (fun _ => ?_)
        -- (3) absorb the committed instance commitments
        refine PresWidths.bind ?_ (fun _ => ?_)
        · apply PresWidths.listForIn
          · intro row __s
            refine PresWidths.bind ?_ (fun _ => PresWidths.pure _)
            · apply PresWidths.arrayForIn
              · intro com __s
                exact PresWidths.bind (PresWidths.common (hashableG1 g1) com) (fun _ => PresWidths.pure _)
        -- (4) absorb each instance column's length then its values
        · refine PresWidths.bind ?_ (fun _ => ?_)
          · apply PresWidths.listForIn
            · intro row __s
              refine PresWidths.bind ?_ (fun _ => PresWidths.pure _)
              · apply PresWidths.arrayForIn
                · intro col __s
                  refine PresWidths.bind (PresWidths.common hashableFr (Nat.cast col.size)) (fun _ => ?_)
                  refine PresWidths.bind ?_ (fun _ => PresWidths.pure _)
                  · apply PresWidths.arrayForIn
                    · intro v __s
                      exact PresWidths.bind (PresWidths.common hashableFr v) (fun _ => PresWidths.pure _)
          -- (5) the phase loop: per phase, read the advice commitments, then squeeze its challenges
          · refine PresWidths.bind ?_ (fun x => ?_)
            · apply PresWidths.listFoldlM
              · intro st ph
                dsimp only []
                refine PresWidths.bind ?_ (fun adv => ?_)
                · apply PresWidths.listFoldlM
                  · intro acc k
                    refine PresWidths.bind (PresWidths.readN (hashableG1 g1) (hashableG1_allowed g1) _) (fun _ => PresWidths.pure _)
                · refine PresWidths.bind ?_ (fun chals => PresWidths.pure _)
                  · apply PresWidths.listFoldlM
                    · intro acc e
                      apply PresWidths.ite
                      · refine PresWidths.bind PresWidths.squeezeChallenge (fun _ => PresWidths.pure _)
                      · exact PresWidths.pure _
            · cases x with
              | mk advPairs chalPairs =>
                -- (6) collect the advice commitments (a pure fold), squeeze theta, read the lookup
                -- multiplicities
                refine PresWidths.bind ?_ (fun adviceCommitments => ?_)
                · apply PresWidths.listFoldlM
                  · intro acc pairs
                    exact PresWidths.pure _
                · refine PresWidths.bind PresWidths.squeezeChallenge (fun theta => ?_)
                  refine PresWidths.bind ?_ (fun lookupMultiplicities => ?_)
                  · apply PresWidths.listFoldlM
                    · intro acc x
                      refine PresWidths.bind ?_ (fun row => PresWidths.pure _)
                      · apply PresWidths.listFoldlM
                        · intro acc' l
                          refine PresWidths.bind (PresWidths.lift (l.chunkByDegree vk.csDegree))
                            (fun chunked => ?_)
                          refine PresWidths.bind (PresWidths.readMultiplicities chunked (hashableG1 g1) (hashableG1_allowed g1))
                            (fun m => PresWidths.pure _)
                  -- (7) squeeze beta and gamma, read the permutation product commitments
                  refine PresWidths.bind PresWidths.squeezeChallenge (fun beta => ?_)
                  refine PresWidths.bind PresWidths.squeezeChallenge (fun gamma => ?_)
                  refine PresWidths.bind ?_ (fun permutations => ?_)
                  · apply PresWidths.listFoldlM
                    · intro acc x
                      refine PresWidths.bind
                          (PresWidths.permReadProductCommitments vk.cs.permutation vk.csDegree (hashableG1 g1) (hashableG1_allowed g1)) (fun _ => PresWidths.pure _)
                  -- (8) read each lookup's helper and accumulator commitments
                  refine PresWidths.bind ?_ (fun lookups => ?_)
                  · apply PresWidths.listFoldlM
                    · intro acc row
                      refine PresWidths.bind ?_ (fun out => PresWidths.pure _)
                      · apply PresWidths.listFoldlM
                        · intro acc' x
                          cases x with
                          | mk m chunked =>
                            refine PresWidths.bind
                                (PresWidths.readCommitment m chunked.numChunks (hashableG1 g1) (hashableG1_allowed g1))
                                (fun _ => PresWidths.pure _)
                  -- (9) squeeze the trash challenge and read the trash commitments
                  refine PresWidths.bind PresWidths.squeezeChallenge (fun trashChallenge => ?_)
                  refine PresWidths.bind ?_ (fun trashcans => ?_)
                  · apply PresWidths.listFoldlM
                    · intro acc x
                      refine PresWidths.bind ?_ (fun row => PresWidths.pure _)
                      · apply PresWidths.listFoldlM
                        · intro acc' t
                          refine PresWidths.bind (PresWidths.trashReadCommitted t (hashableG1 g1) (hashableG1_allowed g1))
                            (fun _ => PresWidths.pure _)
                  -- (10) squeeze y and return the trace
                  refine PresWidths.bind PresWidths.squeezeChallenge (fun y => ?_)
                  exact PresWidths.pure _

/-- `parseTrace`, the commitment-reading half of the verifier, preserves the tiling. -/
theorem pres_parseTrace     (g1 : G1Codec G₁) (feat : Features) (vk : VerifyingKey (Fr p) G₁)
    (committed₀ : Array (Array G₁)) (inst : Array (Array (Array (Fr p)))) :
    Pres (parseTrace g1 feat vk committed₀ inst) := by
  -- Unfold `parseTrace` and walk its do-block in program order, closing each bind by the closure
  -- lemma of its construct. The three opening `if c then throw` guards are closed by `guardWhen`,
  -- so the rest is proved once. `for` loops are `forIn` over a List or an Array (`listForIn`/
  -- `arrayForIn`), accumulating loops `listFoldlM`. The reads are G1 commitment reads (`Pres.readN`
  -- and the leaf lemmas). All other steps are absorbs, squeezes, `lift`s and `pure`s.
  unfold parseTrace
  -- (1) the three opening guards of `parseTrace`
  apply Pres.guardWhen
  · apply Pres.guardWhen
    · apply Pres.guardWhen
      -- (2) absorb the verifying key
      · refine Pres.bind (pres_hashInto vk) (fun _ => ?_)
        -- (3) absorb the committed instance commitments
        refine Pres.bind ?_ (fun _ => ?_)
        · apply Pres.listForIn
          · intro row __s
            refine Pres.bind ?_ (fun _ => Pres.pure _)
            · apply Pres.arrayForIn
              · intro com __s
                exact Pres.bind (Pres.common (hashableG1 g1) com) (fun _ => Pres.pure _)
        -- (4) absorb each instance column's length then its values
        · refine Pres.bind ?_ (fun _ => ?_)
          · apply Pres.listForIn
            · intro row __s
              refine Pres.bind ?_ (fun _ => Pres.pure _)
              · apply Pres.arrayForIn
                · intro col __s
                  refine Pres.bind (Pres.common hashableFr (Nat.cast col.size)) (fun _ => ?_)
                  refine Pres.bind ?_ (fun _ => Pres.pure _)
                  · apply Pres.arrayForIn
                    · intro v __s
                      exact Pres.bind (Pres.common hashableFr v) (fun _ => Pres.pure _)
          -- (5) the phase loop: per phase, read the advice commitments, then squeeze its challenges
          · refine Pres.bind ?_ (fun x => ?_)
            · apply Pres.listFoldlM
              · intro st ph
                dsimp only []
                refine Pres.bind ?_ (fun adv => ?_)
                · apply Pres.listFoldlM
                  · intro acc k
                    refine Pres.bind (Pres.readN (hashableG1 g1) _) (fun _ => Pres.pure _)
                · refine Pres.bind ?_ (fun chals => Pres.pure _)
                  · apply Pres.listFoldlM
                    · intro acc e
                      apply Pres.ite
                      · refine Pres.bind Pres.squeezeChallenge (fun _ => Pres.pure _)
                      · exact Pres.pure _
            · cases x with
              | mk advPairs chalPairs =>
                -- (6) collect the advice commitments (a pure fold), squeeze theta, read the lookup
                -- multiplicities
                refine Pres.bind ?_ (fun adviceCommitments => ?_)
                · apply Pres.listFoldlM
                  · intro acc pairs
                    exact Pres.pure _
                · refine Pres.bind Pres.squeezeChallenge (fun theta => ?_)
                  refine Pres.bind ?_ (fun lookupMultiplicities => ?_)
                  · apply Pres.listFoldlM
                    · intro acc x
                      refine Pres.bind ?_ (fun row => Pres.pure _)
                      · apply Pres.listFoldlM
                        · intro acc' l
                          refine Pres.bind (Pres.lift (l.chunkByDegree vk.csDegree))
                            (fun chunked => ?_)
                          refine Pres.bind (pres_readMultiplicities chunked (hashableG1 g1))
                            (fun m => Pres.pure _)
                  -- (7) squeeze beta and gamma, read the permutation product commitments
                  refine Pres.bind Pres.squeezeChallenge (fun beta => ?_)
                  refine Pres.bind Pres.squeezeChallenge (fun gamma => ?_)
                  refine Pres.bind ?_ (fun permutations => ?_)
                  · apply Pres.listFoldlM
                    · intro acc x
                      refine Pres.bind
                          (pres_permReadProductCommitments vk.cs.permutation vk.csDegree
                            (hashableG1 g1)) (fun _ => Pres.pure _)
                  -- (8) read each lookup's helper and accumulator commitments
                  refine Pres.bind ?_ (fun lookups => ?_)
                  · apply Pres.listFoldlM
                    · intro acc row
                      refine Pres.bind ?_ (fun out => Pres.pure _)
                      · apply Pres.listFoldlM
                        · intro acc' x
                          cases x with
                          | mk m chunked =>
                            refine Pres.bind
                                (pres_readCommitment m chunked.numChunks (hashableG1 g1))
                                (fun _ => Pres.pure _)
                  -- (9) squeeze the trash challenge and read the trash commitments
                  refine Pres.bind Pres.squeezeChallenge (fun trashChallenge => ?_)
                  refine Pres.bind ?_ (fun trashcans => ?_)
                  · apply Pres.listFoldlM
                    · intro acc x
                      refine Pres.bind ?_ (fun row => Pres.pure _)
                      · apply Pres.listFoldlM
                        · intro acc' t
                          refine Pres.bind (pres_trashReadCommitted t (hashableG1 g1))
                            (fun _ => Pres.pure _)
                  -- (10) squeeze y and return the trace
                  refine Pres.bind Pres.squeezeChallenge (fun y => ?_)
                  exact Pres.pure _

/-- `verifyAlgebraicConstraints` keeps the width condition, provided the `Pcs`'s `multiPrepare`
    does for every query list (`hpcs`). -/
theorem presWidths_verifyAlgebraicConstraints     (g1 : G1Codec G₁) (delta : Fr p) (feat : Features) (pcs : Pcs p G₁ G₂ Gₜ)
    (vk : VerifyingKey (Fr p) G₁) (trace : VerifierTrace (Fr p) G₁)
    (committedInstances : Array (Array G₁))
    (instances : Array (Array (Array (Fr p))))
    (hpcs : ∀ queries, PresWidths (pcs.multiPrepare queries)) :
    PresWidths (Verifier.verifyAlgebraicConstraints (p := p) g1 delta feat pcs vk trace
      committedInstances instances) := by
  -- After the opening guard (`guardWhen`), the reads are `PresWidths.readAlgebra` and the queries a
  -- `lift`. The last step `StateT.set`s the transcript `pcs.multiPrepare queries` produced from the
  -- current one; `set` is not closed under the predicate (`set_not_PresWidths`), so that step is
  -- done by hand: reduce the run with the StateT delta set, case on `(pcs.multiPrepare queries).run
  -- t`, use `hpcs` in the `ok` case; neither error kind produces `.ok`.
  unfold Verifier.verifyAlgebraicConstraints
  apply PresWidths.guardWhen
  · refine PresWidths.bind ?_ (fun alg => ?_)
    · apply PresWidths.readAlgebra
    · refine PresWidths.bind ?_ (fun queries => ?_)
      · apply PresWidths.lift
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



/-- `verifyAlgebraicConstraints` preserves the tiling, provided the `Pcs`'s `multiPrepare` does
    for every query list (`hpcs`). -/
theorem pres_verifyAlgebraicConstraints     (g1 : G1Codec G₁) (delta : Fr p) (feat : Features) (pcs : Pcs p G₁ G₂ Gₜ)
    (vk : VerifyingKey (Fr p) G₁) (trace : VerifierTrace (Fr p) G₁)
    (committedInstances : Array (Array G₁))
    (instances : Array (Array (Array (Fr p))))
    (hpcs : ∀ queries, Pres (pcs.multiPrepare queries)) :
    Pres (Verifier.verifyAlgebraicConstraints (p := p) g1 delta feat pcs vk trace
      committedInstances instances) := by
  -- After the opening guard (`guardWhen`), the reads are `pres_readAlgebra` and the queries a
  -- `lift`. The last step `StateT.set`s the transcript `pcs.multiPrepare queries` produced from the
  -- current one; `set` is not closed under the predicate (`set_not_Pres`), so that step is done by
  -- hand: reduce the run with the StateT delta set, case on `(pcs.multiPrepare queries).run t`, use
  -- `hpcs` in the `ok` case; neither error kind produces `.ok`.
  unfold Verifier.verifyAlgebraicConstraints
  apply Pres.guardWhen
  · refine Pres.bind ?_ (fun alg => ?_)
    · apply pres_readAlgebra
    · refine Pres.bind ?_ (fun queries => ?_)
      · apply Pres.lift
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

/-- **The whole read schedule of `prepare` preserves the tiling.** -/
theorem pres_prepare (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (committed : List (List G₁))
    (inst : List (List (List (Fr p)))) :
    Pres (prepare (Gₜ := Gₜ) E F vk committed inst) := by
  unfold prepare prepareWith Verifier.prepare
  refine Pres.bind ?_ (fun trace => ?_)
  · apply pres_parseTrace
  · refine pres_verifyAlgebraicConstraints E.g1 E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk trace _ _ ?_
    intro queries
    exact pres_multiPrepare E.g1 E.field F E.dummyQueries queries

/-- The same for the width condition. -/
theorem presWidths_prepare (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (committed : List (List G₁))
    (inst : List (List (List (Fr p)))) :
    PresWidths (prepare (Gₜ := Gₜ) E F vk committed inst) := by
  unfold prepare prepareWith Verifier.prepare
  refine PresWidths.bind ?_ (fun trace => ?_)
  · apply presWidths_parseTrace
  · refine presWidths_verifyAlgebraicConstraints E.g1 E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk trace _ _ ?_
    intro queries
    exact PresWidths.multiPrepare E.g1 E.field F E.dummyQueries queries


/-! ### The width condition does not give decodability

    `pres_prepare` and `presWidths_prepare` give the tiling and the width condition for the
    transcript `verifyNative` leaves behind, `transcript_log_concat` turns that into the
    consumed prefix, and `decodeRust_recorded` turns a successful decode into the same
    prefix. Its hypothesis, that `decodeRust` returns `some ms` at all, does not follow:
    `logWidths_not_logDecoded` below is a transcript whose every logged width is one the
    dispatch reaches for, and whose dispatch is nevertheless `none`. What does follow is a
    third pipeline predicate, carrying not the width a read logged but the `Hashable` that
    logged it, because for `hashableFr` and `hashableG1` the reading function is the decoder
    the dispatch reaches for (`hashableFr_readRepr_eq`, `hashableG1_readRepr_eq`, both
    `rfl`), and for another hashable of the same width it need not be. That predicate is
    `PresDecoded`, in the next section.
-/
/-- **The width condition does not imply decodability.** `Transcript.LogWidths` does not
    imply that the
    decoder's per-record dispatch succeeds. Here is a transcript whose every logged width
    is one the dispatch reaches for, and whose dispatch is nevertheless `none`: one record
    of width 32 carrying a non-canonical scalar repr. The width test passes; the decoder
    the width selects rejects the bytes. So `decodeRust = some ms` does not follow from
    the tiling and the width condition, and `verifyNative_iff_msgs_codec` needs a third
    pipeline invariant (`PresDecoded`): not which width a read logged, but which `Hashable`
    logged it, because for `hashableFr` and `hashableG1` the reading function is the decoder
    the dispatch reaches for (their `readRepr?` fields in `Exec/Transcript.lean`), and for
    anything else of the same width it need not be. -/
theorem logWidths_not_logDecoded :
    ∃ (t : Transcript), Transcript.LogWidths t ∧
      (t.log.toList.mapM (fun rec =>
          if rec.1 == g1CompressedWidth then (none : Option (Fr 17))
          else if rec.1 == 32 then frOfRepr? (p := 17) rec.2 else none) = none) := by
  -- Exhibit the transcript with one record of width 32 holding 17 written on 32 bytes. The width
  -- condition is checked on the computed one-element log. The dispatch reduces with `show` to
  -- `frOfRepr?` of those bytes at p = 17, which `decide` evaluates to `none`: 17 is not below the
  -- modulus, so the repr is not canonical.
  refine ⟨Transcript.mk Bytes.empty (natToBytesLE 17 32) 32 keccak256
      #[(32, natToBytesLE 17 32)], ?_, ?_⟩
  · intro rec hmem
    have hlist : ((#[ (32, natToBytesLE 17 32) ] : Array (Nat × Bytes)).toList)
        = [(32, natToBytesLE 17 32)] := rfl
    rw [hlist] at hmem
    simp at hmem
    rcases hmem with rfl
    exact Or.inl rfl
  · have hlist : ((#[ (32, natToBytesLE 17 32) ] : Array (Nat × Bytes)).toList)
        = [(32, natToBytesLE 17 32)] := rfl
    rw [hlist]
    have hnone : frOfRepr? (p := 17) (natToBytesLE 17 32) = none := by decide
    show (if (32 : Nat) == g1CompressedWidth then (none : Option (Fr 17))
          else if (32 : Nat) == 32 then frOfRepr? (p := 17) (natToBytesLE 17 32)
          else none).bind (fun a => some [a]) = none
    rw [hnone]
    rfl


/-! ### Decodability: `Hashable.Dispatchable`, `Transcript.LogDecoded`, the third walk

    The log records a read's width and bytes but not which `Hashable` produced them, while
    `decodeRust` dispatches by width. `Transcript.LogWidths` gives that the third dispatch
    arm is unreachable; it does not give that the arm reached accepts the bytes
    (`logWidths_not_logDecoded` above). So `decodeRust = some ms`, the hypothesis of
    `decodeRust_recorded` and so of the codec lemma, needs a third predicate.

    `Hashable.Dispatchable E h` says: whatever bytes the reader of `h` accepts, the dispatch
    `decodeRust` runs for `E` accepts too, at the width of `h`. For `hashableFr` and
    `hashableG1 E.g1` that is true definitionally: the reading function is the decoder the
    dispatch reaches for (`hashableFr_readRepr_eq`, `hashableG1_readRepr_eq`, both `rfl`).

    Unlike `hashableG1_allowed`, which holds for every codec,
    `Hashable.Dispatchable E (hashableG1 c)` can be false for a codec `c` other than `E.g1`:
    the dispatch decodes with `E.g1`, so what another codec accepts need not be accepted by
    it. So every G1-reading transfer lemma here carries the hypothesis
    `(hg1 : Hashable.Dispatchable E (hashableG1 g1))` rather than discharging it, and it is
    discharged where the pipeline codec is `E.g1`: at `presDecoded_prepare` and at the
    `Pcs.kzg` call sites. `hashableG1_dispatchable` is stated for `hashableG1 E.g1` only, and
    `dispatchable_refutesOtherReader` below says why it cannot be generalised.

    `Transcript.LogDecoded E` is stronger than `Transcript.LogWidths`:
    `logDecoded_imp_logWidths` proves the implication and `logWidths_not_logDecoded` refutes
    the converse. The `PresWidths` walk is kept anyway: `decodeRust_recorded` and
    `msgWire_logDispatch` are stated against it.

    The `Pcs` hypothesis is as in the two other walks: `presDecoded_verifyAlgebraicConstraints`
    carries it as `hpcs` and `presDecoded_prepare` discharges it with
    `PresDecoded.multiPrepare` for `Pcs.kzg`.

    The hazards of the module docstring are respected: no reduction of `natToBytesLowFirst`
    with a symbolic value (the squeeze steps go through `replaceState`, which keeps the new
    state a variable, and the exhibits build transcripts by hand); the explicit `StateT`
    unfolding set in the algebraic walk. Two more: `StateT.pure` is spelled out, because
    inside a theorem named `PresDecoded.foo` the name `pure` resolves to `PresDecoded.pure`;
    and anonymous-structure updates are written on one line.

    Witnesses and refutations, per new lemma: `hashableFr_dispatchable` and
    `hashableG1_dispatchable` against `dispatchable_refutesOtherReader` and
    `hashableU32_not_dispatchable`; `logDecoded_witness` against
    `logDecoded_refutesWrongSize`; `logDecoded_mapM_some` against
    `logDecoded_mapM_refutesUndecodable`; `logDecoded_imp_logWidths` against
    `logWidths_not_logDecoded`; and `set_not_PresDecoded` for the walk predicate. -/

/-- **`Hashable.Dispatchable E h`.** Every byte string the own reader of `h` accepts is a
    byte string the per-record decoder `decodeRust` dispatches to at that width also
    accepts. This is the fact the log cannot record and the codec lemma needs: a read that
    succeeded must leave behind a record the decoder can read back. -/
def Hashable.Dispatchable {T : Type} (E : VerifierEnv p G₁ G₂ Gₜ) (h : Hashable T) : Prop :=
  ∀ (b : Bytes) (v : T), h.readRepr? b = some v →
    ∃ m, logDispatch E (h.width, b) = some m

/-- The scalar reader decodes with `frOfRepr?`, the function the dispatch reaches for at
    width 32, by `rfl`. With `hashableG1_readRepr_eq` this is why the two verifier-path
    readers are dispatchable: the function that accepted the bytes during the read is the
    function the dispatch uses at that width. -/
theorem hashableFr_readRepr_eq (b : Bytes) :
    (hashableFr (p := p)).readRepr? b = frOfRepr? (p := p) b := rfl

/-- The compressed-G1 reader decodes with its codec's `ofCompressed?`; the G1 twin of
    `hashableFr_readRepr_eq`. -/
theorem hashableG1_readRepr_eq {H : Type} (c : G1Codec H) (b : Bytes) :
    (hashableG1 c).readRepr? b = c.ofCompressed? b := rfl

/-- At the scalar width the dispatch is `frOfRepr?`, and at the G1 width it is the
    `ofCompressed?` of the environment's own codec. These two equations are the whole
    content of `Dispatchable`, stated where the width tests are already resolved - and
    they are where the second arm's codec choice is visible: a different codec does not
    appear on the right-hand side. -/
theorem logDispatch_at_fr (E : VerifierEnv p G₁ G₂ Gₜ) (b : Bytes) :
    logDispatch E (32, b) = (frOfRepr? (p := p) b).map Msg.fr := by
  unfold logDispatch
  dsimp only []
  rw [hashableG1_width, hashableFr_width]
  rw [ite_eq_right (by decide : ¬ ((32 : Nat) == g1CompressedWidth)),
    ite_eq_left (by decide : (32 : Nat) == (32 : Nat))]

/-- At the G1 width the dispatch is the environment codec's `ofCompressed?`, wrapped as a G1
    message. -/
theorem logDispatch_at_g1 (E : VerifierEnv p G₁ G₂ Gₜ) (b : Bytes) :
    logDispatch E (g1CompressedWidth, b) = (E.g1.ofCompressed? b).map Msg.g1 := by
  unfold logDispatch
  dsimp only []
  rw [hashableG1_width]
  rw [ite_eq_left (by decide : (g1CompressedWidth : Nat) == g1CompressedWidth)]

/-- The scalar reader is dispatchable for every environment: its `readRepr?` is
    `frOfRepr?`, its width is 32, and 32 selects the `frOfRepr?` arm. -/
theorem hashableFr_dispatchable (E : VerifierEnv p G₁ G₂ Gₜ) :
    Hashable.Dispatchable E (hashableFr (p := p)) := by
  intro b v hv
  have hv2 : frOfRepr? (p := p) b = some v := hv
  refine ⟨Msg.fr v, ?_⟩
  rw [hashableFr_width, logDispatch_at_fr, hv2]
  rfl

/-- The compressed-G1 reader is dispatchable for the environment's own codec. This is the
    form that holds for every environment: the dispatch decodes with `E.g1`, so the reader
    that agrees with it is `hashableG1 E.g1`; for another codec it can fail
    (`dispatchable_refutesOtherReader` shows the same for a scalar-width reader). -/
theorem hashableG1_dispatchable (E : VerifierEnv p G₁ G₂ Gₜ) :
    Hashable.Dispatchable E (hashableG1 E.g1) := by
  intro b v hv
  rw [hashableG1_readRepr_eq] at hv
  refine ⟨Msg.g1 v, ?_⟩
  rw [hashableG1_width, logDispatch_at_g1, hv]
  rfl

/-- **The decodability condition.** Every record the transcript has logged is a record the
    decoder can read back. Where `LogWidths` asked only which WIDTH came in, this asks
    whether the bytes decode, the question `decodeRust` asks. -/
def Transcript.LogDecoded (E : VerifierEnv p G₁ G₂ Gₜ) (t : Transcript) : Prop :=
  ∀ rec ∈ t.log.toList, ∃ m, logDispatch E rec = some m

/-- Replacing the hasher state cannot touch the logged bytes - the same shape, and for the
    same reason, as `Transcript.Tiled.replaceState`. -/
theorem Transcript.LogDecoded.replaceState (E : VerifierEnv p G₁ G₂ Gₜ)
    {t : Transcript} (ht : Transcript.LogDecoded E t) {s : Bytes} :
    Transcript.LogDecoded E ({ t with state := s }) := ht

/-- A freshly initialised transcript has a decodable log: its log is empty. -/
theorem Transcript.LogDecoded.initFromBytes (E : VerifierEnv p G₁ G₂ Gₜ) (bytes : Bytes) :
    Transcript.LogDecoded E (Transcript.initFromBytes bytes) := by
  intro rec hmem
  simp [Transcript.initFromBytes] at hmem

/-- A transcript freshly initialised with any hash has a decodable log. -/
theorem Transcript.LogDecoded.initWithHash (E : VerifierEnv p G₁ G₂ Gₜ)
    (H : Bytes → H256) (bytes : Bytes) :
    Transcript.LogDecoded E (Transcript.initWithHash H bytes) := by
  intro rec hmem
  simp [Transcript.initWithHash] at hmem

/-- Absorb logs nothing: only `Transcript.read` writes `log`. -/
theorem Transcript.LogDecoded.common (E : VerifierEnv p G₁ G₂ Gₜ) {T : Type}
    (h : Hashable T) {t : Transcript} (ht : Transcript.LogDecoded E t) (input : T) :
    Transcript.LogDecoded E (t.common h input) := ht

/-- Squeezing keeps the log decodable: `squeeze` changes only the hasher state. -/
theorem Transcript.LogDecoded.squeeze (E : VerifierEnv p G₁ G₂ Gₜ) {t : Transcript}
    (ht : Transcript.LogDecoded E t) : Transcript.LogDecoded E (t.squeeze).2 := by
  cases t with | mk st buf pos h log => exact Transcript.LogDecoded.replaceState E ht

/-- Squeezing a challenge keeps the log decodable. -/
theorem Transcript.LogDecoded.squeezeChallenge (E : VerifierEnv p G₁ G₂ Gₜ) {t : Transcript}
    (ht : Transcript.LogDecoded E t) : Transcript.LogDecoded E (t.squeezeChallenge (p := p)).2 := by
  cases t with | mk st buf pos h log => exact Transcript.LogDecoded.replaceState E ht

/-- **The step.** A successful read of a dispatchable hashable extends the decodable log
    by exactly the record it logged. `Transcript.read` is the one place a new record enters
    the log, and this is the one place `Dispatchable` is consumed. -/
theorem Transcript.LogDecoded.read (E : VerifierEnv p G₁ G₂ Gₜ) {T : Type} (h : Hashable T)
    (hh : Hashable.Dispatchable E h) {t : Transcript} (ht : Transcript.LogDecoded E t)
    {val : T} {t' : Transcript} (hrun : t.read h = .ok (val, t')) :
    Transcript.LogDecoded E t' := by
  -- Same case split as `Transcript.Tiled.read`, on `bytesTake` then `readRepr?`, the failing cases
  -- contradicting `hrun`. On success the new log is the old one with one record pushed: an old
  -- record decodes by `ht`, and the new record decodes by `hh` applied to the bytes `readRepr?`
  -- accepted (`hrr`).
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
          have key : t.read h = .ok (val', Transcript.common h
              ({ t with pos := t.pos + h.width, log := t.log.push (h.width, repr) }) val') := by
            simp only [Transcript.read, hbt, hrr]
          have hpair : (val, t') = (val', Transcript.common h
              ({ t with pos := t.pos + h.width, log := t.log.push (h.width, repr) }) val') := by
            simpa using hrun.symm.trans key
          have hteq : t' = Transcript.common h
              ({ t with pos := t.pos + h.width, log := t.log.push (h.width, repr) }) val' :=
            congrArg Prod.snd hpair
          subst hteq
          refine Transcript.LogDecoded.common E h ?_ val'
          intro rec hmem
          rw [Array.toList_push] at hmem
          rcases List.mem_append.mp hmem with hold | hnew
          · exact ht rec hold
          · rw [List.mem_singleton] at hnew
            cases hnew
            exact hh repr val' hrr

/-- n reads in order log n decodable records and nothing else. -/
theorem Transcript.LogDecoded.readN (E : VerifierEnv p G₁ G₂ Gₜ) {T : Type}
    (h : Hashable T) (hh : Hashable.Dispatchable E h) {t : Transcript}
    (ht : Transcript.LogDecoded E t) (n : Nat) {vs : Array T} {t' : Transcript}
    (hrun : t.readN h n = .ok (vs, t')) : Transcript.LogDecoded E t' := by
  -- As `Transcript.Tiled.readN`: generalise `readN.go` over counter, accumulator and transcript,
  -- induct on the counter, and use `Transcript.LogDecoded.read` for the first read.
  have key : ∀ (n : Nat) (acc : Array T) (t : Transcript), Transcript.LogDecoded E t →
      ∀ (vs : Array T) (t' : Transcript),
      Transcript.readN.go h t acc n = .ok (vs, t') → Transcript.LogDecoded E t' := by
    intro n
    induction n with
    | zero =>
        intro acc t ht vs t' hrun
        simp only [Transcript.readN.go] at hrun
        obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair hrun)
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
                exact ih (acc.push v) t₂
                  (Transcript.LogDecoded.read E h hh ht hread) vs t' hrun
  exact key n #[] t ht vs t' hrun

/-- **The third pipeline predicate**, alongside `Pres` (where the cursor got to) and
    `PresWidths` (which widths came in): whether every record the action appends to the log
    is one the decoder can read back. The three are independent in one direction and ordered
    in the other: `PresDecoded E` implies `PresWidths` via `Transcript.logDecoded_imp_logWidths`, the converse is refuted by
    `logWidths_not_logDecoded`, and neither says anything about the cursor, so neither
    implies `Pres` and `Pres` implies neither. The codec lemma needs `Pres` for where the
    bytes came from and `PresDecoded` for whether they read back - which is why there are
    three walks and not two. -/
def PresDecoded {T : Type} (E : VerifierEnv p G₁ G₂ Gₜ) (m : TranscriptM T) : Prop :=
  ∀ (t t' : Transcript) (a : T), Transcript.LogDecoded E t →
    m.run t = .ok (a, t') → Transcript.LogDecoded E t'

/-- Pointwise equality of runs transfers `PresDecoded` - the third twin of the transfer
    principle the algebraic walk needs, where `cases h : m.run s` on a hypothesis cannot
    abstract the scrutinee but the goal form can. -/
theorem PresDecoded.congr_of_run_eq {α : Type} (E : VerifierEnv p G₁ G₂ Gₜ)
    {m n : TranscriptM α} (h : ∀ s, m.run s = n.run s) (hm : PresDecoded E m) :
    PresDecoded E n := by
  intro t t' a ht hrun
  exact hm t t' a ht ((h t).trans hrun)

/-! #### Closure: the same constructs `Pres` and `PresWidths` are closed under

    Every lemma below is the literal twin of the `PresWidths` one of the same name, with
    `LogWidths` replaced by `LogDecoded E` and `h.AllowedWidth` replaced by
    `Hashable.Dispatchable E h`. Each carries a one-line docstring naming its twin and no
    second copy of the twin's prose, which would be a second thing to let drift. The
    differences are in the hypotheses the G1-reading lemmas carry; see the section header. -/



/-- The `PresDecoded` twin of `PresWidths.pure`. -/
theorem PresDecoded.pure (E : VerifierEnv p G₁ G₂ Gₜ) {T : Type} (x : T) : PresDecoded E (StateT.pure x : TranscriptM T) := by
  intro t t' a ht h
  obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair h)
  exact ht



/-- The `PresDecoded` twin of `PresWidths.lift`. -/
theorem PresDecoded.lift (E : VerifierEnv p G₁ G₂ Gₜ) {T : Type} (e : Except Fault T) : PresDecoded E (StateT.lift e) := by
  intro t t' a ht h
  cases e with
  | error _ => cases h
  | ok x =>
      obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair h)
      exact ht



/-- The `PresDecoded` twin of `PresWidths.get`. -/
theorem PresDecoded.get (E : VerifierEnv p G₁ G₂ Gₜ) : PresDecoded E (StateT.get : TranscriptM Transcript) := by
  intro t t' a ht h
  obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair h)
  exact ht



/-- The `PresDecoded` twin of `PresWidths.bind`. -/
theorem PresDecoded.bind (E : VerifierEnv p G₁ G₂ Gₜ) {α β : Type} {m : TranscriptM α} {f : α → TranscriptM β}
    (hm : PresDecoded E m) (hf : ∀ x, PresDecoded E (f x)) : PresDecoded E (m >>= f) := by
  -- As `PresWidths.bind`: case on `m t`; an error cannot produce `.ok`, and on `.ok (a, t₁)` chain
  -- `hm` and `hf a`.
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



/-- The `PresDecoded` twin of `PresWidths.seq`. -/
theorem PresDecoded.seq (E : VerifierEnv p G₁ G₂ Gₜ) {α β : Type} {m : TranscriptM α} {n : TranscriptM β}
    (hm : PresDecoded E m) (hn : PresDecoded E n) : PresDecoded E (m >>= fun _ => n) :=
  PresDecoded.bind (E) hm (fun _ => hn)



/-- The `PresDecoded` twin of `PresWidths.ite`. -/
theorem PresDecoded.ite (E : VerifierEnv p G₁ G₂ Gₜ) {α : Type} {c : Prop} [inst : Decidable c] {m n : TranscriptM α}
    (hm : PresDecoded E m) (hn : PresDecoded E n) : PresDecoded E (if c then m else n) := by
  split
  · exact hm
  · exact hn



/-- The `PresDecoded` twin of `PresWidths.fmap`. -/
theorem PresDecoded.fmap (E : VerifierEnv p G₁ G₂ Gₜ) {α β : Type} (g : α → β) {m : TranscriptM α} (hm : PresDecoded E m) :
    PresDecoded E (g <$> m) := by
  -- As `PresWidths.fmap`: case on `m t`; the error case cannot produce `.ok`, and in the ok case
  -- the final state is `m`'s own, so `hm` applies.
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
          obtain ⟨h1, rfl⟩ := pair_eq (ok_pair h3)
          subst h1
          exact hm t t₁ a ht hrun



/-- The `PresDecoded` twin of `PresWidths.guard`. -/
theorem PresDecoded.guard (E : VerifierEnv p G₁ G₂ Gₜ) {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : PresDecoded E k) (h : α → PresDecoded E k) :
    PresDecoded E (if c then ((throw f : TranscriptM α) >>= fun _ => k) else k) :=
  PresDecoded.ite (E) (α := β) (c := c) (PresDecoded.bind (E) (PresDecoded.lift (E) (Except.error f)) h) hk



/-- The `PresDecoded` twin of `PresWidths.guard'`. -/
theorem PresDecoded.guard' (E : VerifierEnv p G₁ G₂ Gₜ) {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : PresDecoded E k) (h : α → PresDecoded E k) :
    PresDecoded E (if c then k else ((throw f : TranscriptM α) >>= fun _ => k)) :=
  PresDecoded.ite (E) (α := β) (c := c) hk (PresDecoded.bind (E) (PresDecoded.lift (E) (Except.error f)) h)



/-- The `PresDecoded` twin of `PresWidths.read`: a read of a dispatchable hashable keeps the log
    decodable. -/
theorem PresDecoded.read (E : VerifierEnv p G₁ G₂ Gₜ) {T : Type} (h : Hashable T) (hh : Hashable.Dispatchable E h) :
    PresDecoded E (tmRead h) := by
  intro s t' a ht hrun
  cases s with
  | mk st buf pos hash log =>
      rw [tmRead_run_fields h st buf pos hash log] at hrun
      exact Transcript.LogDecoded.read (E) h hh ht hrun



/-- The `PresDecoded` twin of `PresWidths.readN`. -/
theorem PresDecoded.readN (E : VerifierEnv p G₁ G₂ Gₜ) {T : Type} (h : Hashable T) (hh : Hashable.Dispatchable E h) (n : Nat) :
    PresDecoded E (tmReadN h n) := by
  intro s t' a ht hrun
  cases s with
  | mk st buf pos hash log =>
      rw [tmReadN_run_fields h st buf pos hash log n] at hrun
      exact Transcript.LogDecoded.readN (E) h hh ht n hrun



/-- The `PresDecoded` twin of `PresWidths.common`. -/
theorem PresDecoded.common (E : VerifierEnv p G₁ G₂ Gₜ) {T : Type} (h : Hashable T) (input : T) :
    PresDecoded E (tmCommon h input) := by
  intro s t' a ht hrun
  cases s with
  | mk st buf pos hash log =>
      rw [tmCommon_run_fields h st buf pos hash log input] at hrun
      obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair hrun)
      exact Transcript.LogDecoded.common (E) h ht input



/-- The `PresDecoded` twin of `PresWidths.squeezeChallenge`. -/
theorem PresDecoded.squeezeChallenge (E : VerifierEnv p G₁ G₂ Gₜ) :
    PresDecoded E (tmSqueezeChallenge (p := p)) := by
  intro s t' a ht hrun
  cases s with
  | mk st buf pos hash log =>
      rw [tmSqueeze_run_fields (p := p) st buf pos hash log] at hrun
      obtain ⟨rfl, rfl⟩ := pair_eq (ok_pair hrun)
      exact Transcript.LogDecoded.squeezeChallenge (E) ht



/-- The `PresDecoded` twin of `PresWidths.listFoldlM`. -/
theorem PresDecoded.listFoldlM (E : VerifierEnv p G₁ G₂ Gₜ) {α β : Type} {f : β → α → TranscriptM β}
    (hf : ∀ b x, PresDecoded E (f b x)) :
    ∀ (l : List α) (init : β), PresDecoded E (List.foldlM (init := init) f l) := by
  intro l
  induction l with
  | nil => intro init; exact PresDecoded.pure (E) _
  | cons a t ih =>
      intro init
      rw [List.foldlM_cons]
      refine PresDecoded.bind (E) (hf init _) (fun b => ih b)



/-- The `PresDecoded` twin of `PresWidths.listMapM`. -/
theorem PresDecoded.listMapM (E : VerifierEnv p G₁ G₂ Gₜ) {α β : Type} (l : List α) {f : α → TranscriptM β}
    (hf : ∀ x, PresDecoded E (f x)) : PresDecoded E (List.mapM f l) := by
  induction l with
  | nil => exact PresDecoded.pure (E) _
  | cons a t ih =>
      rw [List.mapM_cons]
      refine PresDecoded.bind (E) (hf _) (fun _ => ?_)
      refine PresDecoded.bind (E) ih (fun _ => PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.arrayFoldlM`. -/
theorem PresDecoded.arrayFoldlM (E : VerifierEnv p G₁ G₂ Gₜ) {α β : Type} {f : β → α → TranscriptM β}
    (hf : ∀ b x, PresDecoded E (f b x)) (init : β) (as : Array α) :
    PresDecoded E (Array.foldlM (init := init) f as) := by
  rw [← Array.foldlM_toList]
  exact PresDecoded.listFoldlM (E) hf as.toList init



/-- The `PresDecoded` twin of `PresWidths.arrayMapM`. -/
theorem PresDecoded.arrayMapM (E : VerifierEnv p G₁ G₂ Gₜ) {α β : Type} (as : Array α) {f : α → TranscriptM β}
    (hf : ∀ x, PresDecoded E (f x)) : PresDecoded E (Array.mapM f as) := by
  rw [Array.mapM_eq_foldlM]
  refine PresDecoded.arrayFoldlM (E) (fun bs a => PresDecoded.fmap (E) _ (hf a)) #[] as



/-- The `PresDecoded` twin of `PresWidths.listForIn`. -/
theorem PresDecoded.listForIn (E : VerifierEnv p G₁ G₂ Gₜ) {α β : Type} (l : List α) (init : β)
    {f : α → β → TranscriptM (ForInStep β)} (hf : ∀ x b, PresDecoded E (f x b)) :
    PresDecoded E (forIn l init f) := by
  classical
  rw [List.forIn_eq_foldlM]
  refine PresDecoded.fmap (E) _ (PresDecoded.listFoldlM (E) ?_ l (ForInStep.yield init))
  intro b x
  cases b with
  | yield b => exact hf x b
  | done b => exact PresDecoded.pure (E) _



/-- The `PresDecoded` twin of `PresWidths.arrayForIn`. -/
theorem PresDecoded.arrayForIn (E : VerifierEnv p G₁ G₂ Gₜ) {α β : Type} (as : Array α) (init : β)
    {f : α → β → TranscriptM (ForInStep β)} (hf : ∀ x b, PresDecoded E (f x b)) :
    PresDecoded E (forIn as init f) := by
  rw [← Array.forIn_toList]
  exact PresDecoded.listForIn (E) as.toList init hf



/-- The `PresDecoded` twin of `PresWidths.readMultiplicities`. -/
theorem PresDecoded.readMultiplicities (E : VerifierEnv p G₁ G₂ Gₜ) {F : Type} {G₁ : Type}
    (argument : LogupChunkedArgument F) (h : Hashable G₁) (hh : Hashable.Dispatchable E h) :
    PresDecoded E (Logup.readMultiplicities argument h) := by
  unfold Logup.readMultiplicities
  refine PresDecoded.bind (E) (PresDecoded.read (E) h hh) (fun _ => PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.trashReadCommitted`. -/
theorem PresDecoded.trashReadCommitted (E : VerifierEnv p G₁ G₂ Gₜ) {F : Type} {G₁ : Type}
    (argument : TrashArgument F) (h : Hashable G₁) (hh : Hashable.Dispatchable E h) :
    PresDecoded E (Trash.readCommitted argument h) := by
  unfold Trash.readCommitted
  refine PresDecoded.bind (E) (PresDecoded.read (E) h hh) (fun _ => PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.readCommitment`. -/
theorem PresDecoded.readCommitment (E : VerifierEnv p G₁ G₂ Gₜ) {G₁ : Type}
    (cm : Logup.CommittedMultiplicities G₁) (nbChunks : Nat) (h : Hashable G₁)
    (hh : Hashable.Dispatchable E h) :
    PresDecoded E (Logup.CommittedMultiplicities.readCommitment cm nbChunks h) := by
  unfold Logup.CommittedMultiplicities.readCommitment
  refine PresDecoded.bind (E) (PresDecoded.readN (E) h hh _) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.read (E) h hh) (fun _ => PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.hashInto`. -/
theorem PresDecoded.hashInto (E : VerifierEnv p G₁ G₂ Gₜ) {G₁ : Type} [Group G₁]
    [PrimeOrderWith G₁ p] [Module (ZMod p) (Additive G₁)]
    (vk : VerifyingKey (Fr p) G₁) : PresDecoded E (VerifyingKey.hashInto vk) := by
  unfold VerifyingKey.hashInto
  exact PresDecoded.common (E) hashableFr vk.transcriptRepr



/-- The `PresDecoded` twin of `PresWidths.permReadProductCommitments`. -/
theorem PresDecoded.permReadProductCommitments (E : VerifierEnv p G₁ G₂ Gₜ) {G₁ : Type} (perm : PermutationArgument)
    (csDegree : Nat) (h : Hashable G₁) (hh : Hashable.Dispatchable E h) :
    PresDecoded E (Permutation.readProductCommitments perm csDegree h) := by
  unfold Permutation.readProductCommitments
  refine PresDecoded.ite (E) ?_ ?_
  · refine PresDecoded.bind (E) (PresDecoded.readN (E) h hh _) (fun _ => PresDecoded.pure (E) _)
  · intro t t' a ht h
    cases h



/-- The `PresDecoded` twin of `PresWidths.permVKevaluate`. -/
theorem PresDecoded.permVKevaluate (E : VerifierEnv p G₁ G₂ Gₜ) {G₁ : Type}
    (vk : Permutation.VerifyingKey G₁) :
    PresDecoded E (Permutation.VerifyingKey.evaluate (p := p) vk) := by
  unfold Permutation.VerifyingKey.evaluate
  refine PresDecoded.bind (E)
    (PresDecoded.readN (E) (hashableFr (p := p)) (hashableFr_dispatchable E) _) (fun _ => PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.permCommittedEvaluate`. -/
theorem PresDecoded.permCommittedEvaluate (E : VerifierEnv p G₁ G₂ Gₜ) {G₁ : Type}
    (coms : Permutation.Committed G₁) :
    PresDecoded E (Permutation.Committed.evaluate (p := p) coms) := by
  unfold Permutation.Committed.evaluate
  refine PresDecoded.bind (E) (PresDecoded.listForIn (E) (List.range coms.permutationProductCommitments.size)
      (#[] : Array (Permutation.SetEvaluated (Fr p))) (fun i s => ?_)) (fun _ => PresDecoded.pure (E) _)
  refine PresDecoded.bind (E) (PresDecoded.read (E) (hashableFr (p := p)) (hashableFr_dispatchable E)) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.read (E) (hashableFr (p := p)) (hashableFr_dispatchable E)) (fun _ => ?_)
  refine PresDecoded.ite (E)
      (PresDecoded.bind (E) (PresDecoded.read (E) (hashableFr (p := p)) (hashableFr_dispatchable E))
        (fun _ => PresDecoded.pure (E) _)) (PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.logupEvaluate`. -/
theorem PresDecoded.logupEvaluate (E : VerifierEnv p G₁ G₂ Gₜ) {G₁ : Type}
    (coms : Logup.Committed G₁) : PresDecoded E (Logup.Committed.evaluate (p := p) coms) := by
  unfold Logup.Committed.evaluate
  refine PresDecoded.bind (E) (PresDecoded.read (E) (hashableFr (p := p)) (hashableFr_dispatchable E)) (fun _ => ?_)
  refine PresDecoded.bind (E)
    (PresDecoded.readN (E) (hashableFr (p := p)) (hashableFr_dispatchable E) _) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.read (E) (hashableFr (p := p)) (hashableFr_dispatchable E)) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.read (E) (hashableFr (p := p)) (hashableFr_dispatchable E))
    (fun _ => PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.trashEvaluate`. -/
theorem PresDecoded.trashEvaluate (E : VerifierEnv p G₁ G₂ Gₜ) {G₁ : Type}
    (coms : Trash.Committed G₁) : PresDecoded E (Trash.Committed.evaluate (p := p) coms) := by
  unfold Trash.Committed.evaluate
  refine PresDecoded.bind (E) (PresDecoded.read (E) (hashableFr (p := p)) (hashableFr_dispatchable E))
    (fun _ => PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.addDummies`. -/
theorem PresDecoded.addDummies (E : VerifierEnv p G₁ G₂ Gₜ) {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (queries : Array (VerifierQuery (Fr p) G₁)) :
    PresDecoded E (MultiPrepare.addDummies (G₂ := G₂) (Gₜ := Gₜ) g1 queries) := by
  -- As `PresWidths.addDummies`, with the scalar read discharged by `hashableFr_dispatchable`.
  unfold MultiPrepare.addDummies
  refine PresDecoded.bind (E) (PresDecoded.lift (E) _) (fun dummies => ?_)
  refine PresDecoded.listFoldlM (E) (fun qs x => ?_) dummies queries
  refine PresDecoded.bind (E) (PresDecoded.read (E) (hashableFr (p := p)) (hashableFr_dispatchable E))
    (fun eval => ?_)
  cases hq : qs[x.1]? with
  | none =>
      show PresDecoded E (throw (Fault.panic "proofs/src/poly/kzg/mod.rs:349"))
      exact (PresDecoded.lift (E) (Except.error (Fault.panic "proofs/src/poly/kzg/mod.rs:349"))
        : PresDecoded E (throw (Fault.panic "proofs/src/poly/kzg/mod.rs:349")))
  | some o =>
      exact PresDecoded.pure (E) _



/-- The `PresDecoded` twin of `PresWidths.phaseA`. -/
theorem PresDecoded.phaseA (E : VerifierEnv p G₁ G₂ Gₜ) {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (feat : Features)
    (dummyQueries : Bool) (queries : Array (VerifierQuery (Fr p) G₁)) :
    PresDecoded E (phaseA (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat dummyQueries queries) := by
  -- As `PresWidths.phaseA`: split on `dummyQueries` and close both chains of binds by the closure
  -- lemmas.
  unfold Midfall.Halo2.phaseA
  refine PresDecoded.ite (E) (α := MultiPrepare.PhaseA (Fr p) G₁)
      (c := dummyQueries) ?_ ?_
  · refine PresDecoded.bind (E) (PresDecoded.addDummies (E) g1 queries) (fun _ => ?_)
    refine PresDecoded.bind (E) (PresDecoded.squeezeChallenge (E)) (fun _ => ?_)
    refine PresDecoded.bind (E) (PresDecoded.squeezeChallenge (E)) (fun _ => ?_)
    refine PresDecoded.bind (E) (PresDecoded.lift (E) _) (fun _ => ?_)
    refine PresDecoded.bind (E) (PresDecoded.lift (E) _) (fun _ => PresDecoded.pure (E) _)
  · refine PresDecoded.bind (E) (PresDecoded.pure (E) queries) (fun _ => ?_)
    refine PresDecoded.bind (E) (PresDecoded.squeezeChallenge (E)) (fun _ => ?_)
    refine PresDecoded.bind (E) (PresDecoded.squeezeChallenge (E)) (fun _ => ?_)
    refine PresDecoded.bind (E) (PresDecoded.lift (E) _) (fun _ => ?_)
    refine PresDecoded.bind (E) (PresDecoded.lift (E) _) (fun _ => PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.phaseB`; the G1 read needs `hg1`. -/
theorem PresDecoded.phaseB (E : VerifierEnv p G₁ G₂ Gₜ) {G₁ : Type}
    (g1 : G1Codec G₁) (hg1 : Hashable.Dispatchable E (hashableG1 g1)) (fc : FieldConsts (Fr p)) (feat : Features)
    (a : MultiPrepare.PhaseA (Fr p) G₁) :
    PresDecoded E (phaseB g1 fc feat a) := by
  unfold Midfall.Halo2.phaseB
  refine PresDecoded.bind (E) (PresDecoded.read (E) (hashableG1 g1) (hg1)) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.squeezeChallenge (E)) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.listMapM (E) (List.range a.qEvalSets.size)
      (fun _ => PresDecoded.read (E) (hashableFr (p := p)) (hashableFr_dispatchable E))) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.lift (E) _) (fun _ => PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.phaseC`; the G1 read needs `hg1`. -/
theorem PresDecoded.phaseC (E : VerifierEnv p G₁ G₂ Gₜ) {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (hg1 : Hashable.Dispatchable E (hashableG1 g1)) (fc : FieldConsts (Fr p)) (feat : Features)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁) :
    PresDecoded E (phaseC (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat a b) := by
  unfold Midfall.Halo2.phaseC
  refine PresDecoded.bind (E) (PresDecoded.squeezeChallenge (E)) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.lift (E) _) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.lift (E) _) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.read (E) (hashableG1 g1) (hg1))
    (fun _ => PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.multiPrepare`; the G1 reads need `hg1`. -/
theorem PresDecoded.multiPrepare (E : VerifierEnv p G₁ G₂ Gₜ) {G₁ G₂ Gₜ : Type}
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (g1 : G1Codec G₁) (hg1 : Hashable.Dispatchable E (hashableG1 g1)) (fc : FieldConsts (Fr p)) (feat : Features)
    (dummyQueries : Bool) (queries : Array (VerifierQuery (Fr p) G₁)) :
    PresDecoded E (multiPrepare (G₂ := G₂) (Gₜ := Gₜ) g1 fc feat dummyQueries
      queries) := by
  unfold Midfall.Halo2.multiPrepare
  refine PresDecoded.bind (E) (PresDecoded.phaseA (E) g1 fc feat dummyQueries queries)
    (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.phaseB (E) g1 hg1 fc feat _) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.phaseC (E) g1 hg1 fc feat _ _) (fun _ => PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.readFixedEvals`. -/
theorem PresDecoded.readFixedEvals (E : VerifierEnv p G₁ G₂ Gₜ)
    (cs : ConstraintSystem (Fr p)) :
    PresDecoded E (Verifier.readFixedEvals (p := p) cs) := by
  -- As `PresWidths.readFixedEvals`, with the scalar `readN` discharged by
  -- `hashableFr_dispatchable`.
  unfold Verifier.readFixedEvals
  apply PresDecoded.guard (E)
  · refine PresDecoded.bind (E)
      (PresDecoded.readN (E) (hashableFr (p := p)) (hashableFr_dispatchable E) _) (fun read => ?_)
    refine PresDecoded.bind (E) (PresDecoded.listFoldlM (E) (fun acc step => ?_)
        (List.zip (List.range cs.fixedQueries.size) cs.fixedQueries.toList) read.toList)
        (fun _ => PresDecoded.pure (E) _)
    refine PresDecoded.ite (E) (α := List (Fr p)) (c := cs.hasSimpleSelectorCol step.2.1.index)
      (PresDecoded.lift (E) _) (PresDecoded.pure (E) _)
  · intro z
    refine PresDecoded.bind (E)
      (PresDecoded.readN (E) (hashableFr (p := p)) (hashableFr_dispatchable E) _) (fun read => ?_)
    refine PresDecoded.bind (E) (PresDecoded.listFoldlM (E) (fun acc step => ?_)
        (List.zip (List.range cs.fixedQueries.size) cs.fixedQueries.toList) read.toList)
        (fun _ => PresDecoded.pure (E) _)
    refine PresDecoded.ite (E) (α := List (Fr p)) (c := cs.hasSimpleSelectorCol step.2.1.index)
      (PresDecoded.lift (E) _) (PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.readAlgebra`; the G1 reads need `hg1`. -/
theorem PresDecoded.readAlgebra (E : VerifierEnv p G₁ G₂ Gₜ) {G₁ : Type}
    (g1 : G1Codec G₁) (hg1 : Hashable.Dispatchable E (hashableG1 g1)) (feat : Features) (vk : VerifyingKey (Fr p) G₁)
    (permutations : Array (Permutation.Committed G₁))
    (lookups : Array (Array (Logup.Committed G₁)))
    (trashcans : Array (Array (Trash.Committed G₁)))
    (nbCommitted numProofs : Nat) (instances : Array (Array (Array (Fr p)))) :
    PresDecoded E (Verifier.readAlgebra (p := p) g1 feat vk permutations lookups trashcans
      nbCommitted numProofs instances) := by
  -- As `PresWidths.readAlgebra`, step for step, with the G1 reads discharged by `hg1` and the
  -- scalar reads by `hashableFr_dispatchable`.
  unfold Verifier.readAlgebra
  refine PresDecoded.bind (E)
    (PresDecoded.readN (E) (hashableG1 g1) (hg1) _) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.squeezeChallenge (E)) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.lift (E) _) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.listMapM (E) instances.toList (fun row =>
      PresDecoded.listMapM (E) vk.cs.instanceQueries.toList (fun q => ?_))) (fun _ => ?_)
  · refine PresDecoded.ite (E) (α := Fr p) (c := q.1.index < nbCommitted)
      (PresDecoded.read (E) (hashableFr (p := p)) (hashableFr_dispatchable E)) ?_
    dsimp only
    cases hq : row[q.1.index - nbCommitted]? with
    | none =>
        exact (PresDecoded.lift (E) (Except.error (Fault.panic "proofs/src/plonk/verifier.rs:366"))
          : PresDecoded E (throw (Fault.panic "proofs/src/plonk/verifier.rs:366")))
    | some col =>
        dsimp only
        apply PresDecoded.guard' (E)
        · exact PresDecoded.lift (E) _
        · intro z
          exact PresDecoded.lift (E) _
  refine PresDecoded.bind (E) (PresDecoded.listMapM (E) (List.range numProofs)
      (fun _ => PresDecoded.readN (E) (hashableFr (p := p)) (hashableFr_dispatchable E) _)) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.readFixedEvals (E) vk.cs) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.permVKevaluate (E) vk.permutation) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.listMapM (E) permutations.toList (fun pc =>
      PresDecoded.permCommittedEvaluate (E) pc)) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.listMapM (E) lookups.toList (fun row =>
      PresDecoded.listMapM (E) row.toList (fun l => PresDecoded.logupEvaluate (E) l))) (fun _ => ?_)
  refine PresDecoded.bind (E) (PresDecoded.listMapM (E) trashcans.toList (fun row =>
      PresDecoded.listMapM (E) row.toList (fun t => PresDecoded.trashEvaluate (E) t)))
      (fun _ => PresDecoded.pure (E) _)



/-- The `PresDecoded` twin of `PresWidths.guardWhen`. -/
theorem PresDecoded.guardWhen (E : VerifierEnv p G₁ G₂ Gₜ) {α β : Type} {c : Prop} [inst : Decidable c] (f : Fault)
    (k : TranscriptM β) (hk : PresDecoded E k) :
    PresDecoded E (if c then ((throw f : TranscriptM α) >>= fun _ => k) else k) :=
  PresDecoded.ite (E) (α := β) (c := c)
    (PresDecoded.bind (E) (PresDecoded.lift (E) (Except.error f)) (fun _ => hk)) hk



/-- The `PresDecoded` twin of `presWidths_parseTrace`: `parseTrace` keeps the log decodable when
    its G1 reader is dispatchable (`hg1`). -/
theorem presDecoded_parseTrace (E : VerifierEnv p G₁ G₂ Gₜ)     (g1 : G1Codec G₁) (hg1 : Hashable.Dispatchable E (hashableG1 g1)) (feat : Features) (vk : VerifyingKey (Fr p) G₁)
    (committed₀ : Array (Array G₁)) (inst : Array (Array (Array (Fr p)))) :
    PresDecoded E (parseTrace g1 feat vk committed₀ inst) := by
  -- As `presWidths_parseTrace`, step for step: unfold `parseTrace`, close the three opening guards
  -- with `guardWhen`, and walk the do-block with the closure lemmas. Every read is a G1 commitment
  -- read, discharged by `hg1`.
  unfold parseTrace
  -- (1) the three opening guards of `parseTrace`
  apply PresDecoded.guardWhen (E)
  · apply PresDecoded.guardWhen (E)
    · apply PresDecoded.guardWhen (E)
      -- (2) absorb the verifying key
      · refine PresDecoded.bind (E) (PresDecoded.hashInto (E) vk) (fun _ => ?_)
        -- (3) absorb the committed instance commitments
        refine PresDecoded.bind (E) ?_ (fun _ => ?_)
        · apply PresDecoded.listForIn (E)
          · intro row __s
            refine PresDecoded.bind (E) ?_ (fun _ => PresDecoded.pure (E) _)
            · apply PresDecoded.arrayForIn (E)
              · intro com __s
                exact PresDecoded.bind (E) (PresDecoded.common (E) (hashableG1 g1) com) (fun _ => PresDecoded.pure (E) _)
        -- (4) absorb each instance column's length then its values
        · refine PresDecoded.bind (E) ?_ (fun _ => ?_)
          · apply PresDecoded.listForIn (E)
            · intro row __s
              refine PresDecoded.bind (E) ?_ (fun _ => PresDecoded.pure (E) _)
              · apply PresDecoded.arrayForIn (E)
                · intro col __s
                  refine PresDecoded.bind (E) (PresDecoded.common (E) hashableFr (Nat.cast col.size)) (fun _ => ?_)
                  refine PresDecoded.bind (E) ?_ (fun _ => PresDecoded.pure (E) _)
                  · apply PresDecoded.arrayForIn (E)
                    · intro v __s
                      exact PresDecoded.bind (E) (PresDecoded.common (E) hashableFr v) (fun _ => PresDecoded.pure (E) _)
          -- (5) the phase loop: per phase, read the advice commitments, then squeeze its challenges
          · refine PresDecoded.bind (E) ?_ (fun x => ?_)
            · apply PresDecoded.listFoldlM (E)
              · intro st ph
                dsimp only []
                refine PresDecoded.bind (E) ?_ (fun adv => ?_)
                · apply PresDecoded.listFoldlM (E)
                  · intro acc k
                    refine PresDecoded.bind (E) (PresDecoded.readN (E) (hashableG1 g1) (hg1) _) (fun _ => PresDecoded.pure (E) _)
                · refine PresDecoded.bind (E) ?_ (fun chals => PresDecoded.pure (E) _)
                  · apply PresDecoded.listFoldlM (E)
                    · intro acc e
                      apply PresDecoded.ite (E)
                      · refine PresDecoded.bind (E) (PresDecoded.squeezeChallenge (E)) (fun _ => PresDecoded.pure (E) _)
                      · exact PresDecoded.pure (E) _
            · cases x with
              | mk advPairs chalPairs =>
                -- (6) collect the advice commitments (a pure fold), squeeze theta, read the lookup
                -- multiplicities
                refine PresDecoded.bind (E) ?_ (fun adviceCommitments => ?_)
                · apply PresDecoded.listFoldlM (E)
                  · intro acc pairs
                    exact PresDecoded.pure (E) _
                · refine PresDecoded.bind (E) (PresDecoded.squeezeChallenge (E)) (fun theta => ?_)
                  refine PresDecoded.bind (E) ?_ (fun lookupMultiplicities => ?_)
                  · apply PresDecoded.listFoldlM (E)
                    · intro acc x
                      refine PresDecoded.bind (E) ?_ (fun row => PresDecoded.pure (E) _)
                      · apply PresDecoded.listFoldlM (E)
                        · intro acc' l
                          refine PresDecoded.bind (E) (PresDecoded.lift (E) (l.chunkByDegree vk.csDegree))
                            (fun chunked => ?_)
                          refine PresDecoded.bind (E) (PresDecoded.readMultiplicities (E) chunked (hashableG1 g1) (hg1))
                            (fun m => PresDecoded.pure (E) _)
                  -- (7) squeeze beta and gamma, read the permutation product commitments
                  refine PresDecoded.bind (E) (PresDecoded.squeezeChallenge (E)) (fun beta => ?_)
                  refine PresDecoded.bind (E) (PresDecoded.squeezeChallenge (E)) (fun gamma => ?_)
                  refine PresDecoded.bind (E) ?_ (fun permutations => ?_)
                  · apply PresDecoded.listFoldlM (E)
                    · intro acc x
                      refine PresDecoded.bind (E)
                          (PresDecoded.permReadProductCommitments (E) vk.cs.permutation vk.csDegree (hashableG1 g1) (hg1)) (fun _ => PresDecoded.pure (E) _)
                  -- (8) read each lookup's helper and accumulator commitments
                  refine PresDecoded.bind (E) ?_ (fun lookups => ?_)
                  · apply PresDecoded.listFoldlM (E)
                    · intro acc row
                      refine PresDecoded.bind (E) ?_ (fun out => PresDecoded.pure (E) _)
                      · apply PresDecoded.listFoldlM (E)
                        · intro acc' x
                          cases x with
                          | mk m chunked =>
                            refine PresDecoded.bind (E)
                                (PresDecoded.readCommitment (E) m chunked.numChunks (hashableG1 g1) (hg1))
                                (fun _ => PresDecoded.pure (E) _)
                  -- (9) squeeze the trash challenge and read the trash commitments
                  refine PresDecoded.bind (E) (PresDecoded.squeezeChallenge (E)) (fun trashChallenge => ?_)
                  refine PresDecoded.bind (E) ?_ (fun trashcans => ?_)
                  · apply PresDecoded.listFoldlM (E)
                    · intro acc x
                      refine PresDecoded.bind (E) ?_ (fun row => PresDecoded.pure (E) _)
                      · apply PresDecoded.listFoldlM (E)
                        · intro acc' t
                          refine PresDecoded.bind (E) (PresDecoded.trashReadCommitted (E) t (hashableG1 g1) (hg1))
                            (fun _ => PresDecoded.pure (E) _)
                  -- (10) squeeze y and return the trace
                  refine PresDecoded.bind (E) (PresDecoded.squeezeChallenge (E)) (fun y => ?_)
                  exact PresDecoded.pure (E) _



/-- The `PresDecoded` twin of `presWidths_verifyAlgebraicConstraints`, with `hg1` for the G1
    reads and `hpcs` for the `Pcs`. -/
theorem presDecoded_verifyAlgebraicConstraints (E : VerifierEnv p G₁ G₂ Gₜ)     (g1 : G1Codec G₁) (hg1 : Hashable.Dispatchable E (hashableG1 g1)) (delta : Fr p) (feat : Features) (pcs : Pcs p G₁ G₂ Gₜ)
    (vk : VerifyingKey (Fr p) G₁) (trace : VerifierTrace (Fr p) G₁)
    (committedInstances : Array (Array G₁))
    (instances : Array (Array (Array (Fr p))))
    (hpcs : ∀ queries, PresDecoded E (pcs.multiPrepare queries)) :
    PresDecoded E (Verifier.verifyAlgebraicConstraints (p := p) g1 delta feat pcs vk trace
      committedInstances instances) := by
  -- As `presWidths_verifyAlgebraicConstraints`: after the guard, `PresDecoded.readAlgebra` (with
  -- `hg1`) and a `lift`; the final `StateT.set` of the transcript `pcs.multiPrepare` produced is
  -- handled by casing on its run and using `hpcs` in the `ok` case.
  unfold Verifier.verifyAlgebraicConstraints
  apply PresDecoded.guardWhen (E)
  · refine PresDecoded.bind (E) ?_ (fun alg => ?_)
    · apply PresDecoded.readAlgebra (E) g1 hg1
    · refine PresDecoded.bind (E) ?_ (fun queries => ?_)
      · apply PresDecoded.lift (E)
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


/-- **The consequence the codec lemma consumes.** Decodability of the log is exactly what
    makes the per-record `mapM` succeed: a list whose every element decodes has a decoded
    list. This is the hypothesis of `decodeRust_recorded` that the width condition does not
    give, and so of `verifyNative_iff_msgs_codec`. -/
theorem list_mapM_all_some {α β : Type} (f : α → Option β) (l : List α)
    (h : ∀ a ∈ l, ∃ b, f a = some b) : ∃ ms, l.mapM f = some ms := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a t ih =>
      obtain ⟨b, hb⟩ := h a List.mem_cons_self
      obtain ⟨ms, hms⟩ := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
      refine ⟨b :: ms, ?_⟩
      rw [List.mapM_cons, hb, hms]
      simp

/-- A decodable log has a decoded message list: the per-record `mapM` over `logDispatch E`
    succeeds. -/
theorem logDecoded_mapM_some (E : VerifierEnv p G₁ G₂ Gₜ) (t : Transcript)
    (ht : Transcript.LogDecoded E t) :
    ∃ ms, t.log.toList.mapM (logDispatch E) = some ms :=
  list_mapM_all_some (logDispatch E) t.log.toList (fun rec hmem => ht rec hmem)

/-- **The new predicate is the stronger one.** Decodable implies allowed width: a record
    whose width the dispatch does not reach for has no decoder at all, so a log all of
    whose records decode can only have logged the two widths. Paired with
    `logWidths_not_logDecoded`, which refutes the converse, this pins the strict ordering
    the third walk exists to establish: `LogDecoded E` implies `LogWidths` and is
    strictly stronger than it. -/
theorem Transcript.logDecoded_imp_logWidths (E : VerifierEnv p G₁ G₂ Gₜ) {t : Transcript}
    (ht : Transcript.LogDecoded E t) : t.LogWidths := by
  -- Take a record and the message it decodes to. Unfold `logDispatch` and split on its two width
  -- tests: if the first holds the width is the G1 width, if the second the scalar width, and if
  -- neither the dispatch is `none`, contradicting the message.
  intro rec hmem
  obtain ⟨m, hm⟩ := ht rec hmem
  unfold logDispatch at hm
  by_cases h1 : rec.1 == (hashableG1 E.g1).width
  · right
    exact (Nat.beq_eq.mp h1).trans (hashableG1_width (c := E.g1))
  · by_cases h2 : rec.1 == (hashableFr (p := p)).width
    · left
      exact (Nat.beq_eq.mp h2).trans hashableFr_width
    · rw [ite_eq_right h1, ite_eq_right h2] at hm
      cases hm

/-- **The whole read schedule of `prepare` leaves a decodable log.** The third and last of the
    three pipeline theorems. Every hypothesis the walk could not discharge is discharged
    here, once, at the only codec and the only `Pcs` the verifier path uses. -/
theorem presDecoded_prepare (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (committed : List (List G₁))
    (inst : List (List (List (Fr p)))) :
    PresDecoded E (prepare (Gₜ := Gₜ) E F vk committed inst) := by
  -- `prepare` is `parseTrace` followed by `verifyAlgebraicConstraints`; apply the two walks. Their
  -- hypotheses are discharged here: the G1 one by `hashableG1_dispatchable E`, since the pipeline
  -- reads with `E.g1`, and the `Pcs` one by `PresDecoded.multiPrepare` for `Pcs.kzg`.
  unfold prepare prepareWith Verifier.prepare
  refine PresDecoded.bind (E) ?_ (fun trace => ?_)
  · exact presDecoded_parseTrace (E) E.g1 (hashableG1_dispatchable E) F vk _ _
  · refine presDecoded_verifyAlgebraicConstraints (E) E.g1 (hashableG1_dispatchable E)
        E.delta F (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries)
        vk trace _ _ ?_
    · intro queries
      exact PresDecoded.multiPrepare (E) E.g1 (hashableG1_dispatchable E) E.field F
        E.dummyQueries queries

/-! #### Witnesses and refutations for decodability -/

/-- A width-32 reader that accepts every byte string: right width, wrong reader, the
    situation `logWidths_not_logDecoded` describes. -/
def alwaysAccepts32 : Hashable Bytes where
  toInput := fun _ => Bytes.empty
  toBytes := fun b => b
  width := 32
  readRepr? := fun b => some b

/-- `frOfRepr?` rejects anything that is not 32 bytes long, whatever the modulus. The
    exhibits below need this at the abstract section modulus, where the byte arithmetic
    cannot be decided by evaluation, so it is proved once here. -/
theorem frOfRepr_none_of_size_ne (b : Bytes) (h : b.size ≠ 32) :
    frOfRepr? (p := p) b = none := by
  rw [frOfRepr?]
  refine ite_eq_right ?_
  intro hc
  rw [Bool.and_eq_true] at hc
  exact h (Nat.eq_of_beq_eq_true hc.1)

/-- The converse fact the witness needs: whatever `frOfRepr?` accepts really is 32 bytes
    long, i.e. the record a successful scalar read logs has the width the dispatch reads
    it back at. -/
theorem frOfRepr_size_of_some {b : Bytes} {x : Fr p} (h : frOfRepr? (p := p) b = some x) :
    b.size = 32 := by
  rw [frOfRepr?] at h
  by_cases hc : (b.size == 32 && bytesToNatLE b < p)
  · rw [ite_eq_left hc] at h
    rw [Bool.and_eq_true] at hc
    exact Nat.eq_of_beq_eq_true hc.1
  · rw [ite_eq_right hc] at h
    exact absurd h (by simp)

/-- **Refutation: allowed width does not imply dispatchability.** This
    hashable has an allowed width and a reader that never fails, and it is not
    `Dispatchable`, because at width 32 the dispatch runs `frOfRepr?`, which rejects a
    string that is not 32 bytes long. This is why the codec lemma needs a third
    predicate rather than a re-statement of the width one, and why
    `hashableG1_dispatchable` is stated for `E.g1` alone. -/
theorem dispatchable_refutesOtherReader (E : VerifierEnv p G₁ G₂ Gₜ) :
    alwaysAccepts32.AllowedWidth ∧ ¬ Hashable.Dispatchable E alwaysAccepts32 := by
  refine ⟨Or.inl rfl, ?_⟩
  intro h
  obtain ⟨m, hm⟩ := h Bytes.empty Bytes.empty rfl
  have hw : alwaysAccepts32.width = 32 := rfl
  rw [hw, logDispatch_at_fr,
    frOfRepr_none_of_size_ne (p := p) Bytes.empty (by decide)] at hm
  cases hm

/-- **Refutation: the u32 reader is not dispatchable**, because the
    dispatch has no arm for width 4. The verifier path must never read through it, and
    this is the theorem that says what goes wrong if it does. -/
theorem hashableU32_not_dispatchable (E : VerifierEnv p G₁ G₂ Gₜ) :
    ¬ Hashable.Dispatchable E hashableU32 := by
  -- Apply dispatchability to the u32 read of the 4-byte encoding of 7, which succeeds
  -- (`bytesToNatLE_natToBytesLE`). Then compute the dispatch at width 4: both width tests fail
  -- (`decide`), so it is `none`, contradicting the message it was supposed to return.
  intro h
  obtain ⟨m, hm⟩ := h (natToBytesLE 7 4) 7 (by
    show (if (natToBytesLE 7 4).size == 4 then some (bytesToNatLE (natToBytesLE 7 4))
      else none) = some 7
    rw [ite_eq_left (by decide : (natToBytesLE 7 4).size == 4), bytesToNatLE_natToBytesLE,
      Nat.mod_eq_of_lt (by decide)])
  have : logDispatch E (hashableU32.width, natToBytesLE 7 4) = none := by
    unfold logDispatch
    dsimp only []
    rw [hashableU32_width, hashableG1_width, hashableFr_width]
    rw [ite_eq_right (by decide : ¬ ((4 : Nat) == g1CompressedWidth)),
      ite_eq_right (by decide : ¬ ((4 : Nat) == (32 : Nat)))]
  rw [this] at hm
  cases hm

/-- **Witness.** The hypothesis of the walk is inhabited, and its
    conclusion is a fact about a specific message list rather than a bare existence: take
    any scalar repr the decoder accepts (`Midfall.Assumptions.frOfRepr_bytes_witness` in
    `Midfall/Spec/Assumptions/Codec.lean` exhibits real ones at `p = 17`) and log exactly the
    record a real read of it produces. The dispatch reads it back as `Msg.fr x`, the width
    condition holds of the same transcript, and the recorded bytes are the repr itself. -/
theorem logDecoded_witness (E : VerifierEnv p G₁ G₂ Gₜ) (b : Bytes) (x : Fr p)
    (hx : frOfRepr? (p := p) b = some x) :
    ∃ (t : Transcript) (ms : List (Msg (Fr p) G₁)),
      Transcript.LogDecoded E t ∧ t.LogWidths ∧
        t.log.toList.mapM (logDispatch E) = some ms ∧ ms = [Msg.fr x] ∧
        t.recorded = b ∧ t.pos = b.size ∧ t.pos = 32 := by
  -- Take the one-record transcript logging `b` at width 32; `b.size = 32` comes from
  -- `frOfRepr_size_of_some`. Each conjunct is checked on the explicit log: decodability and the
  -- widths by computing the log's list, the `mapM` by `logDispatch_at_fr` and `hx`, and `recorded =
  -- b` by `array_toList_toArray`.
  have hsz : b.size = 32 := frOfRepr_size_of_some hx
  refine ⟨Transcript.mk Bytes.empty b 32 keccak256 #[(32, b)], [Msg.fr x], ?_, ?_, ?_,
    rfl, ?_, by rw [hsz], rfl⟩
  · intro rec hmem
    have hl : ((#[(32, b)] : Array (Nat × Bytes)).toList) = [(32, b)] := rfl
    rw [hl] at hmem
    simp at hmem
    rcases hmem with rfl
    exact ⟨Msg.fr x, by rw [logDispatch_at_fr, hx]; rfl⟩
  · intro rec hmem
    have hl : ((#[(32, b)] : Array (Nat × Bytes)).toList) = [(32, b)] := rfl
    rw [hl] at hmem
    simp at hmem
    rcases hmem with rfl
    exact Or.inl rfl
  · show List.mapM (logDispatch E) [(32, b)] = some [Msg.fr x]
    rw [List.mapM_cons, logDispatch_at_fr, hx]
    simp
  · show ByteArray.mk (b.data.toList.toArray) = b
    rw [array_toList_toArray]

/-- **Refutation: a decodable log is not free.** Here is a transcript
    whose single record has an allowed width but bytes no decoder accepts: a 0-byte
    string logged as if it were a scalar repr. `LogWidths` holds of it and `LogDecoded`
    does not, so the walk that proves `LogDecoded` does work the width walk cannot do. -/
theorem logDecoded_refutesWrongSize (E : VerifierEnv p G₁ G₂ Gₜ) :
    Transcript.LogWidths (Transcript.mk Bytes.empty Bytes.empty 32 keccak256
        #[(32, Bytes.empty)]) ∧
      ¬ Transcript.LogDecoded E (Transcript.mk Bytes.empty Bytes.empty 32 keccak256
        #[(32, Bytes.empty)]) := by
  -- The width part is checked on the computed one-record log. For the second part, the dispatch at
  -- width 32 is `frOfRepr?` (`logDispatch_at_fr`), which is `none` on the empty string by
  -- `frOfRepr_none_of_size_ne`.
  refine ⟨?_, ?_⟩
  · intro rec hmem
    have hl : ((#[(32, Bytes.empty)] : Array (Nat × Bytes)).toList)
        = [(32, Bytes.empty)] := rfl
    rw [hl] at hmem
    simp at hmem
    rcases hmem with rfl
    exact Or.inl rfl
  · intro h
    obtain ⟨m, hm⟩ := h (32, Bytes.empty) (by simp)
    rw [logDispatch_at_fr,
      frOfRepr_none_of_size_ne (p := p) Bytes.empty (by decide)] at hm
    cases hm

/-- **Refutation: without decodability there is no message stream at
    all.** The same transcript, at the level of the whole `mapM`: the width condition
    holds, the map fails, so `decodeRust` is `none` on a log whose every width the
    dispatch reaches for. This is `logWidths_not_logDecoded` in the shape
    `decodeRust_recorded` consumes. -/
theorem logDecoded_mapM_refutesUndecodable (E : VerifierEnv p G₁ G₂ Gₜ) :
    ¬ ∃ (ms : List (Msg (Fr p) G₁)),
        (Transcript.mk Bytes.empty Bytes.empty 32 keccak256
            #[(32, Bytes.empty)]).log.toList.mapM (logDispatch E) = some ms := by
  -- Rewrite the `mapM` over the explicit one-record log and unfold one step of `mapM`. The head's
  -- dispatch is `none` by `logDispatch_at_fr` and `frOfRepr_none_of_size_ne`, so `simp` turns the
  -- hypothesis into `none = some ms`.
  intro ⟨ms, h⟩
  have hl : ((#[(32, Bytes.empty)] : Array (Nat × Bytes)).toList)
      = [(32, Bytes.empty)] := rfl
  have hw : (Transcript.mk Bytes.empty Bytes.empty 32 keccak256
      #[(32, Bytes.empty)]).log.toList.mapM (logDispatch E)
      = List.mapM (logDispatch E) [(32, Bytes.empty)] := by rw [hl]
  rw [hw, List.mapM_cons, logDispatch_at_fr,
    frOfRepr_none_of_size_ne (p := p) Bytes.empty (by decide)] at h
  simp at h

/-- **Refutation: `PresDecoded` is not closed under `StateT.set`**,
    for the same reason as the other two: `set` installs an arbitrary transcript, whose
    log may carry a record nothing decodes. No `PresDecoded.set` lemma is stated anywhere
    in this file, and this theorem shows that none can hold. -/
theorem set_not_PresDecoded (E : VerifierEnv p G₁ G₂ Gₜ) :
    ∃ (x : Transcript), ¬ PresDecoded E (StateT.set x) := by
  refine ⟨Transcript.mk Bytes.empty Bytes.empty 32 keccak256 #[(32, Bytes.empty)], ?_⟩
  intro h
  have h1 := h (Transcript.initFromBytes Bytes.empty) _ ()
    (Transcript.LogDecoded.initFromBytes E _) rfl
  exact (logDecoded_refutesWrongSize E).2 h1

/-- Witness, computed: two real reads of a real buffer through the two verifier-path
    readers, and the dispatch (spelled at `p = 17` with `widthKatCodec` in place of the
    environment codec, since no concrete `VerifierEnv` is built in this file) reads both
    records back to pinned values. `Msg` carries no `BEq`, so the decode is observed
    through the code each arm returns: 5 for the scalar that was read, 48 for the point.
    The last two conjuncts are the refutations, computed: a record of an allowed width
    whose bytes do not read back makes the whole map `none`. -/
def logDecodedKat_ok : Bool :=
  let dispatch := fun rec : Nat × Bytes =>
    if rec.1 == g1CompressedWidth then (widthKatCodec.ofCompressed? rec.2).map (fun _ => 48)
    else if rec.1 == 32 then (frOfRepr? (p := 17) rec.2).map (fun x => x.val) else none
  let buf := frToRepr (p := 17) (5 : Fr 17) ++ natToBytesLE 1 48
  let bad : Transcript := Transcript.mk Bytes.empty Bytes.empty 32 keccak256
    #[(32, Bytes.empty)]
  match ((Transcript.initFromBytes buf).read (hashableFr (p := 17)) >>=
          fun q => q.2.read (hashableG1 widthKatCodec)) with
  | .ok (_, t) =>
      t.log.toList.mapM dispatch == some [5, 48] &&
        (t.log.toList.mapM dispatch).isSome &&
        t.log.toList.all (fun rec => (dispatch rec).isSome) &&
        t.log.toList.all (fun rec => rec.1 == 32 || rec.1 == g1CompressedWidth) &&
        (bad.log.toList.mapM dispatch == none) &&
        (dispatch (32, frToRepr (p := 17) (5 : Fr 17)) == some 5)
  | .error _ => false

#guard logDecodedKat_ok
/-! ### The pipeline shape the codec lemma consumes

    `verifyNative` and `verifyMsgs` are the same composition (run the read schedule of
    `prepare` on a stream, require the cursor to have consumed the whole stream, then run the
    opening check) over two different streams. `verifyShape` names that composition once,
    so the codec lemma is an equality of streams rather than a re-derivation of the verifier.
    `verifyNative_eq_verifyShape` and `verifyMsgs_eq_verifyShape` are the two
    recognitions, and they are `rfl` up to the do-block desugaring.

    `decodeRust_some` is the inversion the backward direction needs: a successful
    `decodeRust` means the run succeeded, the cursor consumed the whole stream, and the log's
    per-record decode produced exactly those messages. -/
/-- The shape both sides of the codec lemma share: given the result of running the read
    schedule on a stream, require the cursor to have consumed the whole stream, then run the
    opening check. -/
def verifyShape (params : ParamsVerifierKZG G₁ G₂)
    (x : Except Fault (DualMSM (Fr p) G₁ G₂ Gₜ × Transcript)) : Except Fault Unit :=
  x >>= fun q => q.2.assertEmpty >>= fun _ =>
    if DualMSM.check q.1 params = true then pure () else throw (Fault.error Error.opening)

/-- Inversion of `verifyShape`: if it accepts, the run succeeded with some `(g, t)`, the cursor
    of `t` has eaten the stream, and the opening check on `g` passes. -/
theorem verifyShape_ok {params : ParamsVerifierKZG G₁ G₂}
    {x : Except Fault (DualMSM (Fr p) G₁ G₂ Gₜ × Transcript)}
    (h : verifyShape params x = Except.ok ()) :
    ∃ g t, x = Except.ok (g, t) ∧ t.assertEmpty = Except.ok () ∧
      DualMSM.check g params = true := by
  -- Case on `x` (an error cannot give `ok`), then on `t.assertEmpty` (likewise), then on the
  -- opening check. If the check holds, the witnesses are `g` and `t`; if not, what remains is a
  -- `throw`, which `simp` with `hc` shows is not `ok ()`.
  cases x with
  | error e => cases h
  | ok q =>
      cases q with
      | mk g t =>
          have h1 : (t.assertEmpty >>= fun _ =>
              if DualMSM.check g params = true then (pure () : Except Fault Unit)
              else throw (Fault.error Error.opening)) = Except.ok () := h
          cases h2 : t.assertEmpty with
          | error e =>
              rw [h2] at h1
              cases h1
          | ok u =>
              have h3 : (if DualMSM.check g params = true then (pure () : Except Fault Unit)
                    else throw (Fault.error Error.opening)) = Except.ok () := by
                rw [h2] at h1
                exact h1
              by_cases hc : DualMSM.check g params
              · exact ⟨g, t, rfl, h2, hc⟩
              · have h4 : (throw (Fault.error Error.opening) : Except Fault Unit)
                    = Except.ok () := by simp [hc] at h3 ⊢
                cases h4

/-- Converse of `verifyShape_ok`: a successful run, an empty remainder and a passing opening
    check make `verifyShape` accept. -/
theorem verifyShape_ok_of {params : ParamsVerifierKZG G₁ G₂}
    {x : Except Fault (DualMSM (Fr p) G₁ G₂ Gₜ × Transcript)} {g t}
    (hx : x = Except.ok (g, t)) (hempty : t.assertEmpty = Except.ok ())
    (hcheck : DualMSM.check g params = true) : verifyShape params x = Except.ok () := by
  -- Substitute `x`, reduce `verifyShape` with `show` to the `assertEmpty` bind, rewrite with
  -- `hempty`, then with `hcheck`, which leaves `pure () = ok ()`.
  subst hx
  show (t.assertEmpty >>= fun _ =>
      if DualMSM.check g params = true then (pure () : Except Fault Unit)
      else throw (Fault.error Error.opening)) = Except.ok ()
  rw [hempty]
  show (if DualMSM.check g params = true then (pure () : Except Fault Unit)
      else throw (Fault.error Error.opening)) = Except.ok ()
  rw [hcheck]
  rfl

/-- `verifyNative` is `verifyShape` applied to the run of `prepare` on the proof bytes. -/
theorem verifyNative_eq_verifyShape (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (π : Bytes) :
    verifyNative (Gₜ := Gₜ) E F params vk inst π
      = verifyShape params ((prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
          (Transcript.initFromBytes π)) := by
  unfold verifyNative verifyShape
  dsimp only []

/-- `verifyMsgs` is `verifyShape` applied to the run of `prepare` on the concatenated wire
    encodings of the messages, with the transcript initialised with `H`. -/
theorem verifyMsgs_eq_verifyShape (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) :
    verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms
      = verifyShape params ((prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
          (Transcript.initWithHash H
            (ms.foldl (init := Bytes.empty) (fun acc m => ByteArray.append acc (msgWire E m))))) := by
  -- Unfold both sides and the Except monad plumbing; both sides then branch the same way on the run
  -- of `prepare` and on `assertEmpty`. Case on each, and `simp` closes every branch.
  unfold verifyMsgs prepareMsgs verifyShape
  dsimp only []
  simp only [Bind.bind, Pure.pure, Except.bind, Except.pure]
  cases hrun : (StateT.run (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]])
      (Transcript.initWithHash H _)) with
  | error e => simp
  | ok q =>
      cases q with
      | mk g t =>
          cases h2 : t.assertEmpty with
          | error e => simp [h2]
          | ok u => simp [h2]

/-- `assertEmpty` succeeds exactly when the cursor is at the end of the buffer. -/
theorem assertEmpty_ok_iff (t : Transcript) :
    t.assertEmpty = Except.ok () ↔ t.buffer.size = t.pos := by
  unfold Transcript.assertEmpty
  by_cases h : t.buffer.size == t.pos
  · rw [ite_eq_left h]; exact ⟨fun _ => Nat.eq_of_beq_eq_true h, fun _ => rfl⟩
  · rw [ite_eq_right h]; exact ⟨fun e => absurd e (by simp), fun e => absurd h (by simpa using e)⟩

/-- Extracting from 0 to the size of a byte array gives the array. -/
theorem extract_whole (pi : Bytes) (n : Nat) (h : n = pi.size) : pi.extract 0 n = pi := by
  subst h
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  apply Array.toList_inj.mp
  rw [Array.toList_extract]
  rw [show (ByteArray.size pi) = pi.data.toList.length from Array.length_toList.symm]
  rw [List.extract_eq_take_drop, List.drop_zero, Nat.sub_zero, List.take_length]

/-- Inversion of `decodeRust`: if it returns `ms`, the run of `prepare` on `π` succeeded with
    some `(g, t)`, the cursor of `t` is at the end of the buffer, and the per-record dispatch
    over the log returns `ms`. -/
theorem decodeRust_some (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes)
    (ms : List (Msg (Fr p) G₁))
    (h0 : decodeRust (Gₜ := Gₜ) E F vk inst π = some ms) :
    ∃ g t, (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
        (Transcript.initFromBytes π) = .ok (g, t) ∧ t.pos = t.buffer.size ∧
      t.log.toList.mapM (logDispatch E) = some ms := by
  -- Unfold `decodeRust` and case on whether the run of `prepare` succeeds. An error makes
  -- `decodeRust` `none`, contradicting `h0`. On success, case on the trailing-bytes test: if the
  -- cursor has not reached the end, `decodeRust` is `none` again; otherwise `h0` is the `mapM`
  -- equation, and `omega` turns the negated test into `pos = size`.
  classical
  unfold decodeRust at h0
  dsimp only [] at h0
  have hcase : (∃ g t, (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
        (Transcript.initFromBytes π) = .ok (g, t)) ∨
      (∃ e, (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
        (Transcript.initFromBytes π) = .error e) := by
    cases h : (prepare (Gₜ := Gₜ) E F vk [[1]] [[inst.toList]]).run
        (Transcript.initFromBytes π) with
    | ok q => cases q with | mk g t => exact Or.inl ⟨g, t, rfl⟩
    | error e => exact Or.inr ⟨e, rfl⟩
  rcases hcase with ⟨g, t, hrun⟩ | ⟨e, hrun⟩
  · rw [hrun] at h0
    simp only [Except.toOption, Option.bind, Bind.bind] at h0
    by_cases hne : ByteArray.size t.buffer ≠ t.pos
    · simp only [ite_eq_left hne] at h0
      cases h0
    · simp only [ite_eq_right hne] at h0
      have h2 : t.pos = ByteArray.size t.buffer := by omega
      exact ⟨g, t, hrun, h2, h0⟩
  · rw [hrun] at h0
    simp only [Except.toOption, Option.bind, Bind.bind] at h0
    cases h0

/-! #### Witnesses and refutations for the shape lemmas -/

/-- Satisfiability of `assertEmpty_ok_iff`: a cursor that has eaten the stream.
    Refutation: a cursor one byte short is not empty, and the failure is
    the NotFound kind the Rust uses (`proofs/src/transcript/mod.rs:166-175`), not a success.
    Without this the
    right-hand side could be read as "the log tiles a prefix of the buffer", which is
    exactly what `decodeRust`'s trailing-bytes test exists to reject. -/
theorem assertEmpty_ok_witness_and_refutation :
    (Transcript.initFromBytes Bytes.empty).assertEmpty = Except.ok () ∧
      ¬ (Transcript.mk Bytes.empty (natToBytesLE 7 4) 3 keccak256 #[]).assertEmpty
        = Except.ok () :=
  ⟨rfl, by
    show Except.error (Fault.error (Error.transcript IoErrorKind.notFound)) ≠ Except.ok ()
    intro h
    cases h⟩

/-- Satisfiability of `extract_whole` at the only length that works, and the falsification
    that the length hypothesis is load-bearing: at one byte short the slice is not the
    stream. -/
theorem extract_whole_refutesShortPrefix :
    (natToBytesLE 7 4).extract 0 4 = natToBytesLE 7 4 ∧
      (natToBytesLE 7 4).extract 0 3 ≠ natToBytesLE 7 4 := by
  refine ⟨extract_whole _ _ rfl, ?_⟩
  intro h
  have h1 := congrArg ByteArray.size h
  have h2 : ByteArray.size ((natToBytesLE 7 4).extract 0 3) = 3 := by decide
  have h3 : ByteArray.size (natToBytesLE 7 4) = 4 := by decide
  rw [h2, h3] at h1
  exact absurd h1 (by decide)

/-- Refutation: `verifyShape` is not the constant `ok ()`. A failed
    opening check makes it an error even when the run and the cursor are perfect - which
    is what makes `verifyShape_ok` an inversion rather than a tautology. -/
theorem verifyShape_refutesFailedCheck {params : ParamsVerifierKZG G₁ G₂} {g t}
    (hcheck : DualMSM.check g params = false) (_hempty : t.assertEmpty = Except.ok ()) :
    verifyShape params (Except.ok (g, t)) ≠ Except.ok () := by
  intro h
  obtain ⟨g2, t2, hx, _hempty2, hcheck2⟩ := verifyShape_ok h
  cases hx
  exact absurd hcheck2 (by simp [hcheck])

end Midfall.Halo2
