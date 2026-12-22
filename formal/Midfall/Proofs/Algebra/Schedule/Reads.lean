import Midfall.Gen.Plan.Schedule
import Midfall.Spec.Exclusions

/-!
# Midfall.Proofs.Algebra.Schedule.Reads: "a successful run reads exactly these kinds"

## Purpose
A small program logic for the transcript monad of the Reference verifier. The judgement
`Reads m K Q` says: whenever the computation `m` succeeds, the messages it took from the proof have
the kinds `K`, one after the other from the current position, its result satisfies `Q`, and the
same slices in another proof give the same result. One walk through the verifier with this
judgement gives all facts about the read schedule (`Facts.lean`, `Replay.lean`). Algebra layer
(docs/SPEC.md §3).

## Main definitions
* `slotWidth`: the bytes of a point (48) and of a scalar (32) in a native proof.
* `Records buf i K recs j`: `recs` are the slices of `buf` from position `i` on with the widths of
  the kinds `K`; the last one ends at `j`.
* `Reads m K Q`: the judgement.

## Main statements
* Closure rules: `Reads.pure`, `lift`, `bind`, `guardWhen`, `foldlM`, `mapM`, `loop` and the four
  primitives `read`, `readN`, `common`, `squeeze`.
* `Records.append`, `Records.append_inv`, `Records.split`: slices of a concatenation of kinds.
* `Records.end_eq`: the end position is the start plus the widths.

## Proof strategy
The judgement is `Pres` of `Reference/Exec/TranscriptLog.lean` with three additions: the kinds, a
postcondition, and the replay clause. The kinds have to be a parameter because the claim is about
them. The postcondition is needed because later reads depend on earlier results: the number of
evaluations of a lookup is the number of helper points read before. The rule for binds hands the
postcondition of the first computation to the second; the rules for loops take an invariant over
the elements already visited.

The replay clause says that a run depends on the proof only through the slices it takes: put
another proof under the same transcript, and if it has the same slices at the same places, the run
gives the same value and the same transcript. It is about runs, not about kinds, but it needs the
slices of the first run, which only this judgement names; so it is part of it, and only the
primitives and the rule for binds have something to prove for it. The loops, the guards and the
walk get it from these.

## Assumptions
None.

## Not covered
Runs that fail: the judgement says nothing of them.

## References
docs/SPEC.md §2.3, §2.5; `Midfall/Reference/Exec/TranscriptLog.lean` (the calculus this extends);
Rust: `proofs/src/transcript/mod.rs:139-175`.
-/

set_option autoImplicit false

namespace Midfall.Reference.Schedule

open Midfall Midfall.Halo2 Midfall.Lowering

/-! ### Slices of the proof -/

/-- The bytes a message occupies in a native proof: 48 for a compressed point, 32 for a scalar. -/
def slotWidth : WireSlot → Nat
  | .g1 => g1CompressedWidth
  | .fr => 32

/-- `recs` are the consecutive slices of `buf` that start at `i`, with the widths of the kinds in
    the list, each stored with its width as the transcript log does; `j` is where the last one
    ends. -/
inductive Records (buf : Bytes) : Nat → List WireSlot → List (Nat × Bytes) → Nat → Prop
  /-- Nothing is read. -/
  | nil (i : Nat) : Records buf i [] [] i
  /-- One slice, then the others. -/
  | cons {i j : Nat} {s : WireSlot} {K : List WireSlot} {b : Bytes} {recs : List (Nat × Bytes)}
      (hb : bytesTake buf i (slotWidth s) = some b)
      (h : Records buf (i + slotWidth s) K recs j) :
      Records buf i (s :: K) ((slotWidth s, b) :: recs) j

/-- Slices for `K₁` followed by slices for `K₂` are slices for `K₁ ++ K₂`. -/
theorem Records.append {buf : Bytes} {i j k : Nat} {K₁ K₂ : List WireSlot}
    {r₁ r₂ : List (Nat × Bytes)} (h₁ : Records buf i K₁ r₁ j) (h₂ : Records buf j K₂ r₂ k) :
    Records buf i (K₁ ++ K₂) (r₁ ++ r₂) k := by
  induction h₁ with
  | nil => exact h₂
  | cons hb _ ih => exact .cons hb (ih h₂)

/-- Slices for `K₁ ++ K₂` split into slices for `K₁` and slices for `K₂`. -/
theorem Records.append_inv {buf : Bytes} {K₁ K₂ : List WireSlot} {i k : Nat}
    {r : List (Nat × Bytes)} (h : Records buf i (K₁ ++ K₂) r k) :
    ∃ r₁ r₂ j, r = r₁ ++ r₂ ∧ Records buf i K₁ r₁ j ∧ Records buf j K₂ r₂ k := by
  induction K₁ generalizing i r with
  | nil => exact ⟨[], r, i, rfl, .nil i, h⟩
  | cons s K ih =>
      cases h with
      | cons hb h =>
          obtain ⟨r₁, r₂, j, rfl, h₁, h₂⟩ := ih h
          exact ⟨_ :: r₁, r₂, j, rfl, .cons hb h₁, h₂⟩

/-- **Splitting at a known place.** If the slices `r₁ ++ r₂` stand in the proof `b`, and `r₁` are
    the slices for `K₁` in some other proof `buf`, then `r₁` stands in `b` too, ends at the same
    position there, and `r₂` follows. Unlike `append_inv` this names the two parts. -/
theorem Records.split {buf b : Bytes} {i j k : Nat} {K₁ K₂ : List WireSlot}
    {r₁ r₂ : List (Nat × Bytes)} (h₁ : Records buf i K₁ r₁ j)
    (h : Records b i (K₁ ++ K₂) (r₁ ++ r₂) k) : Records b i K₁ r₁ j ∧ Records b j K₂ r₂ k := by
  induction h₁ with
  | nil => exact ⟨.nil _, h⟩
  | cons _ _ ih =>
      cases h with
      | cons hb h => exact ⟨.cons hb (ih h).1, (ih h).2⟩

/-- The total width of a list of kinds. -/
def widths (K : List WireSlot) : Nat := (K.map slotWidth).sum

/-- The widths of a concatenation add up. -/
theorem widths_append (K₁ K₂ : List WireSlot) : widths (K₁ ++ K₂) = widths K₁ + widths K₂ := by
  simp [widths]

/-- The last slice ends at the start plus all widths. -/
theorem Records.end_eq {buf : Bytes} {i j : Nat} {K : List WireSlot} {r : List (Nat × Bytes)}
    (h : Records buf i K r j) : j = i + widths K := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [ih]; simp only [widths, List.map_cons, List.sum_cons]; omega

/-! ### The judgement -/

/-- **`m` reads messages of the kinds `K`, and its result satisfies `Q`.** For every successful run
    of `m`: the proof is unchanged, the log grows by the slices of the proof with the widths of `K`
    from the current position on, the position moves behind them, and the result satisfies `Q`.
    The last clause is the replay: from the same transcript over any proof `b` that has the same
    slices at the same positions, `m` succeeds too, with the same value and the same transcript
    over `b`. Nothing is said of failing runs. -/
def Reads {α : Type} (m : TranscriptM α) (K : List WireSlot) (Q : α → Prop) : Prop :=
  ∀ (t t' : Transcript) (a : α), m.run t = .ok (a, t') →
    t'.buffer = t.buffer ∧
      ∃ recs, t'.log.toList = t.log.toList ++ recs ∧ Records t.buffer t.pos K recs t'.pos ∧ Q a ∧
        ∀ b, Records b t.pos K recs t'.pos →
          m.run { t with buffer := b } = .ok (a, { t' with buffer := b })

variable {α β : Type}

/-- Two successful results are equal only if value and transcript are. -/
private theorem ok_inj {a a' : α} {t t' : Transcript}
    (h : (Except.ok (a, t) : Except Fault (α × Transcript)) = .ok (a', t')) : a = a' ∧ t = t' := by
  cases h; exact ⟨rfl, rfl⟩

/-- A weaker postcondition, and an equal list of kinds. -/
theorem Reads.imp {m : TranscriptM α} {K K' : List WireSlot} {Q Q' : α → Prop}
    (h : Reads m K Q) (hK : K = K') (hQ : ∀ a, Q a → Q' a) : Reads m K' Q' := by
  subst hK
  intro t t' a hr
  obtain ⟨hb, recs, hl, hrec, hq, hrep⟩ := h t t' a hr
  exact ⟨hb, recs, hl, hrec, hQ a hq, hrep⟩

/-- An equal list of kinds. -/
theorem Reads.kinds {m : TranscriptM α} {K K' : List WireSlot} {Q : α → Prop}
    (h : Reads m K Q) (hK : K = K') : Reads m K' Q := h.imp hK fun _ => id

/-- Returning a value reads nothing. -/
theorem Reads.pure {a : α} {Q : α → Prop} (h : Q a) : Reads (StateT.pure a) [] Q := by
  intro t t' a' hr
  obtain ⟨rfl, rfl⟩ := ok_inj hr
  exact ⟨rfl, [], by simp, .nil _, h, fun _ _ => rfl⟩

/-- A computation outside the transcript reads nothing; its result satisfies whatever its success
    implies. -/
theorem Reads.lift {e : Except Fault α} {Q : α → Prop} (h : ∀ a, e = .ok a → Q a) :
    Reads (StateT.lift e) [] Q := by
  intro t t' a' hr
  cases e with
  | error _ => cases hr
  | ok a =>
      obtain ⟨rfl, rfl⟩ := ok_inj hr
      exact ⟨rfl, [], by simp, .nil _, h _ rfl, fun _ _ => rfl⟩

/-- A computation that always fails reads whatever one likes. -/
theorem Reads.throw {f : Fault} {K : List WireSlot} {Q : α → Prop} :
    Reads (throw f : TranscriptM α) K Q := by
  intro t t' a' hr; cases hr

/-- **Sequencing**: the kinds are concatenated, and the second computation is analysed under the
    postcondition of the first. -/
theorem Reads.bind {m : TranscriptM α} {f : α → TranscriptM β} {K₁ K₂ : List WireSlot}
    {Q₁ : α → Prop} {Q : β → Prop} (hm : Reads m K₁ Q₁) (hf : ∀ a, Q₁ a → Reads (f a) K₂ Q) :
    Reads (m >>= f) (K₁ ++ K₂) Q := by
  -- Unfold the bind; if the first run fails so does the whole. Otherwise join the two slices. A
  -- replay is a replay of the first computation, then one of the second (`Records.split`).
  intro t t' b hr
  have h2 : m t >>= (fun q : α × Transcript => f q.1 q.2) = (.ok (b, t') :
      Except Fault (β × Transcript)) := hr
  cases hmt : m t with
  | error e => rw [hmt] at h2; cases (show (.error e : Except Fault (β × Transcript)) = _ from h2)
  | ok q =>
      obtain ⟨a, t₁⟩ := q
      rw [hmt] at h2
      obtain ⟨hb₁, r₁, hl₁, hrec₁, hq₁, hrep₁⟩ := hm t t₁ a hmt
      obtain ⟨hb₂, r₂, hl₂, hrec₂, hq₂, hrep₂⟩ := hf a hq₁ t₁ t' b h2
      refine ⟨hb₂.trans hb₁, r₁ ++ r₂, by rw [hl₂, hl₁, List.append_assoc],
        hrec₁.append (hb₁ ▸ hrec₂), hq₂, fun c hc => ?_⟩
      obtain ⟨hc₁, hc₂⟩ := hrec₁.split hc
      show m { t with buffer := c } >>= (fun q : α × Transcript => f q.1 q.2) = _
      rw [show m { t with buffer := c } = _ from hrep₁ c hc₁]
      exact hrep₂ c hc₂

/-- Sequencing when the first computation reads nothing. -/
theorem Reads.bind₀ {m : TranscriptM α} {f : α → TranscriptM β} {K : List WireSlot}
    {Q₁ : α → Prop} {Q : β → Prop} (hm : Reads m [] Q₁) (hf : ∀ a, Q₁ a → Reads (f a) K Q) :
    Reads (m >>= f) K Q := hm.bind hf

/-- Sequencing when only the first computation reads. -/
theorem Reads.bindEnd {m : TranscriptM α} {f : α → TranscriptM β} {K : List WireSlot}
    {Q₁ : α → Prop} {Q : β → Prop} (hm : Reads m K Q₁) (hf : ∀ a, Q₁ a → Reads (f a) [] Q) :
    Reads (m >>= f) K Q := (hm.bind hf).kinds (List.append_nil K)

/-- A check that throws: only the branch that goes on matters, and there the check has passed. -/
theorem Reads.guardWhen {γ : Type} {c : Prop} [Decidable c] {f : Fault} {k : TranscriptM β}
    {K : List WireSlot} {Q : β → Prop} (hk : ¬ c → Reads k K Q) :
    Reads (if c then ((MonadExcept.throw f : TranscriptM γ) >>= fun _ => k) else k) K Q := by
  split
  · intro t t' b hr; cases hr
  · rename_i h; exact hk h

/-- The same with the branches the other way round. -/
theorem Reads.guard' {γ : Type} {c : Prop} [Decidable c] {f : Fault} {k : TranscriptM β}
    {K : List WireSlot} {Q : β → Prop} (hk : c → Reads k K Q) :
    Reads (if c then k else ((MonadExcept.throw f : TranscriptM γ) >>= fun _ => k)) K Q := by
  split
  · rename_i h; exact hk h
  · intro t t' b hr; cases hr

/-! ### Loops -/

/-- **A left fold**: element `x` reads `k x`; the invariant `I` relates the elements visited so far
    to the accumulator. The fold reads the kinds of all elements, in order. -/
theorem Reads.foldlM {f : β → α → TranscriptM β} {k : α → List WireSlot} {I : List α → β → Prop}
    (l : List α) {init : β} (h0 : I [] init)
    (hf : ∀ pre x b, x ∈ l → I pre b → Reads (f b x) (k x) (I (pre ++ [x]))) :
    Reads (l.foldlM f init) (l.flatMap k) (I l) := by
  -- Induction on the list, with the visited part `pre` generalised.
  suffices H : ∀ (l pre : List α) (init : β), I pre init →
      (∀ pre x b, x ∈ l → I pre b → Reads (f b x) (k x) (I (pre ++ [x]))) →
      Reads (l.foldlM f init) (l.flatMap k) (I (pre ++ l)) by
    simpa using H l [] init h0 hf
  intro l
  induction l with
  | nil => intro pre init h0 _; exact Reads.pure (by simpa using h0)
  | cons a l ih =>
      intro pre init h0 hf
      rw [List.foldlM_cons, List.flatMap_cons]
      refine (hf pre a init List.mem_cons_self h0).bind fun b hb => ?_
      simpa using ih (pre ++ [a]) b hb fun pre x b hx => hf pre x b (List.mem_cons_of_mem a hx)

/-- **A map**: element `x` reads `k x` and gives a value related to `x` by `R`. -/
theorem Reads.mapM {f : α → TranscriptM β} {k : α → List WireSlot} {R : α → β → Prop}
    (l : List α) (hf : ∀ x ∈ l, Reads (f x) (k x) (R x)) :
    Reads (l.mapM f) (l.flatMap k) (List.Forall₂ R l) := by
  induction l with
  | nil => exact Reads.pure .nil
  | cons a l ih =>
      rw [List.mapM_cons, List.flatMap_cons]
      refine (hf a List.mem_cons_self).bind fun b hb => ?_
      exact (ih fun x hx => hf x (List.mem_cons_of_mem a hx)).bindEnd fun bs hbs =>
        Reads.pure (.cons hb hbs)

/-- **A `for` loop that never stops early**, with an invariant as in `Reads.foldlM`. -/
theorem Reads.loop {f : α → β → TranscriptM (ForInStep β)} {k : α → List WireSlot}
    {I : List α → β → Prop} (l : List α) {init : β} (h0 : I [] init)
    (hf : ∀ pre x b, x ∈ l → I pre b →
      Reads (f x b) (k x) fun r => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b') :
    Reads (forIn l init f) (l.flatMap k) (I l) := by
  suffices H : ∀ (l pre : List α) (init : β), I pre init →
      (∀ pre x b, x ∈ l → I pre b →
        Reads (f x b) (k x) fun r => ∃ b', r = .yield b' ∧ I (pre ++ [x]) b') →
      Reads (forIn l init f) (l.flatMap k) (I (pre ++ l)) by
    simpa using H l [] init h0 hf
  intro l
  induction l with
  | nil => intro pre init h0 _; exact Reads.pure (by simpa using h0)
  | cons a l ih =>
      intro pre init h0 hf
      rw [List.forIn_cons, List.flatMap_cons]
      refine (hf pre a init List.mem_cons_self h0).bind fun r hr => ?_
      obtain ⟨b', rfl, hb'⟩ := hr
      simpa using ih (pre ++ [a]) b' hb' fun pre x b hx => hf pre x b (List.mem_cons_of_mem a hx)

/-- A `for` loop over a list whose body reads nothing reads nothing. -/
theorem Reads.loop₀ {f : α → β → TranscriptM (ForInStep β)} (l : List α) (init : β)
    (hf : ∀ x b, Reads (f x b) [] fun _ => True) : Reads (forIn l init f) [] fun _ => True := by
  induction l generalizing init with
  | nil => exact Reads.pure trivial
  | cons a l ih =>
      rw [List.forIn_cons]
      refine (hf a init).bind₀ fun r _ => ?_
      cases r with
      | done b => exact Reads.pure trivial
      | yield b => exact ih b

/-- The same for a loop over an array. -/
theorem Reads.arrayLoop₀ {f : α → β → TranscriptM (ForInStep β)} (as : Array α) (init : β)
    (hf : ∀ x b, Reads (f x b) [] fun _ => True) : Reads (forIn as init f) [] fun _ => True := by
  rw [← Array.forIn_toList]
  exact Reads.loop₀ as.toList init hf

/-! ### The primitives -/

/-- One read of a value whose width is that of the kind `s`. The last clause is the replay: over a
    proof `c` with the same slice there, the read gives the same. -/
theorem reads_transcript {T : Type} {h : Halo2.Hashable T} {s : WireSlot}
    (hw : h.width = slotWidth s) {t t' : Transcript} {v : T} (hr : t.read h = .ok (v, t')) :
    t'.buffer = t.buffer ∧ ∃ b, t'.log.toList = t.log.toList ++ [(slotWidth s, b)] ∧
      bytesTake t.buffer t.pos (slotWidth s) = some b ∧ t'.pos = t.pos + slotWidth s ∧
      ∀ c, bytesTake c t.pos (slotWidth s) = some b →
        Transcript.read h { t with buffer := c } = .ok (v, { t' with buffer := c }) := by
  -- The read succeeds only if the slice exists and decodes; then `t'` is the old transcript with
  -- the slice logged and the value absorbed, and absorbing changes only the hash state.
  rw [← hw]
  unfold Transcript.read at hr
  cases hb : bytesTake t.buffer t.pos h.width with
  | none => rw [hb] at hr; cases hr
  | some b =>
      rw [hb] at hr
      cases hd : h.readRepr? b with
      | none => simp only [hd] at hr; cases hr
      | some v' =>
          simp only [hd] at hr
          obtain ⟨rfl, rfl⟩ := ok_inj hr
          refine ⟨rfl, b, by simp [Transcript.common], rfl, rfl, fun c hc => ?_⟩
          simp only [Transcript.read, hc, hd]
          rfl

/-- **Reading one value.** -/
theorem Reads.read {T : Type} {h : Halo2.Hashable T} (s : WireSlot) (hw : h.width = slotWidth s) :
    Reads (tmRead h) [s] fun _ => True := by
  intro t t' v hr
  cases t with
  | mk st buf pos hash log =>
      rw [tmRead_run_fields] at hr
      obtain ⟨hb, b, hl, ht, hp, hrep⟩ := reads_transcript hw hr
      refine ⟨hb, [(slotWidth s, b)], hl, .cons ht (hp ▸ .nil _), trivial, fun c hc => ?_⟩
      cases hc with
      | cons hc _ => rw [tmRead_run_fields]; exact hrep c hc

/-- **Reading `n` values**: `n` kinds, and the result has `n` entries. -/
theorem Reads.readN {T : Type} {h : Halo2.Hashable T} (s : WireSlot) (hw : h.width = slotWidth s)
    (n : Nat) : Reads (tmReadN h n) (List.replicate n s) fun vs => vs.size = n := by
  -- The loop `readN.go`, by induction on the count, with the accumulator generalised.
  have key : ∀ (n : Nat) (t t' : Transcript) (acc vs : Array T),
      Transcript.readN.go h t acc n = .ok (vs, t') →
      t'.buffer = t.buffer ∧ ∃ recs, t'.log.toList = t.log.toList ++ recs ∧
        Records t.buffer t.pos (List.replicate n s) recs t'.pos ∧ vs.size = acc.size + n ∧
        ∀ c, Records c t.pos (List.replicate n s) recs t'.pos →
          Transcript.readN.go h { t with buffer := c } acc n =
            .ok (vs, { t' with buffer := c }) := by
    intro n
    induction n with
    | zero =>
        intro t t' acc vs hr
        simp only [Transcript.readN.go] at hr
        obtain ⟨rfl, rfl⟩ := ok_inj hr
        exact ⟨rfl, [], by simp, .nil _, rfl, fun _ _ => by simp only [Transcript.readN.go]⟩
    | succ n ih =>
        intro t t' acc vs hr
        cases h1 : t.read h with
        | error e => simp only [h1, Transcript.readN.go] at hr; cases hr
        | ok q =>
            obtain ⟨v, t₂⟩ := q
            simp only [h1, Transcript.readN.go] at hr
            obtain ⟨hb, b, hl, ht, hp, hrep⟩ := reads_transcript hw h1
            obtain ⟨hb', recs, hl', hrec, hs, hrep'⟩ := ih t₂ t' (acc.push v) vs hr
            refine ⟨hb'.trans hb, (slotWidth s, b) :: recs, by rw [hl', hl]; simp, ?_, ?_,
              fun c hc => ?_⟩
            · exact .cons ht (by rw [← hp, ← hb]; exact hrec)
            · rw [hs, Array.size_push]; omega
            · cases hc with
              | cons hc hcs =>
                  simp only [Transcript.readN.go, hrep c hc]
                  exact hrep' c (hp ▸ hcs)
  intro t t' vs hr
  cases t with
  | mk st buf pos hash log =>
      rw [tmReadN_run_fields] at hr
      obtain ⟨hb, recs, hl, hrec, hs, hrep⟩ := key n _ t' #[] vs hr
      refine ⟨hb, recs, hl, hrec, by simpa using hs, fun c hc => ?_⟩
      rw [tmReadN_run_fields]
      exact hrep c hc

/-- Absorbing a value reads nothing. -/
theorem Reads.common {T : Type} (h : Halo2.Hashable T) (v : T) :
    Reads (tmCommon h v) [] fun _ => True := by
  intro t t' a hr
  cases t with
  | mk st buf pos hash log =>
      rw [tmCommon_run_fields] at hr
      obtain ⟨-, rfl⟩ := ok_inj hr
      exact ⟨rfl, [], by simp [Transcript.common], .nil _, trivial, fun _ _ => rfl⟩

/-- Squeezing a challenge reads nothing. -/
theorem Reads.squeeze {p : ℕ} [Fact (Nat.Prime p)] :
    Reads (tmSqueezeChallenge (p := p)) [] fun _ => True := by
  intro t t' a hr
  cases t with
  | mk st buf pos hash log =>
      rw [tmSqueeze_run_fields] at hr
      obtain ⟨rfl, rfl⟩ := ok_inj hr
      refine ⟨rfl, [], by simp [Transcript.squeezeChallenge, Transcript.squeeze], .nil _, trivial,
        fun c _ => ?_⟩
      rw [tmSqueeze_run_fields]
      simp only [Transcript.squeezeChallenge, Transcript.squeeze]

/-- Reading a scalar. -/
theorem Reads.fr {p : ℕ} [Fact (Nat.Prime p)] :
    Reads (tmRead (hashableFr (p := p))) [.fr] fun _ => True := .read .fr rfl

/-- Reading `n` scalars. -/
theorem Reads.frN {p : ℕ} [Fact (Nat.Prime p)] (n : Nat) :
    Reads (tmReadN (hashableFr (p := p)) n) (scalars n) fun vs => vs.size = n := .readN .fr rfl n

/-- Reading a point. -/
theorem Reads.g1 {G : Type} (c : G1Codec G) :
    Reads (tmRead (hashableG1 c)) [.g1] fun _ => True := .read .g1 rfl

/-- Reading `n` points. -/
theorem Reads.g1N {G : Type} (c : G1Codec G) (n : Nat) :
    Reads (tmReadN (hashableG1 c) n) (points n) fun vs => vs.size = n := .readN .g1 rfl n

end Midfall.Reference.Schedule
