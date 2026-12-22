import Midfall.Proofs.Algebra.Stages.Transcript
import Midfall.Proofs.Algebra.Schedule.Facts

/-!
# Midfall.Proofs.Algebra.Stages.TranscriptStep: the Reference's transcript follows the typed one

## Purpose
The rules with which the typed transcript is compared with the Reference (group V1 of
docs/STAGES.md). The Reference reads bytes; the typed transcript reads messages.
On the wire bytes of messages, every step of the first gives what the same step of the second gives.
Layer: algebra (SPEC §10), part 2.

## Main definitions
* `Follows E H R m m'`: **the Reference's computation `m` follows the typed computation `m'`**.
* `TraceKey`: **what the comparison needs of the key**, each fact with the check that gives it.
* `Extends`: reads of a whole proof that start with the reads of the walk up to `y`.

## Main statements
* `Follows.pure`, `Follows.bind`, `Follows.imp`, `Follows.lift`: the composition rules.
* `Follows.squeeze`, `Follows.common`, `Follows.point`, `Follows.scalar`, `Follows.points`,
  `Follows.scalars`: the steps.
* `truncate_eq_cutX3`: the cut of `x3` is Rust's `truncate` at 255 bits.

## Proof strategy
A step unfolds both sides. The bytes at the cursor are the wire form of the next message
(`msgsWire_cons`, `bytesTake_middle`), and decoding them gives the message (`logDispatch_msgWire`,
from the codec laws). Several reads: induction on the count.

## Assumptions
The laws of the point codec (`G1CodecLaws E.g1`) and `q ≤ 2^256`, for the reads.

## Not covered
Runs on which the typed transcript has no value: they do not occur on messages of the scheduled
kinds (`transcript_total`, `Stages/TranscriptV.lean`).

## References
`Midfall/Reference/Exec/TranscriptLog.lean` (the fields of a run);
Rust `proofs/src/transcript/mod.rs:107-184`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (ProtocolPlan)

section
variable {q : ℕ} [Fact (Nat.Prime q)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ q] [PrimeOrderWith G₂ q] [PrimeOrderWith Gₜ q]
  [Module (ZMod q) (Additive G₁)] [Module (ZMod q) (Additive G₂)]
  [Module (ZMod q) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]

/-- **The Reference's computation `m` follows the typed computation `m'`.**

    In words: from states that are the same (`SameSponge`), whenever `m'` has a result, `m`
    succeeds, its result is related to the typed one by `R`, and the states are the same again.

    Not said: what `m` does where `m'` has no result. -/
def Follows (E : VerifierEnv q G₁ G₂ Gₜ) (H : Halo2.Hash) {A B : Type} (R : A → B → Prop)
    (m : TranscriptM A) (m' : SpongeM (Fr q) G₁ B) : Prop :=
  ∀ t s b s', SameSponge E H t s → m'.run s = some (b, s') →
    ∃ a t', m.run t = .ok (a, t') ∧ R a b ∧ SameSponge E H t' s'

variable {E : VerifierEnv q G₁ G₂ Gₜ} {H : Halo2.Hash} {A B A' B' : Type}

/-! ### Composition -/

/-- Returning related values. -/
theorem Follows.pure {R : A → B → Prop} {a : A} {b : B} (h : R a b) :
    Follows E H R (pure a) (pure b) := by
  intro t s b' s' hs hr
  cases hr
  exact ⟨a, t, rfl, h, hs⟩

/-- **Sequencing.** -/
theorem Follows.bind {R : A → B → Prop} {R' : A' → B' → Prop} {m : TranscriptM A}
    {m' : SpongeM (Fr q) G₁ B} {f : A → TranscriptM A'} {f' : B → SpongeM (Fr q) G₁ B'}
    (h : Follows E H R m m') (hf : ∀ a b, R a b → Follows E H R' (f a) (f' b)) :
    Follows E H R' (m >>= f) (m' >>= f') := by
  intro t s c s'' hs hr
  rw [StateT.run_bind] at hr
  obtain ⟨⟨b, s'⟩, hb, hc⟩ := Option.bind_eq_some_iff.mp hr
  obtain ⟨a, t', ha, hR, hs'⟩ := h t s b s' hs hb
  obtain ⟨a', t'', ha', hR', hs''⟩ := hf a b hR t' s' c s'' hs' hc
  refine ⟨a', t'', ?_, hR', hs''⟩
  rw [StateT.run_bind, ha]
  exact ha'

/-- A weaker relation of the results. -/
theorem Follows.imp {R R' : A → B → Prop} {m : TranscriptM A} {m' : SpongeM (Fr q) G₁ B}
    (h : Follows E H R m m') (hR : ∀ a b, R a b → R' a b) : Follows E H R' m m' := by
  intro t s b s' hs hr
  obtain ⟨a, t', ha, hab, hs'⟩ := h t s b s' hs hr
  exact ⟨a, t', ha, hR a b hab, hs'⟩

/-- A successful computation of the Reference outside its transcript, with no counterpart in the
    typed one. -/
theorem Follows.lift {R : A' → B → Prop} {e : Except Fault A} {a : A} (he : e = .ok a)
    {f : A → TranscriptM A'} {m' : SpongeM (Fr q) G₁ B} (hf : Follows E H R (f a) m') :
    Follows E H R (StateT.lift e >>= f) m' := by
  intro t s b s' hs hr
  obtain ⟨a', t', ha, hab, hs'⟩ := hf t s b s' hs hr
  refine ⟨a', t', ?_, hab, hs'⟩
  subst he
  rw [StateT.run_bind]
  exact ha

/-! ### The steps -/

/-- **Squeezing**: the same challenge. No condition. -/
theorem Follows.squeeze : Follows E H (· = ·) (tmSqueezeChallenge (p := q)) (squeezeT H) := by
  intro t s b s' hs hr
  obtain ⟨st, buf, pos, hash, log⟩ := t
  obtain ⟨rfl, rfl, d, hd, hpos⟩ := hs
  cases hr
  refine ⟨_, _, tmSqueeze_run_fields _ _ _ _ _, ?_, rfl, rfl, d, hd, hpos⟩
  show frOfDigest (bytesToWordBE (wordToBytesBE _)) = _
  rw [bytesToWordBE_wordToBytesBE]

/-- **Absorbing a value** that is not in the proof: the typed transcript absorbs the same bytes. -/
theorem Follows.common {T : Type} (h : Halo2.Hashable T) (v : T) :
    Follows E H (fun _ _ => True) (tmCommon h v) (absorbT (h.toInput v)) := by
  intro t s b s' hs hr
  obtain ⟨st, buf, pos, hash, log⟩ := t
  obtain ⟨rfl, rfl, d, hd, hpos⟩ := hs
  cases hr
  exact ⟨_, _, tmCommon_run_fields _ _ _ _ _ _ _, trivial, rfl, rfl, d, hd, hpos⟩

/-- One read: the cursor is before the wire bytes `w` of a value `v`, and they decode to `v`. -/
private theorem read_step {T : Type} {h : Halo2.Hashable T} {v : T} {w : Bytes}
    (hw : w.size = h.width) (hd : h.readRepr? w = some v) {t : Transcript} {d rest : Bytes}
    (hb : t.buffer = d ++ (w ++ rest)) (hp : t.pos = d.size) :
    ∃ t', (tmRead h).run t = .ok (v, t') ∧ t'.hash = t.hash ∧ t'.state = t.state ++ h.toInput v ∧
      t'.buffer = (d ++ w) ++ rest ∧ t'.pos = (d ++ w).size := by
  obtain ⟨st, buf, pos, hash, log⟩ := t
  cases hb
  cases hp
  have hr : Transcript.read h ⟨st, d ++ (w ++ rest), d.size, hash, log⟩ =
      .ok (v, ⟨st ++ h.toInput v, d ++ (w ++ rest), d.size + h.width, hash,
        log.push (h.width, w)⟩) := by
    unfold Transcript.read
    rw [← hw, Schedule.bytesTake_middle]
    simp only [hd]
    rfl
  refine ⟨_, (tmRead_run_fields _ _ _ _ _ _).trans hr, rfl, rfl, ByteArray.append_assoc.symm, ?_⟩
  rw [ByteArray.size_append, hw]

/-- **Reading a point.** Hypotheses: the codec's laws, for the width of the compressed form and for
    decoding it. -/
theorem Follows.point (hc : G1CodecLaws E.g1) :
    Follows E H (· = ·) (tmRead (hashableG1 E.g1)) (pointT E.g1) := by
  intro t s b s' ⟨h1, h2, d, hd, hpos⟩ hr
  obtain ⟨st, ms⟩ := s
  match ms, hr with
  | .g1 P :: ms, hr =>
      cases hr
      rw [Schedule.msgsWire_cons] at hd
      obtain ⟨t', ht, e1, e2, e3, e4⟩ := read_step (h := hashableG1 E.g1) (v := b)
        (w := msgWire E (.g1 b)) (hc.compressedWidth b) (hc.ofCompressed_toCompressed b) hd hpos
      exact ⟨b, t', ht, rfl, e1.trans h1, by rw [e2, h2]; rfl, _, e3, e4⟩

/-- **Reading a scalar.** Hypothesis: a scalar fits in 32 bytes. -/
theorem Follows.scalar (hq : q ≤ 2 ^ 256) :
    Follows E H (· = ·) (tmRead (hashableFr (p := q))) scalarT := by
  intro t s b s' ⟨h1, h2, d, hd, hpos⟩ hr
  obtain ⟨st, ms⟩ := s
  match ms, hr with
  | .fr a :: ms, hr =>
      cases hr
      rw [Schedule.msgsWire_cons] at hd
      have hb : (hashableFr (p := q)).readRepr? (frToRepr b) = some b := by
        rw [show (hashableFr (p := q)).readRepr? = frOfRepr? from rfl]
        exact frOfRepr_frToRepr hq b
      obtain ⟨t', ht, e1, e2, e3, e4⟩ := read_step (h := hashableFr (p := q)) (v := b)
        (w := frToRepr b) (frToRepr_size b) hb hd hpos
      exact ⟨b, t', ht, rfl, e1.trans h1, by rw [e2, h2]; rfl, _, e3, e4⟩

/-- `n` reads in a row, from one read. -/
private theorem readN_go {T : Type} {h : Halo2.Hashable T} {m' : SpongeM (Fr q) G₁ T}
    (h1 : Follows E H (· = ·) (tmRead h) m') : ∀ (n : Nat) (acc : Array T) (t : Transcript)
      (s s' : Sponge (Fr q) G₁) (l : List T), SameSponge E H t s →
      (timesT m' n).run s = some (l, s') → ∃ t', Transcript.readN.go h t acc n =
        .ok (acc ++ l.toArray, t') ∧ SameSponge E H t' s'
  | 0, acc, t, s, s', l, hs, hr => by
      cases hr
      exact ⟨t, by simp [Transcript.readN.go], hs⟩
  | n + 1, acc, t, s, s', l, hs, hr => by
      rw [timesT, StateT.run_bind] at hr
      obtain ⟨⟨b, s₁⟩, hb, hr⟩ := Option.bind_eq_some_iff.mp hr
      rw [StateT.run_bind] at hr
      obtain ⟨⟨l', s₂⟩, hl, hr⟩ := Option.bind_eq_some_iff.mp hr
      cases hr
      obtain ⟨a, t₁, ha, rfl, hs₁⟩ := h1 t s b s₁ hs hb
      obtain ⟨t', ht, hs'⟩ := readN_go h1 n (acc.push a) t₁ s₁ _ l' hs₁ hl
      refine ⟨t', ?_, hs'⟩
      obtain ⟨st, buf, pos, hash, log⟩ := t
      rw [tmRead_run_fields] at ha
      simp only [Transcript.readN.go]
      rw [ha]
      show Transcript.readN.go h t₁ (acc.push a) n = _
      rw [ht]
      simp

/-- **Reading `n` values in a row.** -/
theorem Follows.times {T : Type} {h : Halo2.Hashable T} {m' : SpongeM (Fr q) G₁ T}
    (h1 : Follows E H (· = ·) (tmRead h) m') (n : Nat) :
    Follows E H (fun a l => a = l.toArray) (tmReadN h n) (timesT m' n) := by
  intro t s l s' hs hr
  obtain ⟨t', ht, hs'⟩ := readN_go h1 n #[] t s s' l hs hr
  refine ⟨l.toArray, t', ?_, rfl, hs'⟩
  obtain ⟨st, buf, pos, hash, log⟩ := t
  rw [tmReadN_run_fields]
  exact ht.trans (by simp)

/-- **Reading `n` points.** -/
theorem Follows.points (hc : G1CodecLaws E.g1) (n : Nat) :
    Follows E H (fun a l => a = l.toArray) (tmReadN (hashableG1 E.g1) n)
      (timesT (pointT E.g1) n) := (Follows.point hc).times n

/-- **Reading `n` scalars.** -/
theorem Follows.scalars (hq : q ≤ 2 ^ 256) (n : Nat) :
    Follows E H (fun a l => a = l.toArray) (tmReadN (hashableFr (p := q)) n)
      (timesT scalarT n) := (Follows.scalar hq).times n

end

/-! ### The cut of `x3` -/

/-- **The contract's cut is Rust's `truncate`** when the field has 255 bits, which
    `RustConstants` fixes: Rust keeps the lowest 16 of the 32 bytes
    (`utils/arithmetic.rs:247-252`). -/
theorem truncate_eq_cutX3 {q : ℕ} [Fact (Nat.Prime q)] (a : Fr q) :
    truncate 255 a = cutX3 true a := by
  -- The 32 bytes are the digits of the value, the lowest first; the first 16 are the bytes of the
  -- same number written on 16 bytes, and reading them back gives the value modulo `2^128`.
  have hd : ∀ n k : Nat, (natToBytesLE n k).data.toList = lowDigits n k := fun n k => by
    rw [natToBytesLE, natToBytesLowFirst, lowDigits_go]
    rfl
  have ht : ∀ (k n j : Nat), (lowDigits n (k + j)).take k = lowDigits n k := by
    intro k
    induction k with
    | zero => intro n j; rfl
    | succ k ih =>
        intro n j
        rw [Nat.succ_add]
        simp only [lowDigits, List.take_succ_cons, ih]
  have h : ByteArray.mk (((frToRepr a).data.toList.take 16).toArray) = natToBytesLE a.val 16 := by
    apply ByteArray.ext
    apply Array.toList_inj.mp
    rw [frToRepr, hd, hd, ← ht 16 a.val 16]
  have hn : divCeil (divCeil 255 8) 2 = 16 := by decide
  have h16 : (256 : ℕ) ^ 16 = 2 ^ 128 := by norm_num
  rw [truncate, hn, h, bytesToNatLE_natToBytesLE, h16, cutX3, ite_eq_left rfl]

/-! ### The key -/

section Key
variable {q : ℕ} [Fact (Nat.Prime q)] {G : Type}

/-- **What the comparison of the first half needs of a key.** Every field follows from
    `Plan.of I q = .ok p` (`traceKey_of`, `Stages/TranscriptVKey.lean`); the comment names the
    refusal that gives it. The Reference's first half fails or reads something else on a key without
    one of these. -/
structure TraceKey (vk : VerifyingKey (Fr q) G) (F : Features) (P : ProtocolPlan) : Prop where
  /-- The plan's lists are the key's. -/
  plan : P = ProtocolPlan.ofKey vk F
  /-- The committed instance column is there (`Features.of`: always on). -/
  committed : F.committedInstances = true
  /-- Two instance columns (`PlanError.instanceColumns`): else `parseTrace` returns an error. -/
  columns : vk.cs.numInstanceColumns = 2
  /-- Every instance query is in the current row (`PlanError.rotatedInstance`): the window of
      Lagrange values starts at row 0. -/
  rotations : ∀ e ∈ vk.cs.instanceQueries.toList, e.2.int = 0
  /-- Every instance query is of one of the two columns (`PlanError.keyShape`, "instance
      queries"): else a slice index panics. -/
  instances : ∀ e ∈ vk.cs.instanceQueries.toList, e.1.index < 2
  /-- The number of rows is a power of two (`PlanError.keyShape`, "number of rows"): so it is not 0,
      and `x^(n-1) x = x^n`. -/
  rows : vk.n = 2 ^ vk.domain.k
  /-- One phase for each advice column (`PlanError.keyShape`, "advice phases"). -/
  adviceSize : vk.cs.adviceColumnPhase.size = vk.cs.numAdviceColumns
  /-- One phase for each challenge (`PlanError.keyShape`, "challenge phases"). -/
  challengeSize : vk.cs.challengePhase.size = vk.cs.numChallenges
  /-- The phase of a challenge has advice columns or is before one that has
      (`PlanError.challengePhase`): else the challenge is never squeezed. -/
  challenges : ∀ ph ∈ vk.cs.challengePhase.toList, ph.val < vk.cs.phases.length
  /-- The permutation argument has chunks of at least one column (`PlanError.degree`: the recorded
      degree is the computed one, which is at least 3): else `readProductCommitments` panics. -/
  degree : 3 ≤ vk.csDegree
  /-- Every lookup can be cut into chunks (`PlanError.lookupChunks`): else `parseTrace` panics. -/
  chunks : ∀ l ∈ vk.cs.lookups.toList, ∃ c, l.chunkByDegree vk.csDegree = .ok c
  /-- As many simple selectors as fixed columns that hold one (`PlanError.keyShape`, "simple
      selectors"). -/
  selectors : vk.cs.numSimpleSelectors = (Midfall.Gen.Quotient.selectorCols vk.cs).length
  /-- The verifier and the contract count the same messages (`PlanError.countsAgree`): one
      evaluation is read for each query of a fixed column that is opened. -/
  counts : CountsAgree vk F
  /-- No polynomial is opened twice at one rotation (`PlanError.duplicateQuery`): so the name of an
      evaluation is its position. -/
  evals : P.evals.Nodup

/-- **`rd` starts with the reads `a` of the walk up to `y`**: the first points, the challenges. The
    rest of `rd`, which is read later, is arbitrary. -/
structure Extends (P : ProtocolPlan) (a : FirstReads (Fr q) G) (rd : Reads (Fr q) G) : Prop where
  /-- The first points. -/
  pts : a.pts <+: rd.pts
  /-- `rd` has all points of the plan. -/
  length : rd.pts.length = P.points.length
  /-- The challenges of the user phases. -/
  user : rd.user = a.user
  /-- The five named challenges. -/
  named : [rd.theta, rd.beta, rd.gamma, rd.trash, rd.y] = [a.theta, a.beta, a.gamma, a.trash, a.y]

end Key

end Midfall.Proofs.Algebra.Stages
