import Midfall.Proofs.Algebra.Schedule.Opening
import Midfall.Proofs.Algebra.Stages.QuotientV.Lookup

/-!
# Midfall.Proofs.ZeroSafe.Bridges: the zero-safe verdict and the Rust verifier's

## Purpose
`Midfall/Reference/ZeroSafe.lean` defines a verdict in which the partial products of a lookup are
multiplied out instead of divided out. This file proves how it compares with the Rust verifier's:
they are the same outside event A1. So the statement about the zero-safe verifier is at least as
strong as the one about the Rust verifier, and says something where that one is silent. Algebra
layer (SPEC §10). The comparison is of two reference programs: no generator, no contract and no key
condition is in it.

## Main definitions
* `OrPanic`: two computations are equal, or the first one stops with the panic at `logup.rs:460`.
* `RustPanics`: on the proof `π` the Rust run gets through the evaluations and panics while it
  linearizes: the event A1, on proof bytes.

## Main statements
* `rustPartials_cases`: Rust's partial products are the zero-safe ones, or Rust panics.
* `prepareVia_run_cases`: the two runs on the same bytes are equal, or `RustPanics`.
* `zeroSafe_accepts_of_accepts`: **what the Rust verifier accepts, the zero-safe one accepts.**
* `accepts_or_a1_of_zeroSafe`: **what the zero-safe one accepts, the Rust verifier accepts, unless
  the call is in event A1.**
* `zeroSafe_accPairingCancels_of_a3`, `a3_or_a1_of_zeroSafe`: the same two facts for the event A3;
  `a2_or_a1_of_zeroSafe`: the second one for A2.

## Proof strategy
`OrPanic` is kept by a bind, a fold and a loop. The two chains differ in one line, so one walk
through each function of the chain (`lookupExpressionsVia`, `partiallyEvaluateIdentitiesVia`,
`linearizeVia`) carries `rustPartials_cases` up to the linearization. The first half of the run is
the same program, so a difference can only be a panic after it, which is what A1 says. To state A1
on the calldata one needs the messages read before the panic: they are the first ones that the
zero-safe run reads, because the second half only adds to the log (`reads_secondHalfVia`).

## Assumptions
Hypotheses of the theorems: the dummy queries are off, where the log is used; the round trip of the
compressed points, for A3. Both are in `Setting.Faithful`.

## References
docs/SPEC.md §2.5; `Midfall/Spec/Exclusions.lean` (`LookupZeroDenominator`, `AccPairingCancels`);
docs/contract-improvements.md A1.
-/

set_option autoImplicit false

namespace Midfall.Proofs.ZeroSafe
open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs (bind_ok)
open Midfall.Proofs.Algebra.Stages (mapExceptArray_map mapExceptArray_error lookupInvertSite)

/-! ### Equal, or a panic -/

/-- **`a` is `b`, or `a` stops with the panic at the inversion of a denominator** (`logup.rs:460`).
    `a` is always the computation of the Rust verifier, `b` that of the zero-safe one. -/
def OrPanic {α : Type} (a b : Except Fault α) : Prop :=
  a = b ∨ a = .error (.panic lookupInvertSite)

/-- The same computation. -/
theorem OrPanic.refl {α : Type} (a : Except Fault α) : OrPanic a a := .inl rfl

/-- `OrPanic` is kept by sequencing: a panic of the first step is one of the whole. -/
theorem OrPanic.bind {α β : Type} {a b : Except Fault α} {f g : α → Except Fault β}
    (h : OrPanic a b) (hf : ∀ x, OrPanic (f x) (g x)) : OrPanic (a >>= f) (b >>= g) := by
  rcases h with rfl | rfl
  · cases a with
    | error e => exact .inl rfl
    | ok x => exact hf x
  · exact .inr rfl

/-- `OrPanic` is kept by a fold. -/
theorem OrPanic.foldlM {α β : Type} {f g : β → α → Except Fault β}
    (h : ∀ b x, OrPanic (f b x) (g b x)) : ∀ (l : List α) (b : β),
    OrPanic (l.foldlM f b) (l.foldlM g b)
  | [], _ => .inl rfl
  | x :: l, b => by
    rw [List.foldlM_cons, List.foldlM_cons]
    exact (h b x).bind fun b' => OrPanic.foldlM h l b'

/-- `OrPanic` is kept by a loop. -/
theorem OrPanic.forIn {α β : Type} {f g : α → β → Except Fault (ForInStep β)}
    (h : ∀ x b, OrPanic (f x b) (g x b)) : ∀ (l : List α) (b : β),
    OrPanic (ForIn.forIn l b f) (ForIn.forIn l b g)
  | [], _ => .inl rfl
  | x :: l, b => by
    rw [List.forIn_cons, List.forIn_cons]
    refine (h x b).bind fun s => ?_
    cases s with
    | done b' => exact .inl rfl
    | yield b' => exact OrPanic.forIn h l b'

/-! ### The one line that differs -/

section
variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **Rust's partial products are the zero-safe ones, or Rust panics.**

    In words: for every list of denominators, `rustPartials` returns exactly what
    `zeroSafePartials` returns, or one of the denominators is 0 and it stops with the panic. No
    hypothesis.

    Strategy: with no denominator 0, at each place `j` the product of all times the inverse of the
    `j`-th is the product of the others (`Finset.mul_prod_erase`). -/
theorem rustPartials_cases (fs : Array (Fr p)) :
    OrPanic (rustPartials fs) (zeroSafePartials fs) := by
  have hp : fs.foldl (fun a b => a * b) 1 = ∏ k : Fin fs.size, fs[k] := by
    rw [← Array.foldl_toList, ← List.prod_eq_foldl]
    exact (Fin.prod_univ_getElem fs.toList).symm
  unfold rustPartials zeroSafePartials
  rw [hp]
  by_cases h0 : (0 : Fr p) ∈ fs
  · refine .inr (mapExceptArray_error (fun f _ => ?_) ⟨0, h0, by simp [invert]; rfl⟩)
    by_cases hf : f = 0
    · exact .inr (by simp [invert, hf]; rfl)
    · exact .inl ⟨_, by simp [invert, hf]; rfl⟩
  · refine .inl ?_
    rw [mapExceptArray_map (g := fun f => (∏ k : Fin fs.size, fs[k]) * f⁻¹) fun f hf => by
      have : f ≠ 0 := fun h => h0 (h ▸ hf)
      simp [invert, this]]
    refine congrArg Except.ok (Array.ext (by simp) fun i h1 h2 => ?_)
    have hi : i < fs.size := by simpa using h1
    have hne : fs[i] ≠ 0 := fun h => h0 (h ▸ Array.getElem_mem hi)
    have h := Finset.mul_prod_erase Finset.univ (fun k : Fin fs.size => fs[k])
      (Finset.mem_univ (⟨i, hi⟩ : Fin fs.size))
    simp only [Array.getElem_map, Array.getElem_ofFn]
    refine (congrArg (· * fs[i]⁻¹) h.symm).trans ?_
    change fs[i] * _ * _ = _
    field_simp

/-! ### Up to the linearization -/

/-- The identities of one lookup: equal, or the panic. -/
theorem lookupExpressionsVia_cases (ev : Logup.Evals (Fr p)) (l0 lLast lBlind theta beta : Fr p)
    (l : LogupChunkedArgument (Fr p)) (ae fe ie ch : Array (Fr p)) :
    OrPanic (lookupExpressionsVia rustPartials ev l0 lLast lBlind theta beta l ae fe ie ch)
      (lookupExpressionsVia zeroSafePartials ev l0 lLast lBlind theta beta l ae fe ie ch) := by
  unfold lookupExpressionsVia
  refine (OrPanic.refl _).bind fun _ => (OrPanic.refl _).bind fun _ =>
    (OrPanic.refl _).bind fun _ => ?_
  refine OrPanic.bind (OrPanic.forIn (fun x s => ?_) _ _) fun _ => .refl _
  exact (OrPanic.refl _).bind fun _ => (rustPartials_cases _).bind fun _ => .refl _

/-- All identities: equal, or the panic. -/
theorem partiallyEvaluateIdentitiesVia_cases {G : Type} (delta : Fr p)
    (vk : VerifyingKey (Fr p) G) (fe : Array (Fr p)) (ie ae : Array (Array (Fr p)))
    (pe : Array (Array (Permutation.SetEvaluated (Fr p))))
    (le : Array (Array (Logup.Evals (Fr p)))) (te : Array (Array (Trash.Eval (Fr p))))
    (pc : Permutation.CommonEvaluated (Fr p)) (x xn beta gamma theta trash : Fr p)
    (ch : Array (Fr p)) :
    OrPanic (partiallyEvaluateIdentitiesVia rustPartials delta vk fe ie ae pe le te pc x xn beta
        gamma theta trash ch)
      (partiallyEvaluateIdentitiesVia zeroSafePartials delta vk fe ie ae pe le te pc x xn beta
        gamma theta trash ch) := by
  unfold partiallyEvaluateIdentitiesVia
  dsimp only
  refine (OrPanic.refl _).bind fun _ => OrPanic.foldlM (fun _ _ => ?_) _ _
  refine OrPanic.bind ?_ fun _ => .refl _
  refine (OrPanic.refl _).bind fun _ => (OrPanic.refl _).bind fun _ =>
    (OrPanic.refl _).bind fun _ => OrPanic.bind (OrPanic.foldlM (fun _ _ => ?_) _ _)
      fun _ => .refl _
  exact (lookupExpressionsVia_cases ..).bind fun _ => .refl _

/-- **The linearization: equal, or the panic.** After the identities both compute the same. -/
theorem linearizeVia_cases {G : Type} (delta : Fr p) (vk : VerifyingKey (Fr p) G)
    (adv com : Array (Array G)) (y beta gamma theta trash : Fr p) (ch : Array (Fr p))
    (alg : Verifier.AlgebraRead (Fr p) G) :
    OrPanic (linearizeVia rustPartials delta vk adv com y beta gamma theta trash ch alg)
      (linearizeVia zeroSafePartials delta vk adv com y beta gamma theta trash ch alg) := by
  unfold linearizeVia
  exact (partiallyEvaluateIdentitiesVia_cases ..).bind fun _ => .refl _
end

/-! ### The runs -/

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The Rust run on `π` panics while it linearizes**: the first half succeeds with the trace `tr`,
    the record `alg` and the transcript `t₁`, and `linearizeAt` panics on them. The event A1 is
    this, for a proof whose calldata is given (`a1_of_rustPanics`). -/
def RustPanics (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (π : Bytes) : Prop :=
  ∃ tr alg t₁, runUpToAlgebra E H F vk inst π = .ok ((tr, alg), t₁) ∧
    ∃ site, linearizeAt E F vk inst tr alg = .error (.panic site)

/-- **The second half: the two runs are equal, or Rust's linearization panics.** The linearization
    is its first step, and the rest is a function of the result. For any commitment scheme `pcs`,
    any trace and any record of evaluations. -/
theorem prepareFromAlgebraVia_run_cases (delta : Fr p) (F : Features) (pcs : Pcs p G₁ G₂ Gₜ)
    (vk : VerifyingKey (Fr p) G₁) (com : Array (Array G₁)) (inst : Array (Array (Array (Fr p))))
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t : Transcript) :
    (prepareFromAlgebraVia rustPartials delta F pcs vk com inst tr alg).run t =
      (prepareFromAlgebraVia zeroSafePartials delta F pcs vk com inst tr alg).run t ∨
    linearizeVia rustPartials delta vk tr.adviceCommitments (if F.committedInstances then com
        else arrayReplicate inst.size (#[] : Array G₁)) tr.y tr.beta tr.gamma tr.theta
      tr.trashChallenge tr.challenges alg = .error (.panic lookupInvertSite) := by
  refine (linearizeVia_cases delta vk tr.adviceCommitments (if F.committedInstances then com
        else arrayReplicate inst.size (#[] : Array G₁)) tr.y tr.beta tr.gamma tr.theta
      tr.trashChallenge tr.challenges alg).imp_left fun h => ?_
  unfold prepareFromAlgebraVia
  dsimp only
  rw [h]

/-- The run on proof bytes, split at the challenge `x`: the first half, then the second half on what
    it returns. It is the definition of `prepareVia`. -/
theorem prepareVia_run (cp : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) :
    (prepareVia (Gₜ := Gₜ) cp E F vk inst).run (Transcript.initWithHash H π) =
      runUpToAlgebra E H F vk inst π >>= fun v => (prepareFromAlgebraVia cp E.delta F
        (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk solCommitted
        (solInstances inst) v.1.1 v.1.2).run v.2 := by
  unfold prepareVia
  rw [StateT.run_bind]
  rfl

/-- **On the same bytes the two runs are equal, or the Rust one panics while it linearizes.** No
    hypothesis. -/
theorem prepareVia_run_cases (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes) :
    (prepareVia rustPartials E F vk inst).run (Transcript.initWithHash H π) =
      (prepareVia zeroSafePartials E F vk inst).run (Transcript.initWithHash H π) ∨
    RustPanics E H F vk inst π := by
  -- The first half is the same program; the second is `prepareFromAlgebraVia_run_cases`.
  rw [prepareVia_run, prepareVia_run]
  unfold RustPanics
  generalize runUpToAlgebra E H F vk inst π = o
  cases o with
  | error e => exact .inl (Eq.refl (Except.error e))
  | ok v =>
    obtain ⟨⟨tr, alg⟩, t₁⟩ := v
    rcases prepareFromAlgebraVia_run_cases E.delta F
      (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk solCommitted
      (solInstances inst) tr alg t₁ with h | h
    · exact .inl h
    · exact .inr ⟨tr, alg, t₁, rfl, _, h⟩

/-- Where the Rust run panics, it does not succeed. -/
theorem not_ok_of_rustPanics {E : VerifierEnv p G₁ G₂ Gₜ} {H : Hash} {F : Features}
    {vk : VerifyingKey (Fr p) G₁} {inst : Array (Fr p)} {π : Bytes} (h : RustPanics E H F vk inst π)
    (r : DualMSM (Fr p) G₁ G₂ Gₜ × Transcript) :
    (prepareVia rustPartials E F vk inst).run (Transcript.initWithHash H π) ≠ .ok r := by
  obtain ⟨tr, alg, t₁, hrun, site, hlin⟩ := h
  intro hr
  rw [prepareVia_run, hrun] at hr
  have h2 := prepareFromAlgebra_run_of_linearize_error (G₂ := G₂) (Gₜ := Gₜ) E.delta F
    (Pcs.kzg E.g1 E.field F E.dummyQueries) vk solCommitted (solInstances inst) tr alg _ t₁ hlin
  have h3 : (prepareFromAlgebra E.delta F (Pcs.kzg E.g1 E.field F E.dummyQueries) vk solCommitted
    (solInstances inst) tr alg).run t₁ = .ok r := hr
  rw [h2] at h3
  cases h3

/-- **A panic of the Rust run, on a proof that the zero-safe run reads to its end, is the event
    A1** on the calldata of the messages read.

    In words: let the zero-safe run read `π` as `ms`, and the Rust run on `π` panic while it
    linearizes. Then the calldata of `ms` and `inst` is in `LookupZeroDenominator`.

    Hypothesis `hE`: the dummy queries are off, which the walk through the second half needs.

    Strategy: the event wants the messages that were read before the panic. The second half only
    adds to the log, so they are the first messages of `ms`, and the rest is the event's `ms₂`. -/
theorem a1_of_rustPanics {E : VerifierEnv p G₁ G₂ Gₜ} (hE : E.dummyQueries = false) {H : Hash}
    {F : Features} {vk : VerifyingKey (Fr p) G₁} {inst : Array (Fr p)} {π : Bytes}
    {ms : List (Msg (Fr p) G₁)}
    (hread : readMsgsVia (Gₜ := Gₜ) zeroSafePartials E H F vk inst π = some ms)
    (h : RustPanics E H F vk inst π) :
    LookupZeroDenominator (Gₜ := Gₜ) E H F vk inst.size
      (calldataOf E.g1 ms (inst.toList.map frWord)) := by
  obtain ⟨tr, alg, t₁, hrun, hlin⟩ := h
  obtain ⟨g, t, hr, -, hmap⟩ := (readMsgsVia_eq_some_iff _ E H F vk inst π ms).mp hread
  have hrun' := hrun
  rw [prepareVia_run, hrun, hE] at hr
  unfold runUpToAlgebra at hrun'
  obtain ⟨-, -, -, -, ⟨htr, halg⟩, -⟩ := reads_firstHalf E.g1 F vk inst _ _ _ hrun'
  obtain ⟨-, recs, hlog, -⟩ :=
    reads_secondHalfVia zeroSafePartials E.g1 E.field E.delta F inst htr halg t₁ t g hr
  rw [hlog, List.mapM_append] at hmap
  obtain ⟨ms₁, h1, hmap⟩ := Option.bind_eq_some_iff.mp hmap
  obtain ⟨ms₂, -, hmap⟩ := Option.bind_eq_some_iff.mp hmap
  cases hmap
  exact ⟨π, inst, ms₁, ms₂, tr, alg, t₁, rfl, hrun, h1, hlin, rfl⟩

/-! ### The verdicts -/

/-- **What the Rust verifier accepts, the zero-safe verifier accepts.**

    In words: if the Rust verifier accepts the call whose calldata is `cd`, so does the verifier
    with the partial products multiplied out. No hypothesis: an accepted run did not panic, and then
    the two runs are one. -/
theorem zeroSafe_accepts_of_accepts (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (ni : Nat)
    (acc : Option AccumulatorEncoding) (cd : Bytes) (h : Accepts E H F params vk ni acc cd) :
    ZeroSafe.Accepts E H F params vk ni acc cd := by
  rw [← acceptsVia_rust] at h
  obtain ⟨π, inst, hn, hv, hr, ha⟩ := h
  rcases prepareVia_run_cases (Gₜ := Gₜ) E H F vk inst π with he | hp
  · refine ⟨π, inst, hn, ?_, ?_, ha⟩
    · unfold verifyVia at hv ⊢; rwa [← he]
    · unfold repackVia readMsgsVia at hr ⊢; rwa [← he]
  · unfold verifyVia at hv
    obtain ⟨r, h1, -⟩ := bind_ok hv
    exact absurd h1 (not_ok_of_rustPanics hp r)

/-- **What the zero-safe verifier accepts, the Rust verifier accepts, unless it panics on a zero
    denominator** (event A1).

    In words: if the verifier with the partial products multiplied out accepts the call whose
    calldata is `cd`, then the Rust verifier accepts it, or the call is in `LookupZeroDenominator`.

    * Hypothesis `hE`: the dummy queries are off, as in every statement (SPEC §2.3).
    * Not claimed: that the second case is rare. Any prover can bring it about.
    * Used by `soundDespiteFailures_of_zeroSafe` (`Midfall/Proofs/ZeroSafe/Statements.lean`). -/
theorem accepts_or_a1_of_zeroSafe {E : VerifierEnv p G₁ G₂ Gₜ} (hE : E.dummyQueries = false)
    {H : Hash} {F : Features} {params : ParamsVerifierKZG G₁ G₂} {vk : VerifyingKey (Fr p) G₁}
    {ni : Nat} {acc : Option AccumulatorEncoding} {cd : Bytes}
    (h : ZeroSafe.Accepts E H F params vk ni acc cd) :
    Accepts E H F params vk ni acc cd ∨ LookupZeroDenominator (Gₜ := Gₜ) E H F vk ni cd := by
  obtain ⟨π, inst, hn, hv, hr, ha⟩ := h
  rcases prepareVia_run_cases (Gₜ := Gₜ) E H F vk inst π with he | hp
  · rw [← acceptsVia_rust]
    refine .inl ⟨π, inst, hn, ?_, ?_, ha⟩
    · unfold verifyVia at hv ⊢; rwa [he]
    · unfold repackVia readMsgsVia at hr ⊢; rwa [he]
  · obtain ⟨ms, hread, rfl⟩ := Option.map_eq_some_iff.mp hr
    exact .inr (hn ▸ a1_of_rustPanics hE hread hp)

/-! ### Event A3 -/

/-- `PairingCancelsOnVia` depends on the way to compute the partial products only through the run on
    the messages' bytes. -/
theorem pairingCancelsOnVia_congr {E : VerifierEnv p G₁ G₂ Gₜ} {H : Hash} {F : Features}
    {params : ParamsVerifierKZG G₁ G₂} {vk : VerifyingKey (Fr p) G₁}
    {acc : Option AccumulatorEncoding} {inst : Array (Fr p)} {ms : List (Msg (Fr p) G₁)}
    {cp cp' : ChunkPartials p}
    (he : (prepareVia (Gₜ := Gₜ) cp E F vk inst).run (Transcript.initWithHash H (msgsWire E ms)) =
      (prepareVia (Gₜ := Gₜ) cp' E F vk inst).run (Transcript.initWithHash H (msgsWire E ms)))
    (h : PairingCancelsOnVia cp E H F params vk acc inst ms) :
    PairingCancelsOnVia cp' E H F params vk acc inst ms := by
  unfold PairingCancelsOnVia prepareMsgsVia at h ⊢
  rwa [← he]

/-- **A3 of the Rust run is A3 of the zero-safe run.** Hypothesis `hc`: a compressed point read from
    bytes is written as those bytes, so the messages read from `π` are written as `π`. -/
theorem zeroSafe_accPairingCancels_of_a3 {E : VerifierEnv p G₁ G₂ Gₜ}
    (hc : E.g1.compressedRoundtrip) {H : Hash} {F : Features} {params : ParamsVerifierKZG G₁ G₂}
    {vk : VerifyingKey (Fr p) G₁} {ni : Nat} {acc : Option AccumulatorEncoding} {cd : Bytes}
    (h : AccPairingCancels E H F params vk ni acc cd) :
    AccPairingCancelsVia zeroSafePartials E H F params vk ni acc cd := by
  obtain ⟨π, inst, ms, ⟨hn, hread, hcd⟩, hcan⟩ := h
  have hw := msgsWire_eq_of_readMsgs E H F vk inst π ms hc hread
  rw [← readMsgsVia_rust] at hread
  rw [← pairingCancelsOnVia_rust] at hcan
  rcases prepareVia_run_cases (Gₜ := Gₜ) E H F vk inst π with he | hp
  · refine ⟨π, inst, ms, ⟨hn, ?_, hcd⟩, pairingCancelsOnVia_congr (by rw [hw]; exact he) hcan⟩
    unfold readMsgsVia at hread ⊢; rwa [← he]
  · obtain ⟨g, t, hr, -⟩ := (readMsgsVia_eq_some_iff _ E H F vk inst π ms).mp hread
    exact absurd hr (not_ok_of_rustPanics hp _)

/-- **A3 of the zero-safe run is A3 of the Rust run, unless the call is in event A1.** Hypotheses:
    the dummy queries are off, and the round trip of the compressed points. Used by
    `soundDespiteFailures_of_zeroSafe`. -/
theorem a3_or_a1_of_zeroSafe {E : VerifierEnv p G₁ G₂ Gₜ} (hE : E.dummyQueries = false)
    (hc : E.g1.compressedRoundtrip) {H : Hash} {F : Features} {params : ParamsVerifierKZG G₁ G₂}
    {vk : VerifyingKey (Fr p) G₁} {ni : Nat} {acc : Option AccumulatorEncoding} {cd : Bytes}
    (h : AccPairingCancelsVia zeroSafePartials E H F params vk ni acc cd) :
    AccPairingCancels E H F params vk ni acc cd ∨
      LookupZeroDenominator (Gₜ := Gₜ) E H F vk ni cd := by
  obtain ⟨π, inst, ms, ⟨hn, hread, hcd⟩, hcan⟩ := h
  rcases prepareVia_run_cases (Gₜ := Gₜ) E H F vk inst π with he | hp
  · have hread' : readMsgs (Gₜ := Gₜ) E H F vk inst π = some ms := by
      rw [← readMsgsVia_rust]
      unfold readMsgsVia at hread ⊢; rwa [he]
    have hw := msgsWire_eq_of_readMsgs E H F vk inst π ms hc hread'
    refine .inl ⟨π, inst, ms, ⟨hn, hread', hcd⟩, ?_⟩
    rw [← pairingCancelsOnVia_rust]
    exact pairingCancelsOnVia_congr (by rw [hw]; exact he.symm) hcan
  · subst hcd
    exact .inr (hn ▸ a1_of_rustPanics hE hread hp)

/-! ### Event A2 -/

/-- **A2 of the zero-safe run is A2 of the Rust run, unless the call is in event A1.** Hypothesis:
    the dummy queries are off. Used by `certifiedGenerator_of_zeroSafe`. -/
theorem a2_or_a1_of_zeroSafe {E : VerifierEnv p G₁ G₂ Gₜ} (hE : E.dummyQueries = false)
    {H : Hash} {F : Features} {params : ParamsVerifierKZG G₁ G₂} {vk : VerifyingKey (Fr p) G₁}
    {ni : Nat} {acc : Option AccumulatorEncoding} {cd : Bytes}
    (h : EvalChallengeInDomainVia zeroSafePartials E H F params vk ni acc cd) :
    EvalChallengeInDomain E H F params vk ni acc cd ∨
      LookupZeroDenominator (Gₜ := Gₜ) E H F vk ni cd := by
  obtain ⟨π, inst, ms, ⟨hn, hread, hcd⟩, hv, ha, hx⟩ := h
  rcases prepareVia_run_cases (Gₜ := Gₜ) E H F vk inst π with he | hp
  · rw [← evalChallengeInDomainVia_rust]
    refine .inl ⟨π, inst, ms, ⟨hn, ?_, hcd⟩, ?_, ha, hx⟩
    · unfold readMsgsVia at hread ⊢; rwa [he]
    · unfold verifyVia at hv ⊢; rwa [he]
  · subst hcd
    exact .inr (hn ▸ a1_of_rustPanics hE hread hp)

end Midfall.Proofs.ZeroSafe
