import MidfallSecurity.Code.Queries
import MidfallSecurity.Code.Identities
import MidfallSecurity.Code.MultiPrepare
import MidfallSecurity.Statements
import Midfall.Proofs.Algebra.Schedule.Walk

/-!
# Code.NoPanic: where `verify` can panic, on a key with the planner's three missing checks

## What this file is
The assembly of T10's proof (chapter `docs/security/J-code.md` §4), for the statement that the
chapter proposes in place of `Statements.NoPanic`: `noPanic_of_gaps`. **It is not T10.** T10 as
stated is false (`Code/Refute.lean`, `not_noPanic`): `KeyOf` lets in keys on which every proof
that gets past the reads panics at `plonk/verifier.rs:605`. `noPanic_of_gaps` adds the hypothesis
`KeyGaps vk`, the three checks of the planner that `KeyOf` lacks (finding F1-F3 of the chapter),
and concludes what T10 concludes.

## What it is for
The main session's decision on proposal C7' (chapter §3): if `KeyOf` gains the three checks,
`noPanic_of_gaps` proves the corrected T10 with no further hypothesis.

## Where it sits
Imports `Code/FirstHalf.lean` (stages 1 and 2) and `Statements.lean` (`KeyOf`, `EnvOk`, and the
statement it answers). Imported by nothing.

## The main declarations
* `logupSite`, `kzgSite`, `Allowed`: the two sites T10 allows.
* `KeyGaps`: the three checks (advice queries in range, fixed queries in range, every permutation
  column queried in the current row).
* `Safe.and_reads`: a `Safe` postcondition strengthened by a `Reads` one.
* `partiallyEvaluate_safe` (stage 3b): proved via `Code/Identities.lean`; `multiPrepare_safe`
  (stage 4): proved via `Code/MultiPrepare.lean`.
* `linearize_safe` (stage 3): from 3b and `Code/Queries.lean`.
* `prepareFromAlgebra_safe`: the second half panics only at an allowed site.
* `noPanic_of_gaps`: **the conclusion of T10 under `KeyGaps`**.

## How to read it
`verify_split` cuts `verify` after the reads. The first half never panics (`firstHalf_safe`), so a
panic comes from the second half, `prepareFromAlgebra`, or after it; `assertEmpty` and the pairing
check fail only with ordinary errors. In the second half, `linearize` may panic only at
`logup.rs:460` and the multi-open only at `kzg/mod.rs:479`.

## What it does not do
It does not prove T10 (false): `KeyOf` lacks the three checks.

## Trust
No `sorry`, no axiom. Stage 3b is proved in `Code/Identities.lean`, stage 4 in
`Code/MultiPrepare.lean`, using only the allowed axioms.
-/

set_option autoImplicit false

namespace Midfall.Security.Code

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Security
open Midfall.Proofs.Algebra.Stages (TraceKey)
open Midfall.Reference.Schedule (Reads)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ### The allowed sites and the missing checks -/

/-- The lookup denominator `f_j(x) + β = 0` (`plonk/logup.rs:460`): reachable by the proof. -/
def logupSite : String := "proofs/src/plonk/logup.rs:460"

/-- The opening denominator `x3 - point = 0` (`poly/kzg/mod.rs:479`): reachable by the hash. -/
def kzgSite : String := "proofs/src/poly/kzg/mod.rs:479"

/-- The two sites T10 allows. -/
def Allowed (s : String) : Prop := s = logupSite ∨ s = kzgSite

/-- **The three checks of the planner that `KeyOf` lacks** (chapter `J-code.md` §3, findings F1
    to F3). Each is a check of `Gen/Plan/Protocol.lean`: "advice queries" and "fixed queries" of
    `keyChecks` (with "fixed commitments", which `KeyOf.fixed` already gives), and
    `permQueried`. -/
structure KeyGaps {G : Type} (vk : VerifyingKey (Fr p) G) : Prop where
  /-- Every advice query is of an advice column (else `verifier.rs:605`, F1). -/
  advice : ∀ q ∈ vk.cs.adviceQueries.toList, q.1.index < vk.cs.numAdviceColumns
  /-- Every fixed query is of a fixed column (else `verifier.rs:640`, F3). -/
  fixed : ∀ q ∈ vk.cs.fixedQueries.toList, q.1.index < vk.cs.numFixedColumns
  /-- Every permutation column is queried in the current row (else `circuit.rs:2074`, `:2084`,
      `:2094`, F2). -/
  perm : Midfall.Gen.permQueried vk.cs = true

/-- **A `Safe` postcondition strengthened by what a `Reads` judgement says of the successful
    runs.** -/
theorem Safe.and_reads {α : Type} {S : String → Prop} {m : TranscriptM α} {Q Q' : α → Prop}
    {K : List Midfall.Lowering.WireSlot} (h : Safe S m Q) (hr : Reads m K Q') :
    Safe S m (fun a => Q a ∧ Q' a) := by
  intro t
  have h1 := h t
  cases hm : m.run t with
  | ok r =>
      rw [hm] at h1
      exact ⟨h1, (hr t r.2 r.1 hm).2.choose_spec.2.2.1⟩
  | error e =>
      rw [hm] at h1
      cases e with
      | panic s => exact h1
      | error e => trivial

/-! ### The stages -/

/-- **Stage 3b: the partially evaluated identities panic only at `logup.rs:460`, and every
    selector tag names a column with a fixed commitment.**

    In words: on a key of a circuit with the three checks, on the trace and the record of a first
    half that succeeded, `partiallyEvaluateIdentities` (the Lagrange prelude, the gates, the
    permutation, lookup and trash identities) either succeeds with tags below the number of fixed
    commitments, fails with an ordinary error, or panics at `logup.rs:460`.

    Hypotheses: `KeyOf`, `KeyGaps` (its field `perm` for `circuit.rs:2074`-`:2094`, F2), `EnvOk`;
    the postconditions of `firstHalf_safe` and of `reads_firstHalf`.

    Status: proved in `Code/Identities.lean` (`partiallyEvaluate_safe_aux`), with the three
    `KeyGaps` checks supplied by `hG`. -/
theorem partiallyEvaluate_safe (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) {C : Circuit (Fr p)} {τ : Fr p} {N : ℕ} (hE : EnvOk E F)
    (hK : KeyOf (P := P) C F τ N vk) (hG : KeyGaps vk) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (htr : TraceRows vk tr) (halg : AlgRows vk 1 alg)
    (hts : Midfall.Reference.Schedule.TraceShape vk tr)
    (has : Midfall.Reference.Schedule.AlgebraShape vk (Midfall.Reference.Schedule.committedColumns F)
      alg) :
    SafeE (· = logupSite)
      (fun es : Array (Option Nat × Fr p) =>
        ∀ e ∈ es.toList, ∀ c, e.1 = some c → c < vk.fixedCommitments.size)
      (Midfall.Halo2.partiallyEvaluateIdentities (delta := E.delta) vk alg.fixedEvals
        alg.instanceEvals alg.adviceEvals (alg.permutationsEvaluated.map fun e => e.sets)
        (alg.lookupsEvaluated.map fun row => row.map fun e => e.evaluated)
        (alg.trashcansEvaluated.map fun row => row.map fun e => e.evaluated)
        alg.permutationsCommon alg.x alg.xn tr.beta tr.gamma tr.theta tr.trashChallenge
        tr.challenges) := by
  change SafeE (· = logupSite) (TagsBelow vk)
    (Midfall.Halo2.partiallyEvaluateIdentities (delta := E.delta) vk alg.fixedEvals
      alg.instanceEvals alg.adviceEvals (alg.permutationsEvaluated.map fun e => e.sets)
      (alg.lookupsEvaluated.map fun row => row.map fun e => e.evaluated)
      (alg.trashcansEvaluated.map fun row => row.map fun e => e.evaluated)
      alg.permutationsCommon alg.x alg.xn tr.beta tr.gamma tr.theta tr.trashChallenge
      tr.challenges)
  simpa [logupSite] using
    (partiallyEvaluate_safe_aux (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      (delta := E.delta) (F := F) (vk := vk) (C := C) (τ := τ) (N := N)
      hK ⟨hG.advice, hG.fixed, hG.perm⟩ tr alg htr halg)

/-- **Stage 3: `linearize` panics only at `logup.rs:460`, and its queries are well formed.**

    In words: on a key of a circuit with the three checks, in an admissible environment, on the
    trace and the record of a first half that succeeded (their sizes), `linearize` either succeeds
    with well-formed queries, fails with an ordinary error, or panics at `logup.rs:460`.

    Hypotheses: `KeyOf`, `KeyGaps`, `EnvOk`; the postconditions of `firstHalf_safe` and of the
    main package's `reads_firstHalf`.

    Proof strategy: the three statements of `linearize`. The identities: `partiallyEvaluate_safe`
    (stage 3b). The linearization query: `linCom_safe` (row 3c). The query collection:
    `collectQueries_safe` (row 3d), whose bounds come from `KeyGaps` (F1, F3) and `KeyOf.fixed`. -/
theorem linearize_safe (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    {C : Circuit (Fr p)} {τ : Fr p} {N : ℕ} (hE : EnvOk E F) (hK : KeyOf (P := P) C F τ N vk)
    (hG : KeyGaps vk) (inst : Array (Fr p)) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (htr : TraceRows vk tr) (halg : AlgRows vk 1 alg)
    (hts : Midfall.Reference.Schedule.TraceShape vk tr)
    (has : Midfall.Reference.Schedule.AlgebraShape vk (Midfall.Reference.Schedule.committedColumns F)
      alg) :
    SafeE (· = logupSite) (fun qs => ∀ q ∈ qs.toList, QueryWf q)
      (linearizeAt E F vk inst tr alg) := by
  -- every fixed column has a commitment (`KeyOf.fixed`)
  have hfc : ∀ c < vk.cs.numFixedColumns, c < vk.fixedCommitments.size := by
    intro c hc
    rw [hK.cs] at hc
    have := hK.fixed c hc
    exact (Array.getElem?_eq_some_iff.mp this).1
  obtain ⟨bf, hbf, -⟩ := hK.shape.blinding
  unfold linearizeAt Verifier.linearize
  refine SafeE.bind (partiallyEvaluate_safe E F vk hE hK hG tr alg htr halg hts has)
    fun es hes => ?_
  refine SafeE.bind ((linCom_safe es vk _ _ _ _ _ hes).imp (fun _ h => absurd h id)
    fun _ h => h) fun lc hlc => ?_
  rw [halg.committed]
  refine (collectQueries_safe vk alg.x _ tr.adviceCommitments _ _ _ _ _ _ _ lc
    ?_ htr.advice halg.instances halg.advice halg.perm halg.fixed ⟨bf, hbf⟩ hG.advice
    (fun q hq => hfc _ (hG.fixed q hq)) hlc).imp (fun _ h => absurd h id) fun _ h => h
  simp only [hE.committed, ↓reduceIte]
  intro r hr
  simp [solCommitted] at hr
  subst hr
  simp

/-- **Stage 4: the multi-open panics only at `kzg/mod.rs:479`.**

    In words: without the dummy queries (`EnvOk.dummy`), on well-formed queries, `multi_prepare`
    either succeeds, fails with an ordinary error (a short proof, a repeated query), or panics at
    `kzg/mod.rs:479` (`x3` at a point of a set).

    Hypotheses: `hd : E.dummyQueries = false`, `hq`.

    Status: proved in `Code/MultiPrepare.lean` (`multiPrepare_safe_of_false`). -/
theorem multiPrepare_safe (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (hd : E.dummyQueries = false) (queries : Array (VerifierQuery (Fr p) G₁))
    (hq : ∀ q ∈ queries.toList, QueryWf q) :
    Safe (· = kzgSite)
      ((Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries).multiPrepare queries)
      (fun _ => True) := by
  change Safe (· = kzgSite)
    (Midfall.Halo2.multiPrepare (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries queries)
    (fun _ => True)
  rw [hd]
  simpa [kzgSite] using
    (multiPrepare_safe_of_false (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E.g1 E.field F queries hq)

/-- **The second half panics only at an allowed site.**

    In words: under the hypotheses of stage 3, `prepareFromAlgebra` (linearize, then the
    multi-open with its error collapse) either succeeds, fails with an ordinary error, or panics at
    `logup.rs:460` or `kzg/mod.rs:479`.

    Proof strategy: `linearize_safe` for the lifted call; the collapse re-throws a panic of the
    multi-open unchanged (`multiPrepare_safe`) and turns its errors into `Error.opening`. -/
theorem prepareFromAlgebra_safe (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) {C : Circuit (Fr p)} {τ : Fr p} {N : ℕ} (hE : EnvOk E F)
    (hK : KeyOf (P := P) C F τ N vk) (hG : KeyGaps vk) (inst : Array (Fr p))
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (htr : TraceRows vk tr) (halg : AlgRows vk 1 alg)
    (hts : Midfall.Reference.Schedule.TraceShape vk tr)
    (has : Midfall.Reference.Schedule.AlgebraShape vk (Midfall.Reference.Schedule.committedColumns F)
      alg) :
    Safe Allowed (prepareFromAlgebra E.delta F
      (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk solCommitted
      (solInstances inst) tr alg) (fun _ => True) := by
  unfold prepareFromAlgebra
  refine Safe.bind (Q₁ := fun qs => ∀ q ∈ qs.toList, QueryWf q)
    (Safe.lift (r := linearizeAt E F vk inst tr alg)
      ((linearize_safe E F vk hE hK hG inst tr alg htr halg hts has).imp
        (fun s h => Or.inl h) fun _ h => h)) fun qs hqs => ?_
  refine Safe.get.bind fun t _ => ?_
  have hm := multiPrepare_safe (G₂ := G₂) (Gₜ := Gₜ) E F hE.dummy qs hqs t
  intro t'
  revert hm
  cases (( Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries).multiPrepare qs).run t with
  | ok r => intro _; exact trivial
  | error e =>
      cases e with
      | panic s => intro hs; exact Or.inr hs
      | error e => intro _; exact trivial

/-! ### The assembly -/

/-- **The conclusion of T10, under the three checks of the planner that `KeyOf` lacks.**

    In words: on a key of a circuit (`KeyOf`) that also passes the planner's checks "advice
    queries", "fixed queries" and `permQueried` (`KeyGaps`), in an admissible environment, with
    fewer than `2^31` public inputs, the Reference verifier panics, if at all, at
    `plonk/logup.rs:460` or `poly/kzg/mod.rs:479`.

    Hypotheses: those of `Statements.NoPanic` and `hG : KeyGaps vk`. Without `hG` the conclusion
    is false (`Code/Refute.lean`, `not_noPanic`).

    Does not say which proofs reach the two sites (research 15 §2: both are reachable).

    Proof strategy: `verify_split`. The first half never panics (`firstHalf_safe`), so an error
    there is ordinary. On its success, the second half panics only at an allowed site
    (`prepareFromAlgebra_safe`, whose shape hypotheses are the first half's postconditions,
    `firstHalf_safe` and `reads_firstHalf`); `assertEmpty` and the pairing check give only
    ordinary errors. -/
theorem noPanic_of_gaps (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p))
    (τ : Fr p) (N : ℕ) (hE : EnvOk E F) (hK : KeyOf (P := P) C F τ N vk) (hG : KeyGaps vk)
    (inst : Array (Fr p)) (π : Bytes) (site : String) (hni : inst.size < 2 ^ 31)
    (h : verify (Gₜ := Gₜ) E H F params vk inst π = .error (Fault.panic site)) :
    site = "proofs/src/plonk/logup.rs:460" ∨ site = "proofs/src/poly/kzg/mod.rs:479" := by
  rw [verify_split] at h
  -- the first half, with both postconditions
  have h1 := (Safe.and_reads (firstHalf_safe E.g1 F vk hE.committed hK.shape.trace inst hni)
    (Midfall.Reference.Schedule.reads_firstHalf E.g1 F vk inst)) (Transcript.initWithHash H π)
  change SafeE _ _ (runUpToAlgebra E H F vk inst π) at h1
  cases hr : runUpToAlgebra E H F vk inst π with
  | error e =>
      rw [hr] at h h1
      cases h
      exact absurd h1 id
  | ok v =>
      obtain ⟨⟨tr, alg⟩, t₁⟩ := v
      rw [hr] at h h1
      obtain ⟨⟨htr, halg⟩, hts, has⟩ := h1
      have h2 := prepareFromAlgebra_safe E F vk hE hK hG inst tr alg htr halg hts has t₁
      dsimp only at h
      revert h h2
      cases (prepareFromAlgebra E.delta F
          (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F E.dummyQueries) vk solCommitted
          (solInstances inst) tr alg).run t₁ with
      | error e =>
          intro h h2
          cases h
          exact h2
      | ok r =>
          intro h _
          obtain ⟨g, t⟩ := r
          -- `assertEmpty` and the pairing check: ordinary errors only
          exfalso
          revert h
          show (do t.assertEmpty
                   if g.check params = true then pure () else throw (Fault.error Error.opening) :
                  Except Fault Unit) ≠ _
          unfold Transcript.assertEmpty
          cases (ByteArray.size t.buffer == t.pos) <;> cases g.check params <;>
            (intro h; cases h)

end Midfall.Security.Code
