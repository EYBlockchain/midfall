import Midfall.Spec.ZeroSafeEvents

/-!
# Midfall.Proofs.ZeroSafe.Ties: at Rust's line, the chain with the hole is the Reference

## Purpose
`Midfall/Reference/ZeroSafe.lean` copies eleven functions of the Reference so as to change one line
of one of them, and `Midfall/Spec/ZeroSafeEvents.lean` copies the events A2 and A3. A reader would
have to compare each copy with its original. This file does it: with Rust's line (`rustPartials`) in
the place of the changed one, every copy **is** its original, as a theorem that the kernel checks.
So the zero-safe verifier differs from the Rust verifier in that line and in no other. Layer:
the Reference (SPEC §3).

## Main definitions
* `linearizeAtVia`: the linearization as the run calls it, with the line as a parameter; a name for
  the proofs.

## Main statements
Each says "the copy, at `rustPartials`, is the original":
* `lookupExpressionsVia_rust`: `Logup.expressions`, the one with the line in it.
* `partiallyEvaluateIdentitiesVia_rust`, `linearizeVia_rust`, `prepareFromAlgebraVia_rust`,
  `prepareVia_rust`, `prepareMsgsVia_rust`, `verifyVia_rust`, `readMsgsVia_rust`, `repackVia_rust`:
  the functions above it.
* `acceptsVia_rust`: **the verdict, `Reference.Accepts`.**
* `carriesVia_rust`, `pairingCancelsOnVia_rust`, `accPairingCancelsVia_rust`,
  `evalChallengeInDomainVia_rust`: the events.
* `readMsgsVia_eq_some_iff`: what it means that the run reads some messages, for every line.

## Proof strategy
The copies have the text of the originals, so the first four ties are `rfl`. `prepareVia` is written
as its two halves; that Rust's `prepare` is its two halves is `prepare_split`. Every later tie
rewrites with the ones before it.

The ties are stated for every prime `p`. At the group order `r` Lean finds two field structures on
`Fr r`, equal but found by different ways, and there `rfl` would have to unfold them.

## Assumptions
None.

## References
`Midfall/Reference/ZeroSafe.lean`; `Midfall/Spec/ZeroSafeEvents.lean`;
`Midfall/Spec/Exclusions.lean` (`prepare_split`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.ZeroSafe
open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference

section
variable {p : ℕ} [Fact (Nat.Prime p)]

/-- **The identities of a lookup, at Rust's line, are Rust's** (`Logup.expressions`), for all
    arguments. This is the function that has the line in it. -/
theorem lookupExpressionsVia_rust :
    lookupExpressionsVia (rustPartials (p := p)) = Logup.expressions := rfl

/-- The list of all identities, at Rust's line, is Rust's (`partiallyEvaluateIdentities`). -/
theorem partiallyEvaluateIdentitiesVia_rust {G : Type} :
    partiallyEvaluateIdentitiesVia (rustPartials (p := p)) (G₁ := G) =
      partiallyEvaluateIdentities := rfl

/-- The linearization, at Rust's line, is Rust's (`Verifier.linearize`). -/
theorem linearizeVia_rust {G : Type} :
    linearizeVia (rustPartials (p := p)) (G₁ := G) = Verifier.linearize := rfl
end

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- The second half of the verifier, at Rust's line, is Rust's (`prepareFromAlgebra`). -/
theorem prepareFromAlgebraVia_rust :
    prepareFromAlgebraVia (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (rustPartials (p := p)) =
      prepareFromAlgebra := rfl

/-- **The run without the final check, at Rust's line, is Rust's `prepare`** with the arguments that
    the contract's shape has. `prepareVia` is defined as two halves; `prepare_split` says that
    Rust's function is its two halves. -/
theorem prepareVia_rust (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) :
    prepareVia rustPartials E F vk inst = prepare E F vk [[1]] [[inst.toList]] :=
  (prepare_split E.g1 E.delta F (Pcs.kzg E.g1 E.field F E.dummyQueries) vk solCommitted
    (solInstances inst)).symm

/-- The run on a message list, at Rust's line, is `prepareMsgs`. -/
theorem prepareMsgsVia_rust :
    prepareMsgsVia (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (rustPartials (p := p)) = prepareMsgs := by
  funext E H F vk inst ms
  rw [prepareMsgs_eq_run]
  unfold prepareMsgsVia
  rw [prepareVia_rust]
  rfl

/-- **The verifier on proof bytes, at Rust's line, is `Reference.verify`.** -/
theorem verifyVia_rust :
    verifyVia (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (rustPartials (p := p)) = verify := by
  funext E H F params vk inst π
  unfold verifyVia
  rw [prepareVia_rust]
  rfl

/-- The messages read, at Rust's line, are those of `readMsgs`. -/
theorem readMsgsVia_rust :
    readMsgsVia (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (rustPartials (p := p)) = readMsgs := by
  funext E H F vk inst π
  unfold readMsgsVia
  rw [prepareVia_rust]
  rfl

/-- The calldata of a native proof, at Rust's line, is that of `repack`. -/
theorem repackVia_rust :
    repackVia (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (rustPartials (p := p)) = repack := by
  funext E H F vk inst π
  unfold repackVia
  rw [readMsgsVia_rust]
  rfl

/-- **The verdict on a calldata, at Rust's line, is `Reference.Accepts`.** So `ZeroSafe.Accepts`,
    the same definition at `zeroSafePartials`, differs from the Rust verdict in that line only. -/
theorem acceptsVia_rust :
    AcceptsVia (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (rustPartials (p := p)) = Accepts := by
  funext E H F params vk ni acc cd
  unfold AcceptsVia
  rw [verifyVia_rust, repackVia_rust]
  rfl

/-- "The calldata carries the proof", at Rust's line, is `Carries`. -/
theorem carriesVia_rust :
    CarriesVia (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (rustPartials (p := p)) =
      Carries (G₂ := G₂) (Gₜ := Gₜ) := by
  funext E H F vk ni cd π inst ms
  unfold CarriesVia
  rw [readMsgsVia_rust]
  rfl

/-- "The batched pairing cancels" on messages, at Rust's line, is `PairingCancelsOn`. -/
theorem pairingCancelsOnVia_rust :
    PairingCancelsOnVia (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (rustPartials (p := p)) =
      PairingCancelsOn := by
  funext E H F params vk acc inst ms
  unfold PairingCancelsOnVia
  rw [prepareMsgsVia_rust]
  rfl

/-- **The event A3, at Rust's line, is `AccPairingCancels`.** -/
theorem accPairingCancelsVia_rust :
    AccPairingCancelsVia (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (rustPartials (p := p)) =
      AccPairingCancels := by
  funext E H F params vk ni acc cd
  unfold AccPairingCancelsVia
  rw [carriesVia_rust, pairingCancelsOnVia_rust]
  rfl

/-- **The event A2, at Rust's line, is `EvalChallengeInDomain`.** -/
theorem evalChallengeInDomainVia_rust :
    EvalChallengeInDomainVia (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (rustPartials (p := p)) =
      EvalChallengeInDomain := by
  funext E H F params vk ni acc cd
  unfold EvalChallengeInDomainVia
  rw [carriesVia_rust, verifyVia_rust]
  rfl

/-! ### The linearization, as the run calls it -/

/-- **`linearizeAt` with the partial products as a parameter**: `linearizeVia` as `prepareVia` calls
    it in the contract's shape, on the trace and the record of the first half. The text of
    `linearizeAt` (`Midfall/Spec/Exclusions.lean`). A name for the proofs; no statement uses it. -/
def linearizeAtVia (cp : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (trace : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) : Except Fault (Array (VerifierQuery (Fr p) G₁)) :=
  linearizeVia cp (delta := E.delta) vk
    (adviceCommitments := trace.adviceCommitments)
    (committedInstances := if F.committedInstances then solCommitted
      else arrayReplicate (solInstances inst).size (#[] : Array G₁))
    (y := trace.y) (beta := trace.beta) (gamma := trace.gamma) (theta := trace.theta)
    (trashChallenge := trace.trashChallenge) (challenges := trace.challenges) alg

/-- At Rust's way it is `linearizeAt`. -/
theorem linearizeAtVia_rust :
    linearizeAtVia (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (rustPartials (p := p)) = linearizeAt := rfl

/-! ### The messages read, in terms of the run -/

/-- **What it means that the run reads `ms`**, whatever way the partial products are computed:
    `readMsgsVia` returns `ms` exactly when the run succeeds, reads every byte of `π`, and its log
    decodes record by record to `ms`.

    It is `readMsgs_eq_some_iff` (`Midfall/Reference/Verdict.lean`) for the chain with the hole,
    with the same proof: case on the run, then on whether bytes are left. Used in `Bridges.lean` and
    by `schedWireVia_schedule` (`Midfall/Proofs/Algebra/Schedule/Facts.lean`). -/
theorem readMsgsVia_eq_some_iff (cp : ChunkPartials p) (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash)
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (π : Bytes)
    (ms : List (Msg (Fr p) G₁)) :
    readMsgsVia (Gₜ := Gₜ) cp E H F vk inst π = some ms ↔
      ∃ g t, (prepareVia (Gₜ := Gₜ) cp E F vk inst).run (Transcript.initWithHash H π) =
          .ok (g, t) ∧ t.pos = t.buffer.size ∧ t.log.toList.mapM (logDispatch E) = some ms := by
  unfold readMsgsVia
  cases hrun : (prepareVia (Gₜ := Gₜ) cp E F vk inst).run (Transcript.initWithHash H π) with
  | error e =>
      simp only [Except.toOption, Bind.bind, Option.bind]
      constructor
      · intro h; cases h
      · rintro ⟨g, t, h, -⟩; cases h
  | ok q =>
      obtain ⟨g, t⟩ := q
      simp only [Except.toOption, Bind.bind, Option.bind]
      by_cases hne : t.buffer.size ≠ t.pos
      · rw [ite_eq_left hne]
        constructor
        · intro h; cases h
        · rintro ⟨g', t', h, hpos, -⟩
          cases h
          exact absurd hpos.symm hne
      · rw [ite_eq_right hne]
        constructor
        · intro h
          exact ⟨g, t, rfl, by omega, h⟩
        · rintro ⟨g', t', h, -, hmap⟩
          cases h
          exact hmap

end Midfall.Proofs.ZeroSafe
