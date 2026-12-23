import Midfall.Proofs.ZeroSafe.Bridges
import Midfall.Statements

/-!
# Midfall.Proofs.ZeroSafe.Statements: how the zero-safe statements relate to the others

## Purpose
`Midfall/Statements.lean` has two statements against the zero-safe verifier. This file proves, for
every generator, that each is at least as strong as the statement against the Rust verifier that it
is modelled on, and that the soundness statement follows from the two-sided one as it does for
the Rust verifier. Layer: the statements (SPEC §3).

## Main definitions
None.

## Main statements
* `soundDespiteFailures_of_zeroSafe`: **the zero-safe soundness statement implies the Rust one.**
* `certifiedGenerator_of_zeroSafe`: the zero-safe two-sided statement implies the Rust one.
* `soundDespiteFailuresZeroSafe_of`: the zero-safe soundness statement from the two-sided one, the
  monotonicity under failures and the guard.

## Proof strategy
Outside A1 the two verdicts and their events are the same (`Bridges.lean`), so each hypothesis and
each conclusion of the one statement gives that of the other. The third theorem is the argument of
`soundDespiteFailures_of` (`Midfall/Statements.lean`).

## Assumptions
The statements in the hypotheses; two of the six assumptions of `Setting.Faithful`, which every
statement has: the dummy queries are off, and the laws of the point format.

## References
`Midfall/Statements.lean`; `Bridges.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.ZeroSafe
open Midfall Midfall.Halo2 Midfall.Spec

/-- **The zero-safe soundness statement implies the Rust one**, for every generator.

    In words: if `SoundDespiteFailuresZeroSafe` holds of a generator, so does
    `SoundDespiteFailures`. So nothing is lost by reading the zero-safe one first.

    Not said: that the Rust one implies the zero-safe one. It cannot: it says nothing in A1.

    Proof: the call is not in A1 and not in A3 of the Rust run, so it is not in A3 of the zero-safe
    run (`a3_or_a1_of_zeroSafe`). The zero-safe verifier accepts, hence the Rust verifier does
    (`accepts_or_a1_of_zeroSafe`). -/
theorem soundDespiteFailures_of_zeroSafe {gen : Generator}
    (h : Statements.SoundDespiteFailuresZeroSafe gen) : Statements.SoundDespiteFailures gen := by
  intro S H I A fmp W P call hgen hlink hS h1 h3 hacc
  have h3' : ¬ S.ZeroSafeAccPairingCancels H I call.calldata := fun hx =>
    (a3_or_a1_of_zeroSafe hS.noDummies hS.codec.compressedRoundtrip hx).elim h3 h1
  exact (accepts_or_a1_of_zeroSafe hS.noDummies
    (h S H I A fmp W P call hgen hlink hS h3' hacc)).resolve_right h1

/-- **The zero-safe two-sided statement implies the Rust one**, for every generator.

    In words: if `CertifiedGeneratorZeroSafe` holds of a generator, so does `CertifiedGenerator`.

    Proof: as for `soundDespiteFailures_of_zeroSafe`, with `a2_or_a1_of_zeroSafe` for the event A2
    and `zeroSafe_accepts_of_accepts` for the other direction. -/
theorem certifiedGenerator_of_zeroSafe {gen : Generator}
    (h : Statements.CertifiedGeneratorZeroSafe gen) : Statements.CertifiedGenerator gen := by
  intro S H I A fmp W P call hgen hlink hS hx hfmp
  have h1 : ¬ S.LookupZeroDenominator H I call.calldata := fun h => hx (.inl h)
  have h2 : ¬ S.ZeroSafeEvalChallengeInDomain H I call.calldata := fun h =>
    (a2_or_a1_of_zeroSafe hS.noDummies h).elim (fun h => hx (.inr (.inl h))) h1
  have h3 : ¬ S.ZeroSafeAccPairingCancels H I call.calldata := fun h =>
    (a3_or_a1_of_zeroSafe hS.noDummies hS.codec.compressedRoundtrip h).elim
      (fun h => hx (.inr (.inr h))) h1
  rw [h S H I A fmp W P call hgen hlink hS h2 h3 hfmp]
  exact and_congr_right fun _ =>
    ⟨fun h => (accepts_or_a1_of_zeroSafe hS.noDummies h).resolve_right h1,
      zeroSafe_accepts_of_accepts _ _ _ _ _ _ _ _⟩

/-- **Failure monotonicity, the zero-safe two-sided statement and the guard give zero-safe
    soundness, whatever the gas**; for every generator. The argument of `soundDespiteFailures_of`:
    in A2 the zero-safe verifier accepts, a run with failures gives one without, and when the bound
    on the free-memory pointer fails the guard lets nothing through. -/
theorem soundDespiteFailuresZeroSafe_of {gen : Generator} (hM : Statements.FailureMonotone gen)
    (hC : Statements.CertifiedGeneratorZeroSafe gen) (hG : Statements.GuardFailsClosed gen) :
    Statements.SoundDespiteFailuresZeroSafe gen := by
  intro S H I A fmp W P call hgen hlink hS h3 hacc
  by_cases h2 : S.ZeroSafeEvalChallengeInDomain H I call.calldata
  · exact Setting.zeroSafeAccepts_of_evalChallengeInDomain h2
  have hrun := hM H I A fmp W P call hgen hlink hacc
  by_cases hfmp : I.render.layout = .raised → fmp.toNat ≤ I.layoutBase
  · exact ((hC S H I A fmp W P call hgen hlink hS h2 h3 hfmp).mp hrun).2
  · have hraised : I.render.layout = .raised := Classical.byContradiction fun h =>
      hfmp fun h' => absurd h' h
    have hlt : I.layoutBase < fmp.toNat := Nat.lt_of_not_le fun h => hfmp fun _ => h
    exact absurd hrun (hG H I A fmp W P call hgen hlink hraised hlt)

end Midfall.Proofs.ZeroSafe
