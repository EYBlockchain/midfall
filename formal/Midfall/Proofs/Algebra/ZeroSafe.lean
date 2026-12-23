import Midfall.Proofs.Algebra.Main
import Midfall.Proofs.Algebra.Stages.ZeroSafe

/-!
# Midfall.Proofs.Algebra.ZeroSafe: the algebra bridge against the zero-safe verifier

## Purpose
`gen_algebra` compares the meaning of the generated code with the Rust verifier, outside three
events. This file compares it with the zero-safe verifier (`Midfall/Reference/ZeroSafe.lean`),
outside two. The generated code multiplies the partial products of a lookup out, and so does that
verifier, so a zero denominator needs no exception. Layer: algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `gen_zeroSafeAlgebra`: **outside A2 and A3 of the zero-safe run, the meaning of the generated code
  accepts a call exactly when the zero-safe verifier accepts its calldata.**
* `zeroSafeLinearizes_gen`: the one new comparison, with its hypotheses met for `gen`.

## Proof strategy
Part 1 is a fact about the code alone and is taken over (`part1_gen`). Part 2 is `zeroSafe_sound`
and `zeroSafe_complete`, from the records of `gen_algebra` (`stageAgrees_of`, `agrees_gen`) and
`linearize_zeroSafe`.

## Assumptions
Those of `Statements.CertifiedGeneratorZeroSafe`. The axioms are Lean's three standard ones.

## References
docs/STAGES.md §4, §7; `Midfall/Proofs/Main.lean` (the headlines that use it).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra

open YulSemantics.EVM (U256 ExecEnv)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra.Stages
open Midfall.Reference.Schedule
open Midfall.Gen (Plan QuotientSection)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {H : Halo2.Hash} {I : GenInput} {A : Artifacts} {p : Plan} {Q : QuotientSection}
  {E : VerifierEnv r G₁ G₂ Gₜ} {c₂ : G2Enc G₂} {vk : VerifyingKey (Fr r) G₁}
  {params : ParamsVerifierKZG G₁ G₂}

/-- **The zero-safe linearization succeeds with the contract's queries, for the generator's
    output.** The hypotheses of `linearize_zeroSafe` (`QComp`) are met by the facts of a successful
    `gen`, as in `vThms_gen`. -/
theorem zeroSafeLinearizes_gen
    (hT : TypedFacts E c₂ I A p Q vk params) (hrc : RustConstants E) :
    ZeroSafeLinearizes E (Features.of I.render) vk (stagesOf E.g1 P.g₁ H p vk)
      (M1Of E H (Features.of I.render) p vk) (M2Of p vk) :=
  fun _ _ _ _ _ _ h1 hl => linearize_zeroSafe
    { encoded := ⟨_, hT.encoded⟩, key := hT.trace, weight := hT.weight, delta := hrc.delta,
      first := h1, lagrange := hl, planned := hT.planned }
end

/-- **The algebra bridge against the zero-safe verifier, for the certified generator.**

    In words: let the generator accept the input `I`, let the contracts be linked, and let the
    setting be faithful to the input and to the precompiles. Let the call be in neither of the two
    events of the zero-safe run: an accepted proof whose evaluation challenge is in the domain (A2),
    two failing pairing checks that cancel (A3). Then the meaning of the generated code accepts the
    call exactly when the zero-safe verifier accepts its calldata.

    Hypotheses: those of `Statements.Algebra`, with the two zero-safe events in the place of the
    three of the Rust run. Nothing is asked of the denominators of the lookups.

    Not said: anything about Yul (`gen_lowering`), or that the zero-safe verifier is sound as a
    proof system.

    Used by `gen_certifiedZeroSafe` (`Midfall/Proofs/Main.lean`). -/
theorem gen_zeroSafeAlgebra (S : Setting) (H : Halo2.Hash) (I : GenInput) (A : Artifacts)
    (fmp : U256) (W : ExecEnv) (P : Precompiles) (call : Call) (hgen : Midfall.gen H I = .ok A)
    (hl : Linked A W) (hS : S.Faithful I P)
    (h2 : ¬ S.ZeroSafeEvalChallengeInDomain H I call.calldata)
    (h3 : ¬ S.ZeroSafeAccPairingCancels H I call.calldata)
    (hfmp : I.render.layout = .raised → fmp.toNat ≤ I.layoutBase) :
    Meaning.Accepts A fmp W P H call ↔ S.ZeroSafeAccepts H I call.calldata := by
  obtain ⟨z, p, c, Q, codehash, hG⟩ := assembled_of_gen hgen
  have hR := hG.facts
  have hT := hG.typedFacts hS.input
  have hr : r ≤ 2 ^ 256 := by decide
  have hSt := stageAgrees_of (vThms_gen hG hT hS.noDummies hS.constants hS.input hS.codec)
    (agreesFacts_gen hR hT hS.codec)
  have hz := zeroSafeLinearizes_gen (H := H) hT hS.constants
  have hA := agrees_gen hG hR hT hS.noDummies hS.constants hS.input hS.codec
  have h1 := part1_gen hG hl hS.input hS.codec hS.honest hS.curve fmp hfmp call
  constructor
  · intro hM
    obtain ⟨inst, ms, hn, hk, hcd, ht⟩ := h1.mp hM
    unfold Setting.ZeroSafeAccepts
    unfold Setting.ZeroSafeAccPairingCancels at h3
    rw [hcd] at h3 ⊢
    exact (zeroSafe_sound hSt hz hA (schedWireVia_schedule _ hS.noDummies hr hS.codec H _ S.vk)
      hn hk ht).resolve_right h3
  · intro hR
    refine h1.mpr ((zeroSafe_complete hSt hz hA (fun inst π ms h => ?_) hR).resolve_right h2)
    exact readMsgsVia_scheduled hS.noDummies hT.pointSets hS.codec.compressedRoundtrip h

end Midfall.Proofs.Algebra
