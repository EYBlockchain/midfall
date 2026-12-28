import MidfallSecurity.Statements
import MidfallSecurity.Accumulator.Ivc

/-!
# Layer F: T6 from layer H's depth bound

## What this file is
The link from layer H's `ivc_depth_bounded` (`Accumulator/Ivc.lean`, proved) to the headline T6,
`Statements.IvcDepthBounded`. Chapter: `docs/security/F-assembly.md` §3.6.

## What it is for
T6 is stated over abstract predicates (`EnforcesFold`, `LevelSound`) and errors. This file says
which of layer H's events and bounds they are, and proves T6 for that reading.

## Where it sits
Imports `Statements` and `Accumulator/Ivc`. Nothing imports it yet.

## The main declarations
* `levelSound`: the knowledge-soundness bound of level `j` (the Reference verifier at level `0`,
  the circuit's inner verifier below).
* `foldBound`: the fold bound of level `j`.
* `ivcDepthBounded_of_ivc`: T6 for these predicates, from `ivc_depth_bounded`.

## How to read it
T6's `EnforcesFold i` is read as "the fold of level `i` is bad with probability at most
`foldErr i`". The circuit's enforcement of the fold itself is the parameter `S`
(`IvcCircuitSpec`, one circuit for every level), which T6's text calls the named hypothesis
(decision U5); the step from `S` and T5 to the bound is not proved here (chapter F §3.6, link H1).

## What it does not do
Derive `foldBound` from T5, or `levelSound` from T4 (decision S10: below the top level it is
the named heuristic).
-/

set_option autoImplicit false

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Reference Midfall.Security.Accumulator

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **The knowledge bound of level `j`**, as layer H's `ivc_depth_bounded` takes it: at level `0`
    the Reference verifier accepts level `0`'s proof while its witness fails the step relation
    with probability at most `εKS 0`; at a level `j + 1` the same for the circuit's inner
    verifier `V`. -/
def levelSound {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (V : InnerVerifier p G₁) (E : VerifierEnv p G₁ G₂ Gₜ) (Hout : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) {W : Type}
    (Sat : Array (Fr p) → W → Prop) (instAt : ℕ → Ω → Array (Fr p)) (proofAt : ℕ → Ω → Bytes)
    (witAt : ℕ → Ω → W) (εKS : ℕ → ENNReal) : ℕ → Prop
  | 0 => μ {ω | verify (Gₜ := Gₜ) E Hout F params vk (instAt 0 ω) (proofAt 0 ω) = .ok () ∧
      ¬ Sat (instAt 0 ω) (witAt 0 ω)} ≤ εKS 0
  | j + 1 => μ {ω | V.AcceptsProof (Gₜ := Gₜ) params vk (instAt (j + 1) ω) (proofAt (j + 1) ω) ∧
      ¬ Sat (instAt (j + 1) ω) (witAt (j + 1) ω)} ≤ εKS (j + 1)

/-- **The fold bound of level `j`**: the accumulator that level `j`'s witness decodes to passes
    its check while one of the two it folds does not (`BadFold`), with probability at most
    `εFold j`. -/
def foldBound {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (app : IvcApp p) (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p) (F : Features)
    (numBits : ℕ) (enc : AccumulatorEncoding) (E : VerifierEnv p G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) {W : Type}
    {Sat : Array (Fr p) → W → Prop}
    (S : IvcCircuitSpec (G₂ := G₂) (Gₜ := Gₜ) app V sponge F numBits enc E.g1 vk W Sat)
    (witAt : ℕ → Ω → W) (εFold : ℕ → ENNReal) (j : ℕ) : Prop :=
  μ {ω | BadFold params vk (S.decode (witAt j ω))} ≤ εFold j

/-- **T6 for layer H's recursion.** Proves the headline `Statements.IvcDepthBounded` (proposal
    C20), the statement of `ivc_depth_bounded` with `IvcFails`, `foldBound` and `levelSound`
    unfolded and the hypotheses named. The proof is `ivc_depth_bounded` with the fold and level
    bounds unpacked. -/
theorem ivcDepthBounded_of_ivc : Statements.IvcDepthBounded (p := p) (G₁ := G₁) (G₂ := G₂)
    (Gₜ := Gₜ) := by
  intro Ω _ μ app V sponge F numBits enc E Hout params vk W Sat S henc hc hp hp' d hd
    instAt proofAt witAt εKS εFold hchain hF hL
  have hKS0 : μ {ω | verify (Gₜ := Gₜ) E Hout F params vk (instAt 0 ω) (proofAt 0 ω) = .ok () ∧
      ¬ Sat (instAt 0 ω) (witAt 0 ω)} ≤ εKS 0 :=
    (hL 0 (by omega)).1 rfl
  have hKS : ∀ j, 1 ≤ j → j < d →
      μ {ω | V.AcceptsProof (Gₜ := Gₜ) params vk (instAt j ω) (proofAt j ω) ∧
        ¬ Sat (instAt j ω) (witAt j ω)} ≤ εKS j := by
    intro j h1 hjd
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    exact (hL (k + 1) hjd).2 k rfl
  have h := Accumulator.ivc_depth_bounded (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
    μ app V sponge F numBits enc E Hout params vk S henc hc hp hp' d hd instAt proofAt witAt
    εKS εFold hKS0 hKS hF hchain
  rwa [Finset.sum_add_distrib] at h

end Midfall.Security.Assembly
