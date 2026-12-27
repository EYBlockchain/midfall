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

/-- **T6 for layer H's recursion.**
    * In words: for a recursion of depth `d ≥ 1` whose circuit is `S`, if every level's fold is
      bad with probability at most `εFold j` and every level is knowledge sound with error
      `εKS j`, then the probability that the top proof and accumulator are accepted while the
      state does not unroll `d` valid levels is at most `Σ εKS + Σ εFold`.
    * Hypotheses: those of `ivc_depth_bounded` that are not T6's own: the circuit `S`, the
      encoding (`henc`), the codec laws (`hc`), the field size (`hp`, `hp'`), `1 ≤ d`, and
      `hchain`: level `j + 1`'s instance and proof are those that level `j`'s witness decodes
      to. `hchain` holds by construction when `instAt (j+1)` and `proofAt (j+1)` are defined from
      `witAt j` (it constrains the random variables, not the adversary).
    * Does not say: that the fold bound follows from T5, nor the level bound from T4.
    * Proof: `ivc_depth_bounded`, with `levelSound` read at `0` and at `j + 1`, then
      `Finset.sum_add_distrib`. -/
theorem ivcDepthBounded_of_ivc {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (app : IvcApp p) (V : InnerVerifier p G₁) (sponge : Array (Fr p) → Fr p) (F : Features)
    (numBits : ℕ) (enc : AccumulatorEncoding) (E : VerifierEnv p G₁ G₂ Gₜ) (Hout : Hash)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) {W : Type}
    {Sat : Array (Fr p) → W → Prop}
    (S : IvcCircuitSpec (G₂ := G₂) (Gₜ := Gₜ) app V sponge F numBits enc E.g1 vk W Sat)
    (henc : IvcEncodingOk app enc) (hc : Midfall.Assumptions.G1CodecLaws E.g1)
    (hp : 2 ^ 224 ≤ p) (hp' : p < 2 ^ 256) (d : ℕ) (hd : 1 ≤ d)
    (instAt : ℕ → Ω → Array (Fr p)) (proofAt : ℕ → Ω → Bytes) (witAt : ℕ → Ω → W)
    (εKS εFold : ℕ → ENNReal)
    (hchain : ∀ j ω,
      instAt (j + 1) ω = ivcInst app enc E.g1 (S.decode (witAt j ω)).vkRepr
        (S.decode (witAt j ω)).prevState (S.decode (witAt j ω)).prevAcc ∧
      proofAt (j + 1) ω = (S.decode (witAt j ω)).prevProof) :
    Statements.IvcDepthBounded d (μ (IvcFails app V E Hout F params vk enc d instAt proofAt))
      εKS εFold (foldBound μ app V sponge F numBits enc E params vk S witAt εFold)
      (levelSound μ V E Hout F params vk Sat instAt proofAt witAt εKS) := by
  -- Strategy: as in the docstring; `hKS` at `j ≥ 1` is `levelSound` at `j = k + 1`.
  intro hF hL
  have h := ivc_depth_bounded μ app V sponge F numBits enc E Hout params vk S henc hc hp hp' d hd
    instAt proofAt witAt εKS εFold (hL 0 (by omega))
    (fun j h1 hjd => by
      obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      exact hL (k + 1) hjd)
    hF hchain
  rwa [Finset.sum_add_distrib] at h

end Midfall.Security.Assembly
