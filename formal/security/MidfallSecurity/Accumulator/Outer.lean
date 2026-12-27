import Midfall.Proofs.Rarity
import MidfallSecurity.Accumulator.Fold

/-!
# Accumulator.Outer: the outermost accumulator check, in its three forms

## What this file is
The three verdicts on the accumulator of the top proof (R/06 §3): V2, the Lean verdict
`Reference.Accepts` (two separate checks, no fold); V1, Rust's `verify_final` (one fold with a
sponge scalar `r`); V3, the contract (one batched check with `α = batchAlpha …`, event A3).

## What it is for
T5 is used at the outermost level only for V1 and V3; for V2 the check is a plain pairing
equation. This file states each as a count, for layers F, G and T7.

## Where it sits
Imports `Proofs/Rarity` (`a3_atMostOne`) and `Accumulator/Fold`.

## The main declarations
`accumulatorOk_defect`, `verifyFinal_two_checks`, `a3_atMost`, `a3_alpha_atMost`.

## How to read it
One section per verdict.

## What it does not do
No model of the Poseidon sponge (V1) nor of Keccak (V3): the scalar is quantified.
-/

set_option autoImplicit false

namespace Midfall.Security.Accumulator

open Midfall Midfall.Halo2 Midfall.Reference

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **V2: `accumulatorOk` gives an accumulator of defect zero**, with no fold and no bad set.
    Proof: unfold `accumulatorOk`, then `defect_eq_zero_of_check`. -/
theorem accumulatorOk_defect (E : VerifierEnv p G₁ G₂ Gₜ) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (enc : AccumulatorEncoding) (inst : Array (Fr p))
    (h : accumulatorOk E params vk (some enc) inst) :
    ∃ a : KzgAcc (Fr p) G₁ G₂ Gₜ, readAcc E.g1 vk enc inst = some a ∧
      defect params (selfVkFixedBases (P := P) vk) a = 0 := by
  -- Short: take the witness of `accumulatorOk`.
  obtain ⟨a, hr, hc⟩ := h
  exact ⟨a, hr, defect_eq_zero_of_check a params _ hc⟩

/-- **V1 → V2 outside a bad set**: Rust's `verify_final` folds the proof's accumulator `k`
    with the instance accumulator `a` and checks once. Unless both pass separately, at most
    `fold2Bound` scalars `r` make the single check pass. `r` is Poseidon of both encodings
    (not ported). Proof: `deferredCheck_two` with `a₀ = k`, `a₁ = a`. -/
theorem verifyFinal_two_checks (F : Features) (numBits : ℕ) (params : ParamsVerifierKZG G₁ G₂)
    (vk : VerifyingKey (Fr p) G₁) (k a : KzgAcc (Fr p) G₁ G₂ Gₜ)
    (hk : WellSized k) (ha : WellSized a) (nk : NamesIn (selfVkFixedBases (P := P) vk) k)
    (na : NamesIn (selfVkFixedBases (P := P) vk) a)
    (hfail : ¬ (k.check params (selfVkFixedBases (P := P) vk) = .ok true ∧
      a.check params (selfVkFixedBases (P := P) vk) = .ok true)) :
    AtMost {r : Fr p | ∃ out, KzgAcc.accumulate F numBits r #[k, a] = .ok out ∧
      out.check params (selfVkFixedBases (P := P) vk) = .ok true} (fold2Bound p F numBits) :=
  -- Direct application of the two-input count.
  deferredCheck_two F numBits params _ k a hk ha nk na hfail

/-- **V3, event A3 as a count**: unless both of Rust's equations hold, at most one `α` passes
    the contract's batched check. Proof: `a3_atMostOne` and `Set.Subsingleton.encard_le_one`. -/
theorem a3_atMost (params : ParamsVerifierKZG G₁ G₂) (KL KR AL AR : G₁)
    (h : ¬ (rustPairingCheck params KL KR ∧ rustPairingCheck params AL AR)) :
    AtMost {α : Fr p | batchedPairingCheck params α KL KR AL AR} 1 :=
  -- A subsingleton has at most one element.
  Set.encard_le_one_iff.2 fun _ _ ha hb => Midfall.Proofs.Rarity.a3_atMostOne params KL KR AL AR h ha hb

/-- **V3 with the contract's derivation**: `α = a` unless `a = 0`, then `α = 1`. At most two
    reduced digests `a` are bad. Proof: preimage of `a3_atMost` under `a ↦ if a = 0 then 1
    else a`, whose fibres have at most two elements (`AtMost.preimage`). -/
theorem a3_alpha_atMost (params : ParamsVerifierKZG G₁ G₂) (KL KR AL AR : G₁)
    (h : ¬ (rustPairingCheck params KL KR ∧ rustPairingCheck params AL AR)) :
    AtMost {a : Fr p | batchedPairingCheck params (if a = 0 then 1 else a) KL KR AL AR} 2 := by
  -- Strategy: the set is the preimage of the set of `a3_atMost` under
  -- `f a = if a = 0 then 1 else a`; a fibre `f ⁻¹' {c}` lies in `{0, c}`, so it has at most two
  -- elements; `AtMost.preimage` gives `1 * 2`.
  have hfib : ∀ c : Fr p, AtMost ((fun a : Fr p => if a = 0 then 1 else a) ⁻¹' {c}) 2 := by
    intro c
    have hsub : (fun a : Fr p => if a = 0 then 1 else a) ⁻¹' {c} ⊆ {0, c} := by
      intro a ha
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at ha
      by_cases h0 : a = 0
      · exact Or.inl h0
      · simp only [h0, ↓reduceIte] at ha
        exact Or.inr ha
    refine (Set.encard_le_encard hsub).trans ((Set.encard_insert_le _ _).trans ?_)
    rw [Set.encard_singleton]
    norm_num
  exact ((a3_atMost params KL KR AL AR h).preimage _ fun c _ => hfib c).mono
    (fun a ha => ha) (by norm_num)

end Midfall.Security.Accumulator
