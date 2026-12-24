import Midfall.Reference.Common.Curve
import ArkLib.Commitments.Functional.KZG.Correctness
import ArkLib.Commitments.Functional.KZG.Binding
import ArkLib.Commitments.Functional.KZG.FunctionBinding.Basic

/-!
# The bridge from the Reference's pairing class to ArkLib's KZG

`Midfall.AdmissiblePairing` (`formal/Midfall/Reference/Common/Curve.lean`) was shaped after the
setting of ArkLib's KZG. This file checks that the shape fits: from the classes that the Reference
verifier is stated over, and nothing more, it builds ArkLib's KZG scheme and restates ArkLib's
three theorems about it. Every proof is ArkLib's theorem applied to the fields of the class.

## What it states

* `arkKzg P n`: ArkLib's `KZG.CommitmentScheme.kzg` with the pairing `P.e`, the generators `P.g₁`
  and `P.g₂`, and the decidable equality that the class carries.
* `arkKzg_perfectCorrectness`: the scheme is perfectly correct (ArkLib's
  `KZG.CommitmentScheme.correctness`).
* `arkKzg_binding_le_tSdh`: the evaluation-binding experiment of any adversary is at most the
  t-SDH experiment of ArkLib's reduction of it (`binding_reduces_to_tSdh`). The hypothesis of
  ArkLib's theorem, that the pairing of the generators is not zero, is the class's `hNonDeg`.
* `arkKzg_functionBinding_le_arsdh`: the same for function binding and ARSDH
  (`function_binding_reduces_to_arsdh`), which keeps ArkLib's hypotheses `1 ≤ n` and `p ≥ n + 2`.

## What it does not state

Nothing about the Reference verifier. ArkLib's scheme opens one polynomial at one point and
checks `e(C / g₁^v, srs₀) = e(π, srs₁ / g₂^z)` on a verifier key `Vector G₂ 2`; the Reference
checks `e(left, sG2) · e(right, -g2) = 1` on a `ParamsVerifierKZG` after a multi-opening
(`Midfall.Halo2.DualMSM.check`). The relation between the two is not written here: the
exponent form of the Reference's check is `Midfall.Security.Opening.check_iff`
(`MidfallSecurity/Opening/Pairing.lean`), proved directly from `AdmissiblePairing` without
ArkLib, because the security layer needs no ArkLib theorem about KZG (SECURITY-SPEC §4.1, S6).

## How to read it

ArkLib declares three *local* instances of `OracleInterface (Fin (n + 1) → ZMod p)` (one per
file: `KZG.instOracleInterfaceForallFinHAddNatOfNatZMod` in `Basic.lean`,
`KZG.bindingOracleInterface`, `KZG.functionBindingOracleInterface`), all "evaluate the coefficient
vector at the query". Outside those files the global `OracleInterface.instFunction` is found
instead, which is a different scheme type. So `arkKzg` leaves its type to Lean, and each
statement names, with `(O := …)`, the instance of the ArkLib file whose theorem it restates.

## Trust

No `sorry`, no axiom of its own; `#print axioms` at the end lists what each theorem depends on.
Classic file on purpose (see `Tool.lean`).
-/

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Midfall.Security.Bridge

open Midfall

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]

/-- **ArkLib's KZG scheme over the Reference's pairing**, for polynomials of degree at most `n`.

    The pairing is `P.e`, the generators are `P.g₁` and `P.g₂`, and the decidable equality on
    `Gₜ` that ArkLib asks as a class is the field `P.decEqGₜ`. Nothing else is needed: the
    remaining classes of ArkLib's KZG are the classes the Reference is stated over. -/
abbrev arkKzg (P : AdmissiblePairing G₁ G₂ Gₜ) (n : ℕ) :=
  -- The type is left to Lean on purpose: `KZG.CommitmentScheme.kzg` is stated with ArkLib's local
  -- `OracleInterface (Fin (n + 1) → ZMod p)` instance (evaluation of the coefficient vector), and
  -- writing the type out here would elaborate it with the global `OracleInterface.instFunction`
  -- instead, which is a different scheme type (the error of the earlier draft of this file).
  letI : DecidableEq Gₜ := P.decEqGₜ
  KZG.CommitmentScheme.kzg (g₁ := P.g₁) (g₂ := P.g₂) (n := n) P.e

/-- **The bridged scheme is perfectly correct.**

    * Statement: with the empty cache and the lazy random oracle on `unifSpec`, an honest
      commitment and an honest opening of `arkKzg P n` are always accepted.
    * No hypothesis.
    * Proof: ArkLib's `KZG.CommitmentScheme.correctness`. -/
theorem arkKzg_perfectCorrectness (P : AdmissiblePairing G₁ G₂ Gₜ) (n : ℕ) :
    Commitment.perfectCorrectness (O := KZG.instOracleInterfaceForallFinHAddNatOfNatZMod)
      (pure ∅) OracleSpec.randomOracle (arkKzg P n) := by
  letI : DecidableEq Gₜ := P.decEqGₜ
  exact KZG.CommitmentScheme.correctness (g₁ := P.g₁) (g₂ := P.g₂) (n := n) P.e

/-- **Evaluation binding of the bridged scheme reduces to t-SDH.**

    * Statement: for every binding adversary, the probability that it opens one commitment at
      one point to two different values is at most the probability that ArkLib's reduction of it
      wins the t-SDH experiment over `P.g₁`, `P.g₂`.
    * No hypothesis: ArkLib's `pairing g₁ g₂ ≠ 0` is `P.hNonDeg`.
    * Does not say: that either probability is small. That needs a t-SDH assumption restricted
      to a class of adversaries (`Groups.tSdhAssumption`; over all adversaries it is false,
      `Groups.not_tSdhAssumption_univ`).
    * Proof: ArkLib's `KZG.CommitmentScheme.binding_reduces_to_tSdh`. -/
theorem arkKzg_binding_le_tSdh (P : AdmissiblePairing G₁ G₂ Gₜ) (n : ℕ) (AuxState : Type)
    (adversary : KZG.CommitmentScheme.KzgBindingAdversary p G₁ G₂ n unifSpec AuxState) :
    Commitment.bindingExperiment (O := KZG.bindingOracleInterface)
        (pure ∅) (unifFwdImpl unifSpec) (arkKzg P n) AuxState adversary ≤
      Groups.tSdhExperiment (g₁ := P.g₁) (g₂ := P.g₂) n
        (letI : DecidableEq Gₜ := P.decEqGₜ
         KZG.CommitmentScheme.bindingReduction (g₁ := P.g₁) (g₂ := P.g₂) P.e AuxState adversary) := by
  letI : DecidableEq Gₜ := P.decEqGₜ
  exact KZG.CommitmentScheme.binding_reduces_to_tSdh (g₁ := P.g₁) (g₂ := P.g₂) P.e P.hNonDeg
    AuxState adversary

/-- **Function binding of the bridged scheme reduces to ARSDH.**

    * Statement: for every function-binding adversary with `L` openings, the probability that
      it opens one commitment at `L` points to values that no polynomial of degree at most `n`
      takes is at most the probability that ArkLib's reduction of it wins the ARSDH experiment.
    * Hypotheses: `1 ≤ n` and `p ≥ n + 2`, as in ArkLib.
    * Does not say: that either probability is small (see `arkKzg_binding_le_tSdh`).
    * Proof: ArkLib's `KZG.CommitmentScheme.function_binding_reduces_to_arsdh`. -/
theorem arkKzg_functionBinding_le_arsdh (P : AdmissiblePairing G₁ G₂ Gₜ) (n L : ℕ)
    (hn : 1 ≤ n) (hp : p ≥ n + 2) (AuxState : Type)
    (adversary :
      letI : DecidableEq G₁ := P.decEqG₁
      KZG.CommitmentScheme.KzgFunctionBindingAdversary p G₁ G₂ n unifSpec L AuxState) :
    letI : DecidableEq G₁ := P.decEqG₁
    letI : DecidableEq Gₜ := P.decEqGₜ
    Commitment.functionBindingExperiment (O := KZG.functionBindingOracleInterface)
        (pure ∅) (unifFwdImpl unifSpec) rfl AuxState
        (arkKzg P n) adversary ≤
      Groups.arsdhExperiment (g₁ := P.g₁) (g₂ := P.g₂) n
        (KZG.CommitmentScheme.reduction (g₁ := P.g₁) (g₂ := P.g₂) P.e L hn AuxState adversary) := by
  letI : DecidableEq G₁ := P.decEqG₁
  letI : DecidableEq Gₜ := P.decEqGₜ
  exact KZG.CommitmentScheme.function_binding_reduces_to_arsdh (g₁ := P.g₁) (g₂ := P.g₂) P.e L hn
    hp P.hNonDeg AuxState adversary

#print axioms arkKzg
#print axioms arkKzg_perfectCorrectness
#print axioms arkKzg_binding_le_tSdh
#print axioms arkKzg_functionBinding_le_arsdh

end Midfall.Security.Bridge
