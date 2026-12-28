import MidfallSecurity.Abstract.RowLagrange

/-!
# Rows M3 to M6 of T1: the Reference's identity values are the own formulas (layer A)

* What this file is: `identities_eq`: when `partiallyEvaluateIdentities` succeeds on arrays laid
  out as the own split of the evaluations, its values are `Formulas.identitiesOf`, and every
  LogUp denominator is non-zero (else the Reference panics, `logup.rs:460`).
* What it is for: fields `identities` and `denominators` of `Abs.Accepts`.
* Where it sits: imports `Abstract/RowLagrange`; used by `Abstract/Refinement`.
* Main declarations: `identities_eq`.
* How to read it: a pure statement (no transcript); the arrays are hypotheses in the form
  `algebraOf_named` gives them.
* What it does not do: say where the arrays come from.
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs.Algebra.Stages

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **M3 to M6. In words.** If the Reference's identity values on arrays laid out as the own
    split of `evals` are `ids`, then the own formulas give `ids` too, and no LogUp denominator is
    zero.
    **Hypotheses.** `hk` (Core's `KeyShape`); `hfx` … `hte`: the arrays are the own split;
    `h`: the Reference's call, at `xn = x^n` and with the challenges of `ch`.
    **Does not say** that the own formulas are `none` when the Reference fails.
    **Proof.** Unfold both sides family by family: gates (`Expression.evaluate` with
    `verifierCallbacks` is `evalE`; the tag is the first simple selector), permutation
    (`Permutation.expressions` against `permValues`, chunk by chunk), LogUp
    (`Logup.expressions` against `lookupValues`: `product·f_j⁻¹ = Π_{k≠j} f_k` when `f_j ≠ 0`, and
    the panic when some `f_j = 0` gives the denominators), trash (the Horner fold is `compress`);
    the Lagrange triple by `lagrangeTriple_eq`. -/
theorem identities_eq (δ : Fr p) (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (inst : Array (Fr p)) (ch : Challenges (Fr p)) (evals : List (Fr p)) (hk : KeyShape vk F)
    (fx ie ae : Array (Fr p)) (pe : Array (Permutation.SetEvaluated (Fr p)))
    (le : Array (Logup.Evals (Fr p))) (te : Array (Trash.Eval (Fr p)))
    (pc : Permutation.CommonEvaluated (Fr p))
    (hfx : fx.toList = Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F evals).fixedRead)
    (hie : Formulas.instanceEvalsOf vk.cs vk.domain inst ch.x
      (Formulas.splitEvals vk F evals).committed = some ie.toList)
    (hae : ae.toList = (Formulas.splitEvals vk F evals).advice)
    (hpc : pc.permutationEvals.toList = (Formulas.splitEvals vk F evals).sigma)
    (hpe : pe.toList = permSetsOf (Formulas.splitEvals vk F evals).perm (permSets vk))
    (hle : le.toList = (Formulas.splitEvals vk F evals).lookups.map fun ev =>
      (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p)))
    (hte : te.toList = (Formulas.splitEvals vk F evals).trash.map fun t =>
      (⟨t⟩ : Trash.Eval (Fr p)))
    (ids : Array (Option Nat × Fr p))
    (h : partiallyEvaluateIdentities δ vk fx #[ie] #[ae] #[pe] #[le] #[te] pc ch.x
      (ch.x ^ vk.n) ch.β ch.γ ch.θ ch.trash ch.user = .ok ids) :
    Formulas.identitiesOf δ vk F inst ch evals = some ids.toList ∧
      ∃ ds, Formulas.denominatorsOf vk F inst ch evals = some ds ∧ ∀ d ∈ ds, d ≠ 0 := by
  sorry

end Midfall.Security.Abstract
