import MidfallSecurity.Abstract.Run
import MidfallSecurity.Opening.Code.Run

/-!
# Row M9e of T1: the final pairing check in `G₁` form (layer A)

* What this file is: `pairing_row`: the pairing check of the `DualMSM` that phase C builds, in
  the `G₁` form `pairing_iff` gives it (`τ·left = right`), is the equation
  `τ·pi = Cfin + x3·pi − v·g₁`.
* What it is for: field `pairing` of `Abs.AcceptsZS`.
* Where it sits: imports `Abstract/Run`; used by `Abstract/Refinement` (which applies
  `pairing_iff` first).
* Main declarations: `pairing_row`.
* How to read it: phase C's dual is `(π, C − v·G + x3·π)`; `pairing_iff` turns the check into
  `τ·left = right` in `G₁`.
* What it does not do: say what `Cfin` is (`opening_rows`).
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

/-- **M9e. In words.** If phase C built `c` and `τ·left = right` holds for `c.dual` (the `G₁`
    form of its pairing check, `pairing_iff`), then `τ·pi = Cfin + x3·pi − v·g₁` in `G₁`.
    **Hypotheses.** The phase-C run (it fixes the shape of `c.dual`); `hpair`.
    **Does not say** anything about `Cfin`, `v`.
    **Proof.** `c.dual.left` is the one-term MSM of `pi` (eval `pi`, the `[1]` shortcut of
    `MSMKZG.eval`), `c.dual.right` is `finalCom` with the terms `x3·pi` and `v·g₁⁻¹` appended (eval
    the product, `gsmul v g₁⁻¹ = (gsmul v g₁)⁻¹`). -/
theorem pairing_row (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (τ : Fr p)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ) (t₃ t₄ : Transcript)
    (hC : (phaseC (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field F a b).run t₃ = .ok (c, t₄))
    (hwf : c.finalCom.Wf)
    (hpair : gsmul τ c.dual.left.eval = c.dual.right.eval) :
    gsmul τ c.pi = c.finalCom.eval * gsmul b.x3 c.pi * (gsmul c.v P.g₁)⁻¹ := by
  obtain ⟨-, hv, hleft, hright⟩ := Opening.phaseC_inv hC
  have hleftWf : c.dual.left.Wf := by
    rw [hleft]
    exact ⟨rfl, rfl⟩
  have hleftEval : c.dual.left.eval = c.pi := by
    have hleftWf' : (MSMKZG.appendTerm MSMKZG.init 1 c.pi
        (CommitmentLabel.custom "π")).Wf := by
      rw [← hleft]; exact hleftWf
    rw [hleft, Opening.msm_eval_wf hleftWf']
    simp [MSMKZG.appendTerm, MSMKZG.init, gsmul_one]
  let scaled : MSMKZG (Fr p) G₁ :=
    { scalars := #[b.x3, c.v], bases := #[c.pi, (P.g₁)⁻¹],
      labels := #[CommitmentLabel.custom "π", CommitmentLabel.custom "-G"] }
  have hscaledWf : scaled.Wf := ⟨rfl, rfl⟩
  have hinv : gsmul c.v P.g₁⁻¹ = (gsmul c.v P.g₁)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← gsmul_mul, inv_mul_cancel, gsmul_one_pt]
  have hrightEval : c.dual.right.eval =
      c.finalCom.eval * (gsmul b.x3 c.pi * gsmul c.v P.g₁⁻¹) := by
    rw [hright, Opening.eval_addMsm hwf hscaledWf, Opening.msm_eval_wf hscaledWf]
    simp [scaled, List.prod_cons, List.prod_nil, mul_assoc]
  rw [hleftEval] at hpair
  rw [hrightEval] at hpair
  rw [hpair, hinv, mul_assoc]

end Midfall.Security.Abstract
