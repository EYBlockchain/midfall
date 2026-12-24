import MidfallSecurity.Abstract.Accepts
import Midfall.Proofs.Algebra.Schedule.Facts

/-!
# T1: the Reference verifier refines the abstract verifier (layer A) — crude skeleton

* What this file is: M0 (bytes to scheduled messages) **[proved]**, M9e (pairing to `G₁`
  equation), and T1 in its refinement direction.
* What it is for: SECURITY-SPEC §7.1; T3 (layer F) starts from `verify_refines_abs`.
* Where it sits: imports `Abstract/Accepts` and the schedule facts of the main package.
* Main declarations: `verify_iff_scheduled` [proved], `pairing_iff`, `verify_refines_abs`.
* How to read it: M0 is the exact equivalence; T1 is stated as the implication only, because
  the `identities` field of `Abs.Accepts` is still a stand-in not tied to the parsed evaluations
  (chapter A §3, open item 1).
* What it does not do: the converse of T1 (completeness direction; to come with own M3–M6).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **M0. In words.** The Reference verifier accepts the bytes `π` exactly when `π` is the wire
    form of a message list of the scheduled kinds that the message-level verifier accepts.
    **Hypotheses.** `EnvOk` (codec laws, `p ≤ 2^256`, no dummy queries) and `PointSetsFixed`.
    **Does not say** what `verifyMsgs` checks (rows M1 to M9e). **Proof.** `verify_iff_msgs`,
    `msgsWire_eq_of_readMsgs`, `schedRead_schedule` one way; `prepareMsgs_of_verifyMsgs_ok`,
    `schedWire_schedule` the other. -/
theorem verify_iff_scheduled (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (hE : EnvOk E F) (hF : PointSetsFixed vk F) (inst : Array (Fr p)) (π : Bytes) :
    verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ↔
      ∃ ms : List (Msg (Fr p) G₁), π = msgsWire E ms ∧ ms.map Msg.slot = schedule vk F ∧
        verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () := by
  -- Strategy: as in the docstring.
  have hc := hE.codec.compressedRoundtrip
  rw [verify_iff_msgs E H F params vk inst π hc]
  constructor
  · rintro ⟨ms, hr, hv⟩
    exact ⟨ms, (msgsWire_eq_of_readMsgs E H F vk inst π ms hc hr).symm,
      schedRead_schedule hE.dummy H hF inst π ms hr, hv⟩
  · rintro ⟨ms, rfl, hk, hv⟩
    obtain ⟨g, hg, -⟩ := prepareMsgs_of_verifyMsgs_ok E H F params vk inst ms hv
    exact ⟨ms, schedWire_schedule hE.dummy hE.small hE.codec H F vk inst ms g hk hg, hv⟩

/-- **M9e. In words.** Under the setup `SrsOf τ params`, the final pairing check of a dual MSM
    holds exactly when `τ·L = R` in `G₁`. **Hypotheses.** `SrsOf` (D5). **Does not say**
    anything about how `L`, `R` were built. **Proof.** `dualMSM_check_iff`, bilinearity of
    `P.e`, `hNonDeg` and prime order (`rustEq_iff`). -/
theorem pairing_iff (τ : Fr p) (params : ParamsVerifierKZG G₁ G₂) (hs : SrsOf (G₁ := G₁) τ params)
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) :
    DualMSM.check g params = true ↔ gsmul τ g.left.eval = g.right.eval := by
  -- Strategy: unfold `check` and `ofParams`; `e(L, τ g₂) · e(R, g₂⁻¹) = 1` iff
  -- `e(τ L − R, g₂) = 0` iff `τ L = R` (non-degeneracy, prime order).
  sorry

/-- **T1 (refinement direction). In words.** If the Reference verifier accepts `π`, then `π` is
    the wire form of scheduled messages `ms`, and the abstract verifier accepts their parse with
    the challenges of the hash chain, for some values `V` of the run.
    **Hypotheses.** `EnvOk`, `KeyShape` (schedule fixed, key-only failure sites excluded),
    `SrsOf` (for M9e), `inst.size < 2^31` (the `i32` window, D9).
    **Does not say** the converse (open item 1), nor that `Abs.Accepts` is sound (T3).
    **Proof.** `verify_iff_scheduled`; then `prepareMsgs_ok_iff` splits the run;
    `challenge_eq` (M1); `lagrangeTriple` (M2); `linearize_ok`, `linCom_ok` (M3–M7);
    `collect_ok`, `linearizeVia_queries` (M8); `groups_ok`, `buildQ_ok`, `fEval_sem`,
    `vCalc_ok`, `finalCom_ok`, `dual_eval` (M9a–d); `pairing_iff` (M9e). -/
theorem verify_refines_abs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p)
    (hE : EnvOk E F) (hk : KeyShape vk F) (hs : SrsOf (G₁ := G₁) τ params)
    (inst : Array (Fr p)) (π : Bytes) (hni : inst.size < 2 ^ 31) :
    verify (Gₜ := Gₜ) E H F params vk inst π = .ok () →
      ∃ ms : List (Msg (Fr p) G₁), π = msgsWire E ms ∧ ms.map Msg.slot = schedule vk F ∧
        ∃ V : Abs.Values (Fr p) G₁,
          Abs.Accepts E F vk τ (Abs.challenges H E F vk inst ms) inst (Abs.parse vk F ms) V := by
  -- Strategy: as in the docstring, stage by stage.
  sorry

end Midfall.Security.Abstract
