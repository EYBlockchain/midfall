import MidfallSecurity.Abstract.Accepts
import Midfall.Proofs.Algebra.Schedule.Facts

/-!
# T1: the Reference verifier refines the abstract verifier (layer A) — crude skeleton

* What this file is: M0 (bytes to scheduled messages) **[proved]**, M9e (pairing to `G₁`
  equation) **[proved]**, and T1 in its refinement direction.
* What it is for: SECURITY-SPEC §7.1; T3 (layer F) starts from `verify_refines_abs`.
* Where it sits: imports `Abstract/Accepts` and the schedule facts of the main package.
* Main declarations: `verify_iff_scheduled` [proved], `pairing_iff` [proved] (with its helpers
  `finrank_G₁_eq_one`, `ofMul_g₁_ne_zero`, `pairing_left_eq_zero`), `verify_refines_abs`.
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

/-- `Additive G₁` is a line over `ZMod p`: a group of order `p` has dimension one, since
    `p = p ^ finrank` (`Module.natCard_eq_pow_finrank`). Used by `pairing_left_eq_zero`. -/
theorem finrank_G₁_eq_one : Module.finrank (ZMod p) (Additive G₁) = 1 := by
  -- Strategy: count elements: `Nat.card (Additive G₁) = p` (prime order) and
  -- `= p ^ finrank` (a finite vector space over `ZMod p`), so `finrank = 1`.
  have hc : Nat.card (Additive G₁) = p := PrimeOrderWith.hCard (G := G₁)
  have : Finite (Additive G₁) := Nat.finite_of_card_ne_zero (by
    rw [hc]; exact (Fact.out : p.Prime).ne_zero)
  have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive G₁)
  rw [hc, Nat.card_zmod] at h
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le ((pow_one p).trans h)).symm

/-- The generator `g₁` is not the zero of `Additive G₁` (`AdmissiblePairing.hG₁`). -/
theorem ofMul_g₁_ne_zero : (Additive.ofMul P.g₁ : Additive G₁) ≠ 0 :=
  fun h0 => P.hG₁ (ofMul_eq_zero.mp h0)

/-- **In words.** Pairing with the generator `g₂` is injective on `G₁`: `e(X, g₂) = 0` forces
    `X = 0`. **Hypotheses.** None beyond the class: prime order of `G₁`, `g₁ ≠ 1` and
    `e(g₁, g₂) ≠ 0` (`hNonDeg`). **Proof.** `X = c • g₁` (dimension one), so
    `0 = e(X, g₂) = c • e(g₁, g₂)`, and `c = 0` since `ZMod p` is a field. Used by
    `pairing_iff`. -/
theorem pairing_left_eq_zero (X : Additive G₁) (h : P.e X (Additive.ofMul P.g₂) = 0) :
    X = 0 := by
  -- Strategy: (1) write `X = c • g₁` (`finrank_eq_one_iff_of_ne_zero'`); (2) pull `c` out of
  -- the pairing by linearity; (3) `smul_eq_zero`: `c = 0` or `e(g₁, g₂) = 0`, the latter
  -- excluded by `hNonDeg`.
  -- Step 1. (The field is given explicitly: it cannot be read off `X`.)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ZMod p) (Additive.ofMul P.g₁)
    (ofMul_g₁_ne_zero (P := P))).1 (finrank_G₁_eq_one (G₁ := G₁)) X
  subst hc
  -- Step 2.
  have h' : c • P.e (Additive.ofMul P.g₁) (Additive.ofMul P.g₂) = 0 := by
    rw [← LinearMap.smul_apply, ← map_smul]; exact h
  -- Step 3.
  rcases smul_eq_zero.1 h' with hc | hc
  · rw [hc, zero_smul]
  · exact absurd hc P.hNonDeg

/-- **M9e. In words.** Under the setup `SrsOf τ params`, the final pairing check of a dual MSM
    holds exactly when `τ·L = R` in `G₁`. **Hypotheses.** `SrsOf` (D5). **Does not say**
    anything about how `L`, `R` were built. **Proof.** `dualMSM_check_iff`, bilinearity of
    `P.e`, `hNonDeg` and prime order (`rustEq_iff`). -/
theorem pairing_iff (τ : Fr p) (params : ParamsVerifierKZG G₁ G₂) (hs : SrsOf (G₁ := G₁) τ params)
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) :
    DualMSM.check g params = true ↔ gsmul τ g.left.eval = g.right.eval := by
  -- Strategy: (1) `dualMSM_check_iff` and `rustPairingCheck_iff_spec` (with `n_g2 = g₂⁻¹`, from
  -- `ofParams`) turn the check into `e(L, τ·g₂) = e(R, g₂)`; (2) bilinearity moves `τ` to the
  -- left: `e(τ·L, g₂) = e(R, g₂)`; (3) that is `e(τ·L − R, g₂) = 0`, which is `τ·L = R` by
  -- `pairing_left_eq_zero`.
  subst hs
  -- Step 1.
  rw [dualMSM_check_iff, rustPairingCheck_iff_spec _ P.g₂ rfl]
  generalize g.left.eval = L
  generalize g.right.eval = R
  show P.e (Additive.ofMul L) (Additive.ofMul (gsmul τ P.g₂)) =
      P.e (Additive.ofMul R) (Additive.ofMul P.g₂) ↔ _
  -- Step 2. `gsmul` is `•` read through `Additive`.
  have h1 : Additive.ofMul (gsmul τ P.g₂) = τ • Additive.ofMul P.g₂ := rfl
  rw [h1, map_smul, ← LinearMap.smul_apply, ← map_smul]
  -- Step 3.
  constructor
  · intro h
    have h0 : P.e (τ • Additive.ofMul L - Additive.ofMul R) (Additive.ofMul P.g₂) = 0 := by
      rw [map_sub, LinearMap.sub_apply, h, sub_self]
    exact congrArg Additive.toMul (sub_eq_zero.1 (pairing_left_eq_zero _ h0))
  · intro h
    rw [← h]
    rfl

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
