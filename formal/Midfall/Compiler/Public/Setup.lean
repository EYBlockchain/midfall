import Midfall.Compiler.Public.Build

/-! Recover the setup checks and the shared fingerprint from successful generation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Release

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open Solidity (Mode Bundle Released Context Run Yes No Exact SourceYes fresh Native)
open Midfall.Yul.Bridge (Obs)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {m : Mode} {fuel : Nat} {b : Bundle}


/-- The same raw metadata determines the SRS fingerprint and the key
prefix in both lowering modes. -/
structure Base (gi : GenInput r G₁ G₂ Gₜ) (out : CertOut) : Prop where
  generated : ∃ raw vk, ConstraintSystemMeta.new Features.solidity gi.vk.cs
      gi.cfg.numCommittedInstances = .ok raw ∧
    generateBaseVk gi.codecs (buildInputsOf gi raw) = .ok vk ∧
    srsFingerprint gi.codecs (buildInputsOf gi raw) = .ok out.fingerprint

theorem base_run {art : Solidity.Artifact} (h : Solidity.Evidence gi art) :
    Base gi art.output := by
  cases h with
  | qvm hp _ =>
    cases hp.generated with
    | original hg =>
      obtain ⟨raw,_,hr,hv,hf,_⟩ := generate_spec hg
      obtain ⟨vk,hk⟩ := generateVk_base hv
      exact ⟨raw,vk,hr,hk,hf⟩
    | relative hg =>
      obtain ⟨raw,vk,_,hr,hk,_,hf,_⟩ := hg.lowering
      exact ⟨raw,vk,hr,hk,hf⟩
  | direct hp _ =>
    obtain ⟨raw,hr,hv,hf⟩ := hp.generated.key
    unfold generateVkDirect at hv
    obtain ⟨vk,hk,_⟩ := Midfall.Generator.Certified.cert_except_bind_ok hv
    exact ⟨raw,vk,hr,hk,hf⟩

theorem Base.same_fingerprint {x y : CertOut} (h : Base gi x) (h' : Base gi y) :
    x.fingerprint = y.fingerprint := by
  obtain ⟨r,_,hr,_,hf⟩ := h.generated
  obtain ⟨s,_,hs,_,hf'⟩ := h'.generated
  obtain rfl := Except.ok.inj (hr.symm.trans hs)
  exact Except.ok.inj (hf.symm.trans hf')

private theorem decide_eq {α : Type} {a b : α} {d : Decidable (a = b)}
    (h : decideBool d = true) : a = b := by
  cases d with
  | isTrue e => exact e
  | isFalse _ => cases h

theorem lagrange_base {i : VerifierBuildInputs r G₁ G₂}
    {pre : Word256 × Word256 × Word256 × Word256 × Word256}
    (ok : generateBaseVkPrefix i = .ok pre) :
    i.params.gLagrange.foldl (· * ·) 1 = P.g₁ := by
  unfold generateBaseVkPrefix at ok
  obtain ⟨v0, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
  split at ok
  case h_2 => cases ok
  obtain ⟨v2, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
  obtain ⟨v3, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
  obtain ⟨v4, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
  obtain ⟨v5, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
  obtain ⟨v6, _, ok⟩ := Midfall.Generator.Certified.cert_except_bind_ok ok
  dsimp only at ok
  split at ok
  · rename_i hg
    exact decide_eq hg
  · cases ok

theorem tau_check {i : VerifierBuildInputs r G₁ G₂} {c : VkPointCodecs G₁ G₂}
    {vk : Halo2VerifyingKey} (h : generateBaseVk c i = .ok vk) :
    srsTauIsConsistent i.params.gLagrange i.vk.domain.getOmega i.params.sG2 = true := by
  obtain ⟨pre,_,hb⟩ := generateBaseVk_parts h
  obtain ⟨_,_,_,_,_,_,he,_⟩ := generateBaseVkBody_parts hb
  simp only [generateBaseVkEncodings] at he
  split at he
  · rename_i hτ
    exact hτ
  · cases he

/-- Algebraic consistency of the supplied values. A trusted ceremony
and secrecy of the evaluation point are separate requirements. -/
structure Coherent (gi : GenInput r G₁ G₂ Gₜ) : Prop where
  sum : gi.srs.gLagrange.foldl (· * ·) 1 = P.g₁
  generator : gi.srs.g2 = P.g₂
  pairing : P.e (Additive.ofMul (srsTauCommitment gi.srs.gLagrange gi.vk.domain.getOmega))
    (Additive.ofMul P.g₂) = P.e (Additive.ofMul P.g₁) (Additive.ofMul gi.srs.sG2)

theorem Base.coherent {out : CertOut} (h : Base gi out) : Coherent gi := by
  obtain ⟨_,_,_,hb,_⟩ := h.generated
  obtain ⟨_,hp,_⟩ := generateBaseVk_parts hb
  refine ⟨lagrange_base hp,eq_of_beq (generateBaseVk_g2_check hb),?_⟩
  exact congrArg Multiplicative.toAdd (decide_eq (tau_check hb))

theorem coherent {a : Artifact} (h : compile fuel gi m = some a) : Coherent gi :=
  (base_run (released h).1.source.evidence).coherent


#assert_axioms base_run [propext, Classical.choice, Quot.sound] native []
#assert_axioms Base.same_fingerprint [propext, Classical.choice, Quot.sound] native []
#assert_axioms lagrange_base [propext, Classical.choice, Quot.sound] native []
#assert_axioms tau_check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Base.coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms coherent [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Release
