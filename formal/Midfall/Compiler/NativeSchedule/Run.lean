import Midfall.Compiler.NativeSchedule.Advice
import Midfall.Compiler.NativeSchedule.ReadRows

/-!
Split the native run *before* asking how many point sets it generated.
This keeps the link from trace to algebra rows, and from algebra rows to
actual successful KZG queries.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.NativeSchedule

open Midfall Midfall.Halo2 Midfall.LoweringV3
open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

theorem algebra_parts
    (g1 : G1Codec G₁) (delta : Fr p) (pcs : Pcs p G₁ G₂ Gₜ)
    (vk : VerifyingKey (Fr p) G₁) (tr : VerifierTrace (Fr p) G₁)
    (xc : G₁) (inst : Array (Fr p))
    {d : DualMSM (Fr p) G₁ G₂ Gₜ} {t₁ t : Transcript}
    (h : (Verifier.verifyAlgebraicConstraints g1 delta Features.solidity pcs vk tr
      #[#[xc]] #[#[inst]]).run t₁ = .ok (d,t)) :
    ∃ alg t₂ qs,
      (Verifier.readAlgebra g1 Features.solidity vk tr.permutations tr.lookups
        tr.trashcans 1 1 #[#[inst]]).run t₁ = .ok (alg,t₂) ∧
      Verifier.linearize delta vk tr.adviceCommitments #[#[xc]]
        tr.y tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges alg = .ok qs ∧
      (pcs.multiPrepare qs).run t₂ = .ok (d,t) := by
  unfold Verifier.verifyAlgebraicConstraints at h
  dsimp only at h
  have hsol : Features.solidity.committedInstances = true := rfl
  have hne : (#[#[xc]] : Array (Array G₁)).isEmpty = false := rfl
  simp only [hsol, ite_true, hne, Bool.false_eq_true, ite_false] at h
  obtain ⟨alg, t₂, hread, hrest⟩ := run_bind_ok h
  obtain ⟨qs, t₂', hlift, hcheck⟩ := run_bind_ok hrest
  obtain ⟨hlin, ht⟩ := lift_run_ok_iff.mp hlift
  subst t₂'
  refine ⟨alg, t₂, qs, hread, hlin, ?_⟩
  obtain ⟨s, _, hget, hfinal⟩ := run_bind_ok hcheck
  rw [StateT_get_run] at hget
  cases hget
  cases hmulti : (pcs.multiPrepare qs).run t₂ with
  | error e =>
    cases e <;> rw [hmulti] at hfinal <;> cases hfinal
  | ok pair =>
    obtain ⟨d', t'⟩ := pair
    rw [hmulti] at hfinal
    exact hfinal

/-- A successful run gives the compile-time point-set count *and* a
nonzero evaluation challenge. No challenge guard is placed on the input. -/
theorem reachable_point_sets
    (g1 : G1Codec G₁) (delta : Fr p) (vk : VerifyingKey (Fr p) G₁)
    (xc : G₁) (inst : Array (Fr p))
    {tr : VerifierTrace (Fr p) G₁} {t₀ t₁ t₂ : Transcript}
    {alg : Verifier.AlgebraRead (Fr p) G₁} {qs : Array (VerifierQuery (Fr p) G₁)}
    {cm : Array (CD (Fr p) G₁)} {ps : Array (Array (Fr p))} {w : Nat}
    (hw : pointSetCount? vk = some w)
    (hp : (parseTrace g1 Features.solidity vk #[#[xc]] #[#[inst]]).run t₀ = .ok (tr,t₁))
    (ha : (Verifier.readAlgebra g1 Features.solidity vk tr.permutations tr.lookups
      tr.trashcans 1 1 #[#[inst]]).run t₁ = .ok (alg,t₂))
    (hl : Verifier.linearize delta vk tr.adviceCommitments #[#[xc]]
      tr.y tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges alg = .ok qs)
    (hc : constructIntermediateSets (kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)) qs =
      .ok (cm,ps)) : alg.x ≠ 0 ∧ ps.size = w := by
  obtain ⟨bf, chunks, hbf, hchunks, hwidth⟩ := pointSetCount?_some hw
  have hr := rows_of_parse_read _ _ _ _ hchunks hp ha
  obtain ⟨ac, hadv⟩ := parseTrace_advice_single _ _ _ _ hp
  rw [hadv] at hl
  exact point_sets_width _ _ _ _ _ _ _ _ _ _ _ hbf hwidth hr hl hc

#assert_axioms algebra_parts [propext, Classical.choice, Quot.sound] native []
#assert_axioms reachable_point_sets [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.NativeSchedule
