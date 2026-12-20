import Midfall.Compiler.NativeSchedule.Check

/-! The advice scatter keeps one row per proof, including when a phase reads
zero advice columns. The native entry point prepares a single proof. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.NativeSchedule

open Midfall Midfall.Halo2 Midfall.LoweringV3
open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type} [Group G₁] {t t' : Transcript}

theorem adviceProofFold_single (g1 : G1Codec G₁) (cols : List Nat)
    {seed out : List (List (Nat × G₁))}
    (hs : seed.length = 1)
    (h : (adviceProofFold g1 1 cols seed).run t = .ok (out, t')) :
    out.length = 1 := by
  obtain ⟨row, rfl⟩ := List.length_eq_one_iff.mp hs
  unfold adviceProofFold at h
  rw [List.range_one, List.foldlM_cons] at h
  obtain ⟨_, _, hstep, hrest⟩ := run_bind_ok h
  obtain ⟨_, _, _, hpush⟩ := run_bind_ok hstep
  rw [List.foldlM_nil] at hrest
  cases hrest
  cases hpush
  simp

theorem phaseStep_single (g1 : G1Codec G₁) (vk : VerifyingKey (Fr p) G₁)
    (ph : Phase) {seed out : List (List (Nat × G₁)) × List (Nat × Fr p)}
    (hs : seed.1.length = 1)
    (h : (phaseStep g1 vk 1 ph seed).run t = .ok (out, t')) :
    out.1.length = 1 := by
  unfold phaseStep at h
  obtain ⟨_, _, hfold, hrest⟩ := run_bind_ok h
  obtain ⟨_, _, _, hfinal⟩ := run_bind_ok hrest
  cases hfinal
  exact adviceProofFold_single _ _ hs hfold

theorem phaseFold_single (g1 : G1Codec G₁) (vk : VerifyingKey (Fr p) G₁)
    (phases : List Phase) {seed out : List (List (Nat × G₁)) × List (Nat × Fr p)}
    (hs : seed.1.length = 1)
    (h : (phases.foldlM (fun st ph => phaseStep g1 vk 1 ph st) seed).run t = .ok (out, t')) :
    out.1.length = 1 := by
  induction phases generalizing seed t with
  | nil => rw [List.foldlM_nil] at h; cases h; exact hs
  | cons ph rest ih =>
    rw [List.foldlM_cons] at h
    obtain ⟨_, _, hstep, hrest⟩ := run_bind_ok h
    exact ih (phaseStep_single g1 vk ph hs hstep) hrest

set_option maxHeartbeats 1200000 in
theorem parseTrace_advice_single
    (g1 : G1Codec G₁) (vk : VerifyingKey (Fr p) G₁)
    (xc : G₁) (row : Array (Fr p)) {tr : VerifierTrace (Fr p) G₁}
    (h : (parseTrace g1 Features.solidity vk #[#[xc]] #[#[row]]).run t = .ok (tr, t')) :
    ∃ ac, tr.adviceCommitments = #[ac] := by
  unfold parseTrace at h
  rw [StateT_run_let] at h
  simp only [Features.solidity, ite_true] at h
  split at h
  · obtain ⟨_, _, hbad, _⟩ := run_bind_ok h
    exact absurd hbad (throw_run_ne _ _ _)
  split at h
  · obtain ⟨_, _, hbad, _⟩ := run_bind_ok h
    exact absurd hbad (throw_run_ne _ _ _)
  split at h
  · obtain ⟨_, _, hbad, _⟩ := run_bind_ok h
    exact absurd hbad (throw_run_ne _ _ _)
  obtain ⟨_, _, _, h1⟩ := run_bind_ok h
  obtain ⟨_, _, _, h2⟩ := run_bind_ok h1
  obtain ⟨_, _, _, h3⟩ := run_bind_ok h2
  obtain ⟨advPairs, _, hphase, h4⟩ := run_bind_ok h3
  obtain ⟨advice, _, hadv, h5⟩ := run_bind_ok h4
  obtain ⟨_, _, _, h6⟩ := run_bind_ok h5
  obtain ⟨_, _, _, h7⟩ := run_bind_ok h6
  obtain ⟨_, _, _, h8⟩ := run_bind_ok h7
  obtain ⟨_, _, _, h9⟩ := run_bind_ok h8
  obtain ⟨_, _, _, h10⟩ := run_bind_ok h9
  obtain ⟨_, _, _, h11⟩ := run_bind_ok h10
  obtain ⟨_, _, _, h12⟩ := run_bind_ok h11
  obtain ⟨_, _, _, h13⟩ := run_bind_ok h12
  obtain ⟨_, _, _, h14⟩ := run_bind_ok h13
  obtain ⟨_, _, _, h15⟩ := run_bind_ok h14
  cases h15
  have hp := phaseFold_single g1 vk vk.cs.phases (seed := ([[]], [])) rfl hphase
  have ha := foldlM_push_size advPairs.1 (fun row => StateT.lift
    (scatterIndexed vk.cs.numAdviceColumns row "proofs/src/plonk/verifier.rs:118"))
    #[] advice _ _ hadv
  exact Array.size_eq_one_iff.mp (by simpa [hp] using ha)

#assert_axioms parseTrace_advice_single [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.NativeSchedule
