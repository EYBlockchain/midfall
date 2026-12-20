import Midfall.Compiler.Decider.Balance
import Midfall.Compiler.Decider.Native

/-! Unconditional alignment of the two native MSMs throughout multi-open preparation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3 Midfall.LoweringW Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {R : Render r G₁ G₂ Gₜ}
  {π cd : Bytes} {u : Array (Fr r)} {d : DualMSM (Fr r) G₁ G₂ Gₜ}

open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)
variable {g : G1Codec G₁} {fc : FieldConsts (Fr r)} {feat : Features} {flag : Bool}
  {qs : Array (VerifierQuery (Fr r) G₁)} {t t' : Transcript}
  {a : MultiPrepare.PhaseA (Fr r) G₁} {b : MultiPrepare.PhaseB (Fr r) G₁}
  {z : MultiPrepare.PhaseC (Fr r) G₁ G₂ Gₜ}

namespace Balance

theorem first (h : (phaseA (P := P) g fc feat flag qs).run t = .ok (a,t')) :
    All a.qComs := by
  unfold phaseA at h
  dsimp only at h
  split at h
  all_goals
    obtain ⟨_,_,_,h⟩ := run_bind_ok h
    obtain ⟨_,_,_,h⟩ := run_bind_ok h
    obtain ⟨_,_,_,h⟩ := run_bind_ok h
    obtain ⟨⟨_,_⟩,_,_,h⟩ := run_bind_ok h
    obtain ⟨⟨_,_,_⟩,_,hc,h⟩ := run_bind_ok h
    cases h
    exact built (lift_run_ok_iff.mp hc).1

theorem last (ha : All a.qComs)
    (h : (phaseC (P := P) g fc feat a b).run t = .ok (z,t')) :
    Batch.Aligned z.dual := by
  unfold phaseC at h
  obtain ⟨_,_,_,h⟩ := run_bind_ok h
  obtain ⟨_,_,hc,h⟩ := run_bind_ok h
  obtain ⟨_,_,_,h⟩ := run_bind_ok h
  obtain ⟨_,_,_,h⟩ := run_bind_ok h
  cases h
  exact ⟨rfl, (final_com ha (lift_run_ok_iff.mp hc).1).add (n := _) (by rfl)⟩

theorem multi (h : (multiPrepare (P := P) g fc feat flag qs).run t = .ok (d,t')) :
    Batch.Aligned d := by
  unfold multiPrepare at h
  obtain ⟨a,_,ha,h⟩ := run_bind_ok h
  obtain ⟨b,_,_,h⟩ := run_bind_ok h
  obtain ⟨z,_,hz,h⟩ := run_bind_ok h
  cases h
  exact last (first ha) hz

theorem prepared {E : VerifierEnv r G₁ G₂ Gₜ} {vk : VerifyingKey (Fr r) G₁}
    (h : (prepare (P := P) E Features.solidity vk [[1]] [[u.toList]]).run t = .ok (d,t')) :
    Batch.Aligned d := by
  unfold Midfall.Halo2.prepare Midfall.Halo2.prepareWith Verifier.prepare at h
  obtain ⟨tr,t₁,_,hver⟩ := run_bind_ok h
  obtain ⟨_,_,_,_,_,hm⟩ := NativeSchedule.algebra_parts E.g1 E.delta
    (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) E.g1 E.field Features.solidity
      E.fewerPointSetsRuntime) vk tr 1 u.toList.toArray hver
  exact multi (g := E.g1) (fc := E.field) (feat := Features.solidity)
    (flag := E.fewerPointSetsRuntime) hm

end Balance

theorem aligned (h : prepareProof gi π u = .ok d) : Batch.Aligned d := by
  unfold prepareProof at h
  obtain ⟨⟨_,_⟩,hp,h⟩ := AlgebraWidths.except_bind_ok h
  obtain ⟨_,_,h⟩ := AlgebraWidths.except_bind_ok h
  cases h
  exact Balance.prepared hp

theorem prep_wf (R : Render r G₁ G₂ Gₜ) (H : Hash) : PrepWf R H := by
  intro inst ms d h
  unfold prepareMsgs at h
  obtain ⟨⟨_,_⟩,hp,h⟩ := AlgebraWidths.except_bind_ok h
  obtain ⟨_,_,h⟩ := AlgebraWidths.except_bind_ok h
  cases h
  exact Balance.prepared hp

theorem both_imply_batched {H : Hash} (h : RustAcceptsBoth R H cd) : LeanAcceptsAcc R H cd :=
  leanAcceptsAcc_of_rust R H cd (prep_wf R H) h

/-- For fixed native preparation and accumulator, if at least one equation is
false, at most one scalar makes the batched equation hold. No statistical
assumption on Keccak is involved. -/
theorem at_most_one {H : Hash} {a : KzgAcc (Fr r) G₁ G₂ Gₜ}
    {ms : List (Msg (Fr r) G₁)} {α β : Fr r}
    (hp : prepareMsgs (Gₜ := Gₜ) R.E H Features.solidity R.vk u ms = .ok d)
    (bad : d.check R.params = false ∨ a.check R.params accBases = false)
    (hα : batchedCheck R.params α d a accBases = true)
    (hβ : batchedCheck R.params β d a accBases = true) : α = β :=
  alpha_atMostOne R d a (prep_wf R H _ _ _ hp) bad α β hα hβ

#assert_axioms Balance.multi [propext, Classical.choice, Quot.sound] native []
#assert_axioms aligned [propext, Classical.choice, Quot.sound] native []
#assert_axioms prep_wf [propext, Classical.choice, Quot.sound] native []
#assert_axioms both_imply_batched [propext, Classical.choice, Quot.sound] native []
#assert_axioms at_most_one [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
