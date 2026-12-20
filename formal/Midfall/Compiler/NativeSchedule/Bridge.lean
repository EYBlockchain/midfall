import Midfall.Compiler.NativeSchedule.Run
import Midfall.Compiler.Transport

/-!
Wire coverage from the actual native reader. For either quotient implementation,
`check` plus key well-formedness proves the old `PrepareLogSlots` proposition.
The public transport theorem uses the common interface and codec laws.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.NativeSchedule

open Midfall Midfall.Halo2 Midfall.LoweringV3 Midfall.LoweringV2
open Midfall.Assumptions Midfall.Lowering
open Midfall.Generator (RepackedProofLayoutPlan)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

variable (R : Render p G₁ G₂ Gₜ)

set_option maxHeartbeats 1200000 in
theorem prepare_log_slots
    (h : check R.vk R.plan.proofLayout = true)
    (hwf : R.vk.WellFormed Features.solidity) : PrepareLogSlots R := by
  have counts := (check_iff _ _).mp h
  intro inst π d t hrun
  unfold Midfall.Halo2.prepare Midfall.Halo2.prepareWith Verifier.prepare at hrun
  obtain ⟨tr, t₁, hparse, hver⟩ := PresWidthSeq.run_bind_ok hrun
  have hp : (parseTrace R.E.g1 Features.solidity R.vk #[#[(1 : G₁)]] #[#[inst.toList.toArray]]).run
    (Transcript.initFromBytes π) = .ok (tr,t₁) := hparse
  obtain ⟨alg, t₂, qs, hread, hlin, hmulti⟩ := algebra_parts R.E.g1 R.E.delta
    (Pcs.kzg (G₂ := G₂) (Gₜ := Gₜ) R.E.g1 R.E.field Features.solidity
      R.E.fewerPointSetsRuntime) R.vk tr 1 inst.toList.toArray hver
  have hnodummy : ¬ (Features.solidity.outerFewerPointSets && R.E.fewerPointSetsRuntime) :=
    by simp [Features.solidity]
  obtain ⟨cm, ps, hc⟩ := multiPrepare_constructIntermediateSets_ok
    R.E.g1 R.E.field Features.solidity R.E.fewerPointSetsRuntime qs hnodummy hmulti
  have hps := (reachable_point_sets R.E.g1 R.E.delta R.vk 1 inst.toList.toArray
    counts.points hp hread hlin hc).2
  have wp := parseTrace_widths _ _ _ _ hp
  have wr := PresWidthSeq.readAlgebra_widths R.E.g1 Features.solidity R.vk
    tr.permutations tr.lookups tr.trashcans 1 1 #[#[inst.toList.toArray]] t₁ t₂ alg hread
  have wm := MultiPrepareBlockWidthAt_of_pointSets R.E.g1 R.E.field Features.solidity
    R.E.fewerPointSetsRuntime _ qs cm ps hnodummy hc hps t₂ t d hmulti
  have he := (readAlgebraEvalCount_parseTrace R.E.g1 R.vk hwf (1 : G₁) inst hp).trans counts.evals
  have hs := prepareSlots_of_counts R inst tr _ _ counts.commitments he rfl
  have hmap (l : List (Nat × Bytes)) :
      l.map (fun r => if r.1 = g1CompressedWidth then WireSlot.g1 else WireSlot.fr) =
        (l.map Prod.fst).map (fun w => if w = g1CompressedWidth then WireSlot.g1 else WireSlot.fr) := by
    rw [List.map_map]
    rfl
  have hi : (Transcript.initFromBytes π).log.toList.map Prod.fst = [] := rfl
  rw [hmap, wm, wr, wp, hi, List.nil_append, List.append_assoc]
  exact hs

theorem accepted_wire
    (h : check R.vk R.plan.proofLayout = true)
    (hwf : R.vk.WellFormed Features.solidity)
    (hc : R.E.g1.compressedRoundtrip) : AcceptedWire R := by
  apply acceptedWire_of_schedule R hc
  intro π u _ _
  exact readScheduleAgrees_of_prepareLogSlots R (prepare_log_slots R h hwf) u π

theorem transport
    (h : check R.vk R.plan.proofLayout = true)
    (hwf : R.vk.WellFormed Features.solidity)
    (hf : WireFacts R) (hc : G1CodecLaws R.E.g1) : Transport R :=
  (transport_iff_acceptedWire R hf hc).mpr (accepted_wire R h hwf hc.compressedRoundtrip)

#assert_axioms prepare_log_slots [propext, Classical.choice, Quot.sound] native []
#assert_axioms accepted_wire [propext, Classical.choice, Quot.sound] native []
#assert_axioms transport [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.NativeSchedule
