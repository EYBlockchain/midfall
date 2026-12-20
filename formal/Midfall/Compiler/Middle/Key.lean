import Midfall.Compiler.Middle.Packed

/-! Decode the complete key payload in the actual memory left by the
transcript. The same byte image fixes the domain, the G1 generator,
both G2 encodings and the two variable-size point tables. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Middle

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Direct (word heap)
open Opening (g1Stored g1Advice tailOf)
open Solidity (Bundle Stamped Protected viewOf Mode)
open Midfall.LoweringV3 (payloadWord PayloadAgrees)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
    {b : Bundle} {x : SnapXcript r G₁} {cd : Bytes} {ms : List (Msg FrR G₁)} {inst : Array FrR}
    {t₁ t₂ t₃ : Transcript}


open Opening (header fixedBase sigmaBase)
open Midfall.LoweringV3 (bytesAt_vkHeader)
open Vm.Execution (vkBase window_loaded)
open Solidity (copied copied_constant copied_bytes)

variable {s : EvmState}

theorem key_cell (R : Render r G₁ G₂ Gₜ)
    (hk : bytesAt s (pn R.plan.memory.vkMptr) R.plan.vk.len = R.plan.vk.bytes)
    (i : Nat) (hi : i < R.pv.vk.constants.length) :
    heap s (pn R.plan.memory.vkMptr + 32*i) = LoweringV3.payloadWord R.pv i := by
  have hb : 32*i+32 ≤ R.plan.vk.len := by
    change i < R.plan.vk.constants.length at hi
    unfold Halo2VerifyingKey.len
    omega
  have ha := window_loaded (l := R.plan) hk (32*i) hb
  have hc := window_loaded (l := R.plan) (s := copied R.pv s) (copied_bytes s R.pv) (32*i) hb
  exact ha.trans (hc.symm.trans (copied_constant s R.pv i hi))

theorem weight_header (R : Render r G₁ G₂ Gₜ)
    (hw : Weights.Checked R.vk R.plan R.pv R.consts)
    (hk : bytesAt s (pn R.plan.memory.vkMptr) R.plan.vk.len = R.plan.vk.bytes)
    (hl : 31 ≤ R.plan.vk.constants.length) :
    Weights.HeaderMemory R.vk (Weights.config R.plan R.pv) s := by
  change 31 ≤ R.pv.vk.constants.length at hl
  exact hw.header_memory (key_cell R hk 3 (by omega)) (key_cell R hk 4 (by omega))
    (key_cell R hk 6 (by omega))

structure KeyData (R : Render r G₁ G₂ Gₜ) (s : EvmState) : Prop where
  omega : heap s (header R.plan .omega) = frWord R.vk.domain.omega
  omegaInv : heap s (header R.plan .omegaInv) = frWord R.vk.domain.omegaInv
  base : bytesAt s (header R.plan .g1Base) 128 = R.E.g1.toEip P.g₁
  fixed : g1Stored R.E.g1 s (fixedBase R.plan) R.vk.fixedCommitments.toList
  sigma : g1Stored R.E.g1 s (sigmaBase R.plan R.vk.fixedCommitments.size)
    R.vk.permutation.commitments.toList
  g2 : bytesAt s (header R.plan .g2Base) 256 = R.encG2 P.g₂
  negSG2 : bytesAt s (header R.plan .negSG2Base) 256 = R.encG2 R.sG2gen⁻¹

theorem key_data (R : Render r G₁ G₂ Gₜ)
    (hp : LoweringV3.PayloadAgrees R)
    (hk : bytesAt s (pn R.plan.memory.vkMptr) R.plan.vk.len = R.plan.vk.bytes)
    (hl : 31 ≤ R.plan.vk.constants.length) : KeyData R s := by
  have hs (i n : Nat) (h : i+n ≤ 31) :=
    bytesAt_vkHeader s R.pv i n hk
      (by change 32*(i+n) ≤ R.plan.vk.len; unfold Halo2VerifyingKey.len; omega)
      (le_trans h hl)
  obtain ⟨hf,hsig⟩ := key_points (l := R.plan) (codec := R.E.g1) hk
    (fixed := R.vk.fixedCommitments) (sigma := R.vk.permutation.commitments)
    hp.fixedComms hp.permutationComms
  change 31 ≤ R.pv.vk.constants.length at hl
  exact ⟨(key_cell R hk 4 (by omega)).trans hp.omega,
    (key_cell R hk 5 (by omega)).trans hp.omegaInv,
    (hs 11 4 (by decide)).trans hp.g1Base,hf,hsig,
    (hs 15 8 (by decide)).trans hp.g2Base,
    (hs 23 8 (by decide)).trans hp.negSG2⟩

#assert_axioms key_cell [propext, Classical.choice, Quot.sound] native []
#assert_axioms weight_header [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_data [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Middle

