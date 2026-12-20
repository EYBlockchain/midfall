import Midfall.Compiler.SourceLink
import Midfall.LoweringV3.PrefixV3

/-! The shared constants have the same data-level meaning in both
modes. The Direct suffix is derived from its checked address plan. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Lowering.GenAst
open Source (Body Table Verifier bindVk)
open Midfall.LoweringV3 (PfxFacts)

def directTable (l : Direct.Layout) : Table :=
  [("Q_MAIN_ACC", l.state), ("Q_R_MPTR", l.prime), ("Y_POW_MPTR", l.power 0)] ++
    (List.range l.count).map (fun i => (s!"YP_{i}", l.power i)) ++
    (List.range l.columns.length).map (fun i => (s!"Q_BUCKET_{i}", l.selector + 32*i))

deriving instance DecidableEq for VkHeaderTemplateSlots
deriving instance DecidableEq for Value

/-- Check the concrete address interpretation used by the emitted copy and header loads.
    The no-accumulator profile uses the same physical header in either quotient mode. -/
def KeyLayout (pv : PlanView) (m : Model) (n : Nat) : Prop :=
  m.vkHeader = vkHeaderTemplateSlotsDefault ∧ pv.numInstances = n ∧
  ptrValue pv.memory.vkMptr = Value.integer (ptrAddr pv.memory.vkMptr) ∧
  ptrAddr pv.memory.vkMptr + pv.vk.len < 2^256

instance (pv : PlanView) (m : Model) (n : Nat) : Decidable (KeyLayout pv m n) := by
  unfold KeyLayout
  infer_instance

def Parameters (pv : PlanView) (m : Model) (extra : Table) : Prop :=
  constTableOf m = LoweringV3.expectedConsts pv m ++ extra ∧
  m.abiSelectorBytes = 4 ∧ m.abiProofHeadOffset = 64 ∧ m.abiInstancesHeadCptr = 36 ∧
  m.expectedVkCodehash.isSome = true ∧ 128 ≤ ptrAddr pv.memory.g1IdentityMptr ∧
  128 ≤ pv.memory.transcriptMptr ∧ pv.memory.transcriptMptr < 2^256

instance (pv : PlanView) (m : Model) (extra : Table) : Decidable (Parameters pv m extra) := by
  unfold Parameters
  infer_instance

theorem Parameters.lookup {pv : PlanView} {m : Model} {extra : Table}
    (h : Parameters pv m extra) {x : String} {n : Nat}
    (hs : (LoweringV3.expectedConsts pv m).lookup x = some n) :
    (constTableOf m).lookup x = some n := by
  rw [h.1, List.lookup_append, hs]
  rfl

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {o : CertOut} {v : Verifier} {b : Body} {extra : Table}

theorem Parameters.entry (h : Parameters (renderOf gi o).pv o.out.model extra)
    (hc : Shared gi o) (hl : Source.Linked o b v) : PfxFacts (renderOf gi o) := by
  let R := renderOf gi o
  have hp := Midfall.LoweringV2.expectedConsts_lookups_prefix R.pv R.model
  have hm := LoweringV3.expectedConsts_lookups R.pv R.model
  obtain ⟨_, _, _, _, _, he, hq, _⟩ := hl.pinned
  exact {
    cNUM := h.lookup hp.1, cTRANSCRIPT := h.lookup hm.2.2, cFR := h.lookup hm.1
    cERRABI := h.lookup hp.2.1, cERRMEM := h.lookup hp.2.2
    mSEL := h.2.1, mHEAD := h.2.2.1, mINST := h.2.2.2.1
    fVK := Option.isNone_iff_eq_none.mp he, fQ := Option.isNone_iff_eq_none.mp hq
    lCptr := hc.wire.start, lEnd := hc.wire.finish, g1Floor := h.2.2.2.2.2.1
    modulus := hc.shape.modulus, cdBound := hc.wire.total }

#assert_axioms Parameters.lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Parameters.entry [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Solidity
