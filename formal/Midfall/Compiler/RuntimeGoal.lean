import Midfall.Compiler.Transport

/-!
An executable project can supply a concrete fork, world, linked codes and call
context to define a Target. This module only states the proof obligations at
that boundary and proves their consequences. It does not implement the EVM.
A release must derive the obligations for every permitted deployed world.
-/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Runtime

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Assumptions
open Midfall.LoweringV2 Midfall.LoweringV3

inductive Status where
  | success | reverted | exceptional

/-- Project from actual EVM exits and compare to the call's initial world. -/
structure Observation where
  status : Status
  returnedBytes : Bytes
  worldUnchanged : Bool
  noLogs : Bool

def Yes (o : Observation) : Prop :=
  o.status = .success ∧ o.returnedBytes = natToBytesBE 1 32 ∧
  o.worldUnchanged = true ∧ o.noLogs = true

def No (o : Observation) : Prop :=
  (o.status = .reverted ∨ o.status = .exceptional) ∧
  o.worldUnchanged = true ∧ o.noLogs = true

/-- The fixed context already includes zero value and a non-delegated call.
    Only the verifier selector is compared to proof acceptance. -/
def Method (cd : Bytes) : Prop :=
  bytesTake cd 0 4 = some fnSigVerifyProof ∧ cd.size < 2 ^ 36

/-- Supply the real PC-0 semantics. Nothing here depends on the Lean verifier. -/
structure Target where
  run : Bytes → Nat → Observation → Prop
  admissible : Bytes → Nat → Prop
  bound : Bytes → Nat

def Funded (t : Target) (cd : Bytes) (g : Nat) : Prop :=
  t.admissible cd g ∧ t.bound cd ≤ g

def FundedYes (t : Target) (cd : Bytes) : Prop :=
  Method cd ∧ (∃ g o, Funded t cd g ∧ t.run cd g o) ∧
    ∀ g o, Funded t cd g → t.run cd g o → Yes o

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

variable (R : Render p G₁ G₂ Gₜ) (t : Target)

/-- These are goals of the backend proof, never fields a certificate producer
    can fill by asserting booleans. Safety holds even when gas is insufficient. -/
structure Obligations : Prop where
  total : ∀ cd g, Method cd → t.admissible cd g → ∃! o, t.run cd g o
  affordable : ∀ cd, Method cd →
    cd.size = R.plan.proofLayout.proofEnd + 32 + 32 * R.cfg.numInstances →
    ∃ g, Funded t cd g
  safe : ∀ cd g o, Method cd → t.run cd g o →
    (Yes o ∧ LeanAccepts R keccak256 cd) ∨ No o
  complete : ∀ cd g o, Method cd → LeanAccepts R keccak256 cd →
    Funded t cd g → t.run cd g o → Yes o

/-- All successful executions, including ones below the cost bound. -/
theorem success_implies_acceptance (h : Obligations R t) {cd : Bytes} {g : Nat}
    {o : Observation} (hm : Method cd) (hr : t.run cd g o) (ok : o.status = .success) :
    Yes o ∧ LeanAccepts R keccak256 cd := by
  rcases h.safe cd g o hm hr with good | bad
  · exact good
  · have impossible := bad.1
    simp [ok] at impossible

private theorem length_of_acceptance {cd : Bytes} (ha : LeanAccepts R keccak256 cd) :
    cd.size = R.plan.proofLayout.proofEnd + 32 + 32 * R.cfg.numInstances := by
  obtain ⟨ms, ws, _, hd, _, _⟩ := ha
  exact cdSize_of_decodes (p := p) R.plan.proofLayout R.cfg.numInstances R.E.g1 cd ms ws hd

theorem raw_funded_iff (h : Obligations R t) {cd : Bytes} (hm : Method cd) :
    FundedYes t cd ↔ LeanAccepts R keccak256 cd := by
  constructor
  · rintro ⟨_, ⟨g, o, hf, hr⟩, hall⟩
    exact (success_implies_acceptance R t h hm hr (hall g o hf hr).1).2
  · intro ha
    obtain ⟨g, hf⟩ := h.affordable cd hm (length_of_acceptance R ha)
    obtain ⟨o, hr, _⟩ := h.total cd g hm hf.1
    exact ⟨hm, ⟨g, o, hf, hr⟩, fun g o => h.complete cd g o hm ha⟩

/-- Even a successful underfunded call supplied directly by a caller must
    witness an accepted native proof, with precisely those calldata bytes. -/
theorem success_has_native_preimage (h : Obligations R t) (hf : WireFacts R)
    (hc : Midfall.LoweringV3.G1CodecLawsV3 R.E.g1) {cd : Bytes} {g : Nat}
    {o : Observation} (hm : Method cd) (hr : t.run cd g o) (ok : o.status = .success) :
    Yes o ∧ ∃ π u, u.size = R.cfg.numInstances ∧
      calldataOfV3 R π u = .ok cd ∧ nativeOK R π u := by
  obtain ⟨yes, ha⟩ := success_implies_acceptance R t h hm hr ok
  exact ⟨yes, (raw_iff_exists_native R hf hc cd).mp ha⟩

/-- No extra premise about the selector is needed on accepted encoded inputs. -/
theorem native_funded_iff (h : Obligations R t) (hf : WireFacts R)
    (hc : G1CodecLaws R.E.g1) (cover : AcceptedWire R)
    (size : R.plan.proofLayout.proofEnd + 32 + 32 * R.cfg.numInstances < 2 ^ 36)
    (π : Bytes) (u : Array (Fr p)) (hn : u.size = R.cfg.numInstances) :
    nativeOK R π u ↔ ∃ cd, calldataOfV3 R π u = .ok cd ∧ FundedYes t cd := by
  have tr := (transport_iff_acceptedWire R hf hc).mpr cover
  rw [tr π u hn]
  constructor
  · rintro ⟨cd, he, ha⟩
    have hlen := length_of_acceptance R ha
    have hm : Method cd := by
      refine ⟨?_, hlen ▸ size⟩
      obtain ⟨_, _, hcd⟩ := (encoded_iff_wire R hn).mp he
      rw [hcd]
      unfold Midfall.Lowering.calldataOf Midfall.Lowering.encodeCalldataRaw
        Midfall.Generator.encodeCalldata
      simp only [bytesFromNats, bytesToNats, fnSigVerifyProof, bytesTake]
      rfl
    exact ⟨cd, he, (raw_funded_iff R t h hm).mpr ha⟩
  · rintro ⟨cd, he, yes⟩
    exact ⟨cd, he, (raw_funded_iff R t h yes.1).mp yes⟩

/-- The two contracts need neither the same code nor the same gas bound. -/
theorem two_modes (S : Render p G₁ G₂ Gₜ) (other : Target)
    (hi : SameInterface R S) (vm : Obligations R t) (direct : Obligations S other) :
    (∀ π u, calldataOfV3 R π u = calldataOfV3 S π u) ∧
    (∀ cd, Method cd → (FundedYes t cd ↔ FundedYes other cd)) := by
  obtain ⟨enc, accept⟩ := same_calls R hi
  exact ⟨enc, fun cd hm => (raw_funded_iff R t vm hm).trans
    ((accept cd).trans (raw_funded_iff S other direct hm).symm)⟩

#assert_axioms success_implies_acceptance [propext, Classical.choice, Quot.sound] native []
#assert_axioms success_has_native_preimage [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_funded_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms native_funded_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms two_modes [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Runtime
