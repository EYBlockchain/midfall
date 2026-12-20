import Midfall.Compiler.Opening.Interface

/-! Relate the strict calldata predicate to the byte-level Lean verifier
on the native wire encoding. Equality includes the concrete error in
every rejected case. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compare

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Lowering.Stage
open YulSemantics.EVM
open Solidity (Bundle Stamped Protected viewOf Mode At Exact Rejects scope)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
variable {gi : GenInput r G₁ G₂ Gₜ} {R : Render r G₁ G₂ Gₜ} {m : Mode}
    {b : Bundle} {x : SnapXcript r G₁} {cd : Bytes} {ms : List (Msg FrR G₁)} {inst : Array FrR}
    {t₁ t₂ t₃ : Transcript}


variable {iw : Array Word256} {d : DualMSM FrR G₁ G₂ Gₜ} {qs : Array (VerifierQuery FrR G₁)}
    {e : Fault} {es : Direct.Terms r}


open Midfall.LoweringV3.TranscriptRows (wireMsgs wireMsgs_eq_fold)

abbrev verify (R : Render r G₁ G₂ Gₜ) (inst : Array FrR) (ms : List (Msg FrR G₁)) :=
  verifyNative (P := P) R.E Features.solidity R.params R.vk inst (wireMsgs R.E ms)

theorem messages_eq (R : Render r G₁ G₂ Gₜ) (inst : Array FrR) (ms : List (Msg FrR G₁)) :
    verifyMsgs (P := P) R.E keccak256 Features.solidity R.params R.vk inst ms =
      verify R inst ms := by
  rw [verify,verifyMsgs_eq_verifyShape,verifyNative_eq_verifyShape,wireMsgs_eq_fold]
  rfl

theorem decoded_iff (hd : Decoded R cd ms iw inst) :
    LeanAccepts R keccak256 cd ↔ verify R inst ms = .ok () := by
  rw [← messages_eq]
  constructor
  · rintro ⟨ms',iw',inst',ha,hi,hv⟩
    cases Option.some.inj (ha.symm.trans hd.1)
    cases Option.some.inj (hi.symm.trans hd.2)
    exact hv
  · exact fun hv => ⟨_,_,_,hd.1,hd.2,hv⟩

abbrev start (R : Render r G₁ G₂ Gₜ) (inst : Array FrR) (ms : List (Msg FrR G₁)) :=
  (Verifier.prepare R.E.g1 R.E.delta Features.solidity
    (Pcs.kzg (P := P) R.E.g1 R.E.field Features.solidity R.E.fewerPointSetsRuntime)
    R.vk #[#[1]] #[#[inst]]).run (transcriptOf R.E keccak256 ms)

theorem verify_eq (R : Render r G₁ G₂ Gₜ) (inst : Array FrR) (ms : List (Msg FrR G₁)) :
    verify R inst ms = verifyShape R.params (start R inst ms) := by
  rw [← messages_eq,verifyMsgs_eq_verifyShape,prepare,LoweringV3.prepareWith_eq_verifierPrepare]
  simp only [List.map_cons,List.map_nil,Array.toArray_toList]
  rfl

#assert_axioms messages_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms decoded_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms verify_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compare

