import Midfall.Compiler.NativeSchedule.Bridge
import Midfall.LoweringV3.Widening
import Midfall.Generator.Certified

/-! The accumulator-aware compressed-proof reference. -/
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


/-- Prepare the original compressed proof, refusing all trailing bytes. -/
def prepareProof (gi : GenInput r G₁ G₂ Gₜ) (π : Bytes) (u : Array (Fr r)) :
    Except Fault (DualMSM (Fr r) G₁ G₂ Gₜ) := do
  let (d,t) ← (prepare (Gₜ := Gₜ) gi.E Features.solidity gi.vk [[1]] [[u.toList]]).run
    (Transcript.initFromBytes π)
  t.assertEmpty
  return d

def parameters (gi : GenInput r G₁ G₂ Gₜ) : ParamsVerifierKZG G₁ G₂ :=
  ParamsVerifierKZG.ofParams gi.srs.g2 gi.srs.sG2

/-- Independent of any output layout, VK bytes, transcript trace, or code
path. The carried inputs are the canonical field representations of `u`. -/
def finalCheck (gi : GenInput r G₁ G₂ Gₜ) (iw : Array Word256)
    (d : DualMSM (Fr r) G₁ G₂ Gₜ) : Bool :=
  match gi.cfg.accumulator with
  | none => DualMSM.check d (parameters gi)
  | some enc =>
    match decodeAcc (p := r) (G₂ := G₂) (Gₜ := Gₜ) (toExec enc) gi.E.g1 #[] iw with
    | none => false
    | some a =>
      let (l,rhs) := a.fullyCollapse #[]
      let alpha := alphaOf (p := r) keccak256 (frWord gi.vk.transcriptRepr) gi.E.g1
        d.left.eval d.right.eval l rhs
      batchedCheck (parameters gi) alpha d a #[]

/-- The accumulator-aware native verifier. A batch is checked once. -/
def verify (gi : GenInput r G₁ G₂ Gₜ) (π : Bytes) (u : Array (Fr r)) : Except Fault Unit := do
  let d ← prepareProof gi π u
  unless finalCheck gi (u.map frWord) d do throw (Fault.error Error.opening)

abbrev Native (gi : GenInput r G₁ G₂ Gₜ) (π : Bytes) (u : Array (Fr r)) : Prop :=
  verify gi π u = .ok ()

theorem verify_ok :
    Native gi π u ↔ ∃ d, prepareProof gi π u = .ok d ∧ finalCheck gi (u.map frWord) d = true := by
  unfold Native verify
  cases h : prepareProof gi π u with
  | error e => simp [bind, Except.bind]
  | ok d =>
    cases h' : finalCheck gi (u.map frWord) d <;>
      simp [bind, Except.bind, h', pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem plain (h : gi.cfg.accumulator = none) :
    verify gi π u = verifyNative (Gₜ := Gₜ) gi.E Features.solidity (parameters gi) gi.vk u π := by
  unfold verify prepareProof verifyNative finalCheck
  rw [h]
  dsimp only []
  cases (prepare (Gₜ := Gₜ) gi.E Features.solidity gi.vk [[1]] [[u.toList]]).run
    (Transcript.initFromBytes π) with
  | error e => rfl
  | ok x =>
    obtain ⟨d,t⟩ := x
    cases h' : t.assertEmpty <;> simp only [bind, Except.bind, h', pure, Except.pure]

theorem agrees (gi : GenInput r G₁ G₂ Gₜ) (out : CertOut) (iw : Array Word256)
    (d : DualMSM (Fr r) G₁ G₂ Gₜ) :
    finalCheck gi iw d = accFinalCheck (renderOf gi out) keccak256 iw d := by
  unfold finalCheck accFinalCheck
  simp only [renderOf, vkDigestWordOf, parameters, accTable, accBases]
  cases gi.cfg.accumulator with
  | none => rfl
  | some enc =>
    dsimp only []
    cases decodeAcc (p := r) (G₂ := G₂) (Gₜ := Gₜ) (toExec enc) gi.E.g1 #[] iw <;> rfl

/-- Exhaustion and successful preparation suffice for a decodable
schedule. No hypothesis on the final pairing is used. -/
theorem prepared_decode (h : prepareProof gi π u = .ok d) :
    ∃ ms, decodeRust (Gₜ := Gₜ) gi.E Features.solidity gi.vk u π = some ms := by
  obtain ⟨⟨q,t⟩,hr,ht⟩ := except_bind_ok _ _ h
  obtain ⟨_,he,_⟩ := except_bind_ok _ _ ht
  have pos := ((assertEmpty_ok_iff t).mp he).symm
  have hd := presDecoded_prepare (p := r) gi.E Features.solidity gi.vk [[1]] [[u.toList]]
    (Transcript.initFromBytes π) t q (Transcript.LogDecoded.initFromBytes gi.E π) hr
  rw [decodeRust_eq_mapM (p := r) gi.E Features.solidity gi.vk u π q t hr pos]
  exact logDecoded_mapM_some gi.E t hd


#assert_axioms verify_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms plain [propext, Classical.choice, Quot.sound] native []
#assert_axioms agrees [propext, Classical.choice, Quot.sound] native []
#assert_axioms prepared_decode [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Decider
