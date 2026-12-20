import Midfall.Compiler.Backend.BlockDigest
import Midfall.Compiler.Backend.ExampleDirect

/-!
The example's concrete verifying-key codehash, build identifier and
SRS fingerprint. The two generators produce the same key bytes for
this small gate. The verifier source files themselves are distinct.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance hashModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance hashModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example


theorem hashFn : Midfall.keccak256 = Digest.blockHash := funext Digest.blockHash_eq

def qEval : {z : Except Fault CertOut // Midfall.Generator.Certified.generate input = z} :=
  ⟨_,by
    delta Midfall.Generator.Certified.generate generateAll generateVerifierFromPlan
      expectedVkCodehashOf buildIdOf srsFingerprint
    rw [← input_eq,hashFn]⟩

def dEval : {z : Except Fault Direct.Product // Direct.generate input = z} :=
  ⟨_,by
    delta Direct.generate generateVerifierFromPlan expectedVkCodehashOf buildIdOf srsFingerprint
    rw [← input_eq,hashFn]⟩

def keyHash : Word256 := 0xd527bfb2af57fac0105db255692afd9cc19639523637f2ccb41148c436e6985a
def buildId : Word256 := 0x41473c35ac2e9e54e22e88708f47e8457faeda74e86d3057b8fbcad5becac930
def fingerprint : Word256 := 0xfa992437a96dfd964d8e2b9d65c50eee44592a71ba2a430c52e4235f1ec87f1e

def seals (o : CertOut) : Bool :=
  let m := o.out.model
  decide (Digest.blockHash o.out.plan.vk.runtimeBytes = keyHash) &&
  decide (m.expectedVkCodehash = some keyHash) && decide (m.buildId = buildId) &&
    decide (o.fingerprint = fingerprint)


structure Seals (o : CertOut) : Prop where
  runtime : keccak256 o.out.plan.vk.runtimeBytes = keyHash
  key : o.out.model.expectedVkCodehash = some keyHash
  id : o.out.model.buildId = buildId
  srs : o.fingerprint = fingerprint

theorem seals_ok (o : CertOut) (h : seals o = true) : Seals o := by
  simp only [seals,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨runtime,key⟩,id⟩,srs⟩ := h
  exact ⟨(Digest.blockHash_eq _).trans runtime,key,id,srs⟩

set_option maxRecDepth 8192 in
private theorem qPins :
    (match qEval.val with | .ok o => seals o | _ => false) = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem dPins :
    (match dEval.val with | .ok d => seals d.result | _ => false) = true := by
  decide +kernel

theorem qSeals {q : CertOut} (hq : Generates input q) : Seals q := by
  have h := qPins
  unfold Generates at hq
  rw [← qEval.property,hq] at h
  exact seals_ok _ h

theorem dSeals {d : Direct.Product} (hd : Direct.generate input = .ok d) : Seals d.result := by
  have h := dPins
  rw [← dEval.property,hd] at h
  exact seals_ok _ h


set_option maxRecDepth 8192 in
theorem same_image {q : CertOut} {d : Direct.Product}
    (hq : Generates input q) (hd : Direct.generate input = .ok d) :
    q.out.plan.vk.runtimeBytes = d.result.out.plan.vk.runtimeBytes := by
  have h : (match qEval.val,dEval.val with
    | .ok a, .ok b => decide (a.out.plan.vk.runtimeBytes.data.toList =
        b.result.out.plan.vk.runtimeBytes.data.toList)
    | _,_ => false) = true := by decide +kernel
  unfold Generates at hq
  rw [← qEval.property,← dEval.property,hq,hd] at h
  exact ByteArray.ext (Array.toList_inj.mp (of_decide_eq_true h))

#assert_axioms same_image [propext, Classical.choice, Quot.sound] native []
#assert_axioms qSeals [propext, Classical.choice, Quot.sound] native []
#assert_axioms dSeals [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
