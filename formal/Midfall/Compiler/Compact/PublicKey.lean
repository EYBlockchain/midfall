import Midfall.Compiler.Compact.Public
import Midfall.Compiler.Compact.Generate

/-! An attested public generator for both quotient modes. The prefix
still checks the actual G1 base sum. The fingerprint retains the full
basis length. Its two G2 encodings come directly from the public point. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compact

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2
open Midfall.CheckedGenerator.Release

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Public

variable {q : Public} {a : Sums G₁z} {s : G2fold}

def keyBody (q : Public) (m : ConstraintSystemMeta) (pre : Preamble) :
    Except Fault Halo2VerifyingKey := do
  let (g1Words, g2Words, negSG2Words) ← q.ceremony.encodings
  let constants ← generateBaseVkHeader (buildInputsOf q.context m) pre g1Words g2Words negSG2Words
  let fixedComms ← q.key.fixedCommitments.toList.mapM fun g =>
    g1ToU256s (Pinned.codecs.g1Repr g) >>= vkG1WordsOf
  let permutationComms ← q.key.permutation.commitments.toList.mapM fun g =>
    g1ToU256s (Pinned.codecs.g1Repr g) >>= vkG1WordsOf
  let constructorPayloadLen :=
    constants.length * Generator.wordBytes + (fixedComms.length + permutationComms.length) * Generator.g1Bytes
  let constructorMemory :=
    VkConstructorMemoryLayout.new (constructorPayloadLen + vkRuntimePrefixLen)
  unwrapAt "proofs/solidity-verifier/src/lowering/vk.rs:286" (constructorMemory.validate)
  let vkBase : Halo2VerifyingKey :=
    { constructorPayloadMptr := constructorMemory.payloadMptr
      constants := constants
      fixedComms := fixedComms
      permutationComms := permutationComms
      quotientConstOffsetWords := none
      quotientConstWords := 0
      quotientProgramOffsetWords := none
      quotientProgramWords := 0
      quotientConstLabels := []
      quotientConstHeaders := [] }
  Except.ok vkBase

theorem keyBody_eq (hτ : q.Attested) (hs : q.Represents s)
    (m : ConstraintSystemMeta) (pre : Preamble) :
    q.keyBody m pre = generateBaseVkBody (p := r) (P := pairingC)
      (q.model s).codecs (buildInputsOf (q.model s) m) pre := by
  unfold keyBody
  rw [Ceremony.Input.encodings_eq hτ hs m]
  rfl

def baseKey (q : Public) (a : Sums G₁z) (m : ConstraintSystemMeta) :
    Except Fault Halo2VerifyingKey := do
  let pre ← generateBaseVkPrefix (P := pairingC) (single (buildInputsOf q.context m) a.baseSum)
  q.keyBody m pre

theorem baseKey_eq (h : q.Matches a) (hτ : q.Attested) (hs : q.Represents s)
    (m : ConstraintSystemMeta) :
    q.baseKey a m = Compact.baseKey (q.model s) a m := by
  rw [Compact.baseKey_eq (gi := q.model s) h,baseKey]
  erw [Compact.prefix_eq (a := a) (gi := q.context) h m]
  simp only [keyBody_eq hτ hs]
  rfl

def stamp (q : Public) (a : Sums G₁z) (_ : ConstraintSystemMeta) :
    Except Fault Word256 := do
  return keccak256 (← q.ceremony.fingerprintPreimage a.tauSum)

theorem stamp_eq (hs : q.Represents s) (a : Sums G₁z) (m : ConstraintSystemMeta) :
    q.stamp a m = Compact.stamp (q.model s) a m := by
  rw [stamp,Ceremony.Input.fingerprintPreimage_eq hs m]
  rfl

def vm (q : Public) (a : Sums G₁z) := buildVM q.context (q.baseKey a) (q.stamp a)

def arithmetic (q : Public) (a : Sums G₁z) := Arithmetic.buildVM q.context (q.baseKey a) (q.stamp a)

theorem arithmetic_eq (h : q.Matches a) (hτ : q.Attested) (hs : q.Represents s) :
    q.arithmetic a = Arithmetic.generate (q.model s) := by
  rw [← Compact.arithmetic_eq (gi := q.model s) h,arithmetic,funext (baseKey_eq h hτ hs),
    funext (stamp_eq hs a)]
  rfl

def direct (q : Public) (a : Sums G₁z) (typed : Bool := false) :=
  buildDirect q.context (q.baseKey a) (q.stamp a) typed

theorem vm_eq (h : q.Matches a) (hτ : q.Attested) (hs : q.Represents s) :
    q.vm a = Generator.Certified.generate (q.model s) := by
  rw [← Compact.vm_eq (gi := q.model s) h,vm,funext (baseKey_eq h hτ hs),
    funext (stamp_eq hs a)]
  rfl

theorem direct_eq (h : q.Matches a) (hτ : q.Attested) (hs : q.Represents s) (typed : Bool := false) :
    q.direct a typed = Direct.generate (q.model s) typed := by
  rw [← Compact.direct_eq (gi := q.model s) h typed,direct,funext (baseKey_eq h hτ hs),
    funext (stamp_eq hs a)]
  rfl

end Public

#assert_axioms Public.keyBody_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.baseKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.stamp_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.arithmetic_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.vm_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Public.direct_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compact
