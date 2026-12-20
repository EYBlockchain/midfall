import Midfall.Compiler.Ceremony.Encoding

/-! Header and payload specialization. Only the source of the setup
encoding changes. Both branches reuse the generator's exact reservation
and layout checks, including the original error results. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Ceremony

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul (blsR)
open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.CheckedGenerator.Release

namespace Input

variable {q : Input} {s : G2fold}

open Midfall.Generator.PlanNew (frFieldCtx)

private abbrev Preamble := Word256 × Word256 × Word256 × Word256 × Word256

def keyBody (q : Input) (m : ConstraintSystemMeta) (pre : Preamble) :
    Except Fault Halo2VerifyingKey := do
  let (g1Words, g2Words, negSG2Words) ← q.encodings
  let constants ← generateBaseVkHeader (buildInputsOf q.context m) pre g1Words g2Words negSG2Words
  let fixedComms ← q.key.fixedCommitments.toList.mapM fun g =>
    g1ToU256s (Pinned.codecs.g1Repr g) >>= vkG1WordsOf
  let permutationComms ← q.key.permutation.commitments.toList.mapM fun g =>
    g1ToU256s (Pinned.codecs.g1Repr g) >>= vkG1WordsOf
  let constructorPayloadLen :=
    constants.length * wordBytes + (fixedComms.length + permutationComms.length) * g1Bytes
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
  rw [encodings_eq hτ hs m]
  rfl

def baseKey (q : Input) (m : ConstraintSystemMeta) : Except Fault Halo2VerifyingKey := do
  let pre ← generateBaseVkPrefix (p := r) (P := pairingC) (buildInputsOf q.context m)
  q.keyBody m pre

theorem baseKey_eq (hτ : q.Attested) (hs : q.Represents s) (m : ConstraintSystemMeta) :
    q.baseKey m = generateBaseVk (p := r) (P := pairingC)
      (q.model s).codecs (buildInputsOf (q.model s) m) := by
  unfold baseKey
  simp only [keyBody_eq hτ hs]
  rfl

def directKey (q : Input) (m : ConstraintSystemMeta) (tableWords : List VkTableWord) :
    Except Fault Halo2VerifyingKey := do
  let vk0 ← q.baseKey m
  let headerWords := vk0.constants.length
  let extended := vk0.constants ++ tableWords.map (fun w => ("quotient_const", w.value))
  let vk1 : Halo2VerifyingKey := { vk0 with constants := extended }
  let payloadLayout ← unwrapAt "proofs/solidity-verifier/src/lowering/vk.rs:323"
    (VkPayloadLayout.forVk headerWords tableWords.length 0
      vk1.fixedComms.length vk1.permutationComms.length)
  let qcOffset ← unwrapAt "proofs/solidity-verifier/src/lowering/vk.rs:327"
    (payloadLayout.wordOffset PayloadSectionKind.quotientConstants)
  let vk2 : Halo2VerifyingKey :=
    { vk1 with
      quotientConstOffsetWords := some qcOffset, quotientConstWords := tableWords.length }
  let qpOffset ← unwrapAt "proofs/solidity-verifier/src/lowering/vk.rs:333"
    (payloadLayout.wordOffset PayloadSectionKind.quotientProgram)
  let labels := tableWords.map (fun w => w.label)
  let headers := ((tableWords.zipIdx).filterMap fun (w, idx) =>
    if w.headers.isEmpty then none else some (idx, w.headers))
  let vk3 : Halo2VerifyingKey :=
    { vk2 with
      quotientProgramOffsetWords := some qpOffset, quotientProgramWords := 0,
      quotientConstLabels := labels, quotientConstHeaders := headers }
  unless (payloadLayout.totalBytes == vk3.len) do
    throw (Fault.panic "proofs/solidity-verifier/src/lowering/vk.rs:343")
  unwrapAt "proofs/solidity-verifier/src/lowering/vk.rs:349" (vk3.validatePayloadLayout)
  Except.ok vk3

theorem directKey_eq (hτ : q.Attested) (hs : q.Represents s)
    (m : ConstraintSystemMeta) (ws : List VkTableWord) :
    q.directKey m ws = generateVkDirect (p := r) (P := pairingC)
      (q.model s).codecs (buildInputsOf (q.model s) m) ws := by
  unfold directKey
  rw [baseKey_eq hτ hs]
  rfl

def vmKey (q : Input) (m : ConstraintSystemMeta) : Except Fault Halo2VerifyingKey := do
  let vk ← q.baseKey m
  let n := vk.constants.length
  let start : VkReservationState :=
    { vk, quotientConstWords := 0, quotientProgramWords := 0, build := none }
  let env := vkBuildEnvOf (frFieldCtx q.context.E.delta) q.key.cs
  let i := buildInputsOf q.context m
  let st ← (List.range 8).foldlM (reserveStep Features.solidity env i n) start
  generateVkFinalize Features.solidity env i n st

theorem vmKey_eq (hτ : q.Attested) (hs : q.Represents s) (m : ConstraintSystemMeta) :
    q.vmKey m = generateVk (p := r) (P := pairingC) Features.solidity
      (vkBuildEnvOf (frFieldCtx (q.model s).E.delta) (q.model s).vk.cs)
      (q.model s).codecs (buildInputsOf (q.model s) m) := by
  unfold vmKey
  rw [baseKey_eq hτ hs]
  rfl

end Input

#assert_axioms Input.baseKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.directKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.vmKey_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

