import Midfall.Compiler.Compact.Base
import Midfall.Compiler.Compact.Test
import Midfall.Compiler.ArithmeticPlan

/-! The same generator stages with a parameterized key and setup
fingerprint. The equations compare whole Except values, including errors.
Both modes preserve the real basis length in the build identifier. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compact

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified


open Midfall.Generator.QuotientFold Midfall.Generator.PlanNew Midfall.LoweringV2
variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {a : Sums G₁}

abbrev BaseBuilder := ConstraintSystemMeta → Except Fault Halo2VerifyingKey
abbrev StampBuilder := ConstraintSystemMeta → Except Fault H256

def directKey (base : BaseBuilder) (m : ConstraintSystemMeta) (tableWords : List VkTableWord) :
    Except Fault Halo2VerifyingKey := do
  let vk0 ← base m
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

def vmKey (gi : GenInput r G₁ G₂ Gₜ) (base : BaseBuilder) (m : ConstraintSystemMeta) :
    Except Fault Halo2VerifyingKey := do
  let vk ← base m
  let n := vk.constants.length
  let start : VkReservationState :=
    { vk, quotientConstWords := 0, quotientProgramWords := 0, build := none }
  let env := vkBuildEnvOf (frFieldCtx gi.E.delta) gi.vk.cs
  let i := buildInputsOf gi m
  let st ← (List.range 8).foldlM (reserveStep Features.solidity env i n) start
  generateVkFinalize Features.solidity env i n st

theorem directKey_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega)
    (m : ConstraintSystemMeta) (ws : List VkTableWord) :
    directKey (baseKey gi a) m ws = generateVkDirect gi.codecs (buildInputsOf gi m) ws := by
  unfold directKey
  rw [baseKey_eq h]
  rfl

theorem vmKey_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega)
    (m : ConstraintSystemMeta) :
    vmKey gi (baseKey gi a) m = generateVk Features.solidity
      (vkBuildEnvOf (frFieldCtx gi.E.delta) gi.vk.cs)
      gi.codecs (buildInputsOf gi m) := by
  unfold vmKey
  rw [baseKey_eq h]
  rfl

def buildVM (gi : GenInput r G₁ G₂ Gₜ) (base : BaseBuilder) (fingerprint : StampBuilder) :
    Except Fault CertOut := do
  let m ← ConstraintSystemMeta.new Features.solidity gi.vk.cs gi.cfg.numCommittedInstances
  let vk ← vmKey gi base m
  let fp ← fingerprint m
  let out ← generateAll Features.solidity gi.E.delta gi.vk gi.cfg vk (artifactInputsOf gi fp) gi.flags
  return ⟨fp,out⟩

def buildDirect (gi : GenInput r G₁ G₂ Gₜ) (base : BaseBuilder) (fingerprint : StampBuilder)
    (typed : Bool := false) : Except Fault Direct.Product := do
  if gi.flags.trace || gi.flags.externalQuotient then
    throw (.panic "Direct requires embedded non-tracing flags")
  let cs := gi.vk.cs
  let some gs := Direct.compileGates cs cs.gates.toList | throw (.panic "unsupported Direct gate")
  let m ← ConstraintSystemMeta.new Features.solidity cs gi.cfg.numCommittedInstances
  let vk ← directKey base m (Direct.table gs)
  let fp ← fingerprint m
  let (out,b) ← Direct.plan gi.E.delta cs gi.cfg m vk gs typed
  let model ← generateVerifierFromPlan (fun _ _ => quotientComputationBlocksDefault)
    (artifactInputsOf gi fp) gi.flags out
  match Halo2Verifier.validateLayout model with
  | .ok () => return ⟨⟨fp,⟨out,quotientComputationBlocksDefault,model⟩⟩,b⟩
  | .error msg => throw (.panic ("Direct verifier layout failed " ++ msg))

def vm (gi : GenInput r G₁ G₂ Gₜ) (a : Sums G₁) :=
  buildVM gi (baseKey gi a) (stamp gi a)

def arithmetic (gi : GenInput r G₁ G₂ Gₜ) (a : Sums G₁) :=
  Arithmetic.buildVM gi (baseKey gi a) (stamp gi a)

theorem arithmetic_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega) :
    arithmetic gi a = Arithmetic.generate gi := by
  unfold arithmetic Arithmetic.generate
  rw [funext (baseKey_eq h),funext (stamp_eq h)]

def direct (gi : GenInput r G₁ G₂ Gₜ) (a : Sums G₁) (typed : Bool := false) :=
  buildDirect gi (baseKey gi a) (stamp gi a) typed

theorem vm_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega) :
    vm gi a = Generator.Certified.generate gi := by
  unfold vm buildVM
  simp only [vmKey_eq h,stamp_eq h]
  rfl

theorem direct_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega) (typed : Bool := false) :
    direct gi a typed = Direct.generate gi typed := by
  unfold direct buildDirect
  simp only [directKey_eq h,stamp_eq h]
  rfl

theorem test_vm (gi : GenInput r G₁ G₂ Gₜ) :
    vm (testInput gi) (testSums P.g₁) = Generator.Certified.generate (testInput gi) :=
  vm_eq (test_input_matches gi)

theorem test_direct (gi : GenInput r G₁ G₂ Gₜ) :
    direct (testInput gi) (testSums P.g₁) = Direct.generate (testInput gi) :=
  direct_eq (test_input_matches gi)

#assert_axioms directKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms vmKey_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms arithmetic_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms vm_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_vm [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_direct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compact
