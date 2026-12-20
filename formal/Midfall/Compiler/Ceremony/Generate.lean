import Midfall.Compiler.Ceremony.Key

/-! The public-byte specialization of both generator runs. Its equations
include failures. QVM retains its own reservation-count check and Direct
never relies on QVM generation. -/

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

open Midfall.Generator.QuotientFold Midfall.Generator.PlanNew

private def stamp (q : Input) (_ : ConstraintSystemMeta) := q.fingerprint

private theorem stamp_eq (hs : q.Represents s) (m : ConstraintSystemMeta) :
    q.stamp m = srsFingerprint (q.model s).codecs (buildInputsOf (q.model s) m) :=
  fingerprint_eq hs m

def vm (q : Input) : Except Fault CertOut := do
  let gi := q.context
  let m ← ConstraintSystemMeta.new Features.solidity q.key.cs gi.cfg.numCommittedInstances
  let vk ← q.vmKey m
  let fp ← q.stamp m
  let out ← generateAll Features.solidity gi.E.delta q.key gi.cfg vk (artifactInputsOf gi fp) gi.flags
  return ⟨fp,out⟩

theorem vm_eq (hτ : q.Attested) (hs : q.Represents s) :
    q.vm = Midfall.Generator.Certified.generate (q.model s) := by
  unfold vm
  simp only [vmKey_eq hτ hs,stamp_eq hs]
  rfl

def direct (q : Input) (typed : Bool := false) : Except Fault Direct.Product := do
  let gi := q.context
  if gi.flags.trace || gi.flags.externalQuotient then
    throw (.panic "Direct requires embedded non-tracing flags")
  let cs := q.key.cs
  let some gs := Direct.compileGates cs cs.gates.toList | throw (.panic "unsupported Direct gate")
  let m ← ConstraintSystemMeta.new Features.solidity cs gi.cfg.numCommittedInstances
  let vk ← q.directKey m (Direct.table gs)
  let fp ← q.stamp m
  let (out,b) ← Direct.plan gi.E.delta cs gi.cfg m vk gs typed
  let model ← generateVerifierFromPlan (fun _ _ => quotientComputationBlocksDefault)
    (artifactInputsOf gi fp) gi.flags out
  match Halo2Verifier.validateLayout model with
  | .ok () => return ⟨⟨fp,⟨out,quotientComputationBlocksDefault,model⟩⟩,b⟩
  | .error msg => throw (.panic ("Direct verifier layout failed " ++ msg))

theorem direct_eq (hτ : q.Attested) (hs : q.Represents s) (typed : Bool := false) :
    q.direct typed = Direct.generate (q.model s) typed := by
  unfold direct
  simp only [directKey_eq hτ hs,stamp_eq hs]
  rfl

def vmPayload (q : Input) : Option Halo2VerifyingKey :=
  (rawMetaOf q.context).bind fun m => (q.vmKey m).toOption

private theorem payload_formula {p : Nat} [Fact (Nat.Prime p)]
    {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ] [DecidableEq G₂]
    (gi : GenInput p G₁ G₂ Gₜ) :
    payloadOf gi = (rawMetaOf gi).bind fun m =>
      (generateVk Features.solidity
        (vkBuildEnvOf (frFieldCtx gi.E.delta) gi.vk.cs)
        gi.codecs (buildInputsOf gi m)).toOption := by
  unfold payloadOf rawMetaOf
  cases ConstraintSystemMeta.new Features.solidity gi.vk.cs gi.cfg.numCommittedInstances with
  | error e => rfl
  | ok m =>
    simp only [Option.bind]
    cases generateVk Features.solidity
      (vkBuildEnvOf (frFieldCtx gi.E.delta) gi.vk.cs)
      gi.codecs (buildInputsOf gi m) <;> rfl

theorem vmPayload_eq (hτ : q.Attested) (hs : q.Represents s) :
    q.vmPayload = payloadOf (q.model s) := by
  refine Eq.trans ?_ (payload_formula (q.model s)).symm
  unfold vmPayload
  simp only [vmKey_eq hτ hs]
  rfl

def vmCounts (q : Input) : Bool :=
  decide (q.instances < 2^32) &&
    (match q.vmPayload with | some p => decide (p.len < 2^200) | none => true) &&
    (match rawMetaOf q.context with | some m => metaCountsBoundB m | none => true)

theorem vmCounts_eq (hτ : q.Attested) (hs : q.Represents s) :
    q.vmCounts = countBoundB (q.model s) := by
  unfold vmCounts
  rw [vmPayload_eq hτ hs]
  rfl

end Input

#assert_axioms Input.vm_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.direct_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.vmCounts_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

