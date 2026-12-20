import Midfall.Compiler.Backend.Poseidon.Scalar

/-!
Rewrite only the transcript transport in the existing native verifier.
The checked equalities quantify over arbitrary keys and parameters.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1evalModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1evalModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

namespace Fast

def parseDef : {f // @parseTrace = f} :=
  ⟨_,by
    delta parseTrace VerifyingKey.hashInto Trash.readCommitted
      Logup.CommittedMultiplicities.readCommitment Logup.readMultiplicities
      Permutation.readProductCommitments tmReadN tmRead tmCommon Transcript.common
    rw [readN_eq,read_eq,append_eq,scalar.property]⟩

def algebraDef : {f // @Verifier.readAlgebra = f} :=
  ⟨_,by
    delta Verifier.readAlgebra Verifier.readFixedEvals Permutation.Committed.evaluate
      Permutation.VerifyingKey.evaluate Logup.Committed.evaluate Trash.Committed.evaluate
      tmReadN tmRead
    rw [readN_eq,read_eq,scalar.property]⟩

def prepareDef : {f // @prepare = f} :=
  ⟨_,by
    delta prepare prepareWith Verifier.prepare Verifier.verifyAlgebraicConstraints Pcs.kzg
      multiPrepare MultiPrepare.addDummies phaseA phaseB phaseC tmRead
    rw [parseDef.property,algebraDef.property,read_eq,scalar.property]⟩

end Fast


def accelerated : {f // prepared = f} :=
  ⟨_,by delta prepared; rw [Fast.prepareDef.property,Fast.quick_eq]⟩

#assert_axioms accelerated [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
