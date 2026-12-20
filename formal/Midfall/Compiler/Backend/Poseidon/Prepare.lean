import Midfall.Compiler.Backend.Poseidon.Input
import Midfall.Compiler.Backend.Poseidon.Points
import Midfall.Compiler.WidenedWitness.PoseidonHash

/-!
Run the original native preparation with proven memoization of the
transcript hash and point decoder. Both replacements are extensionally
equal to the functions they replace on every possible input.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1preparedModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1preparedModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

def cached (b : Bytes) : List G₁z → Option G₁z
  | [] => g1CodecC.ofCompressed? b
  | p :: ps =>
    if b.data.toList = (g1CodecC.toCompressed p).data.toList then some p
    else cached b ps

theorem cached_eq (b : Bytes) (xs : List G₁z) : cached b xs = g1CodecC.ofCompressed? b := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    unfold cached
    split
    · rename_i h
      have hb : b = g1CodecC.toCompressed p := ByteArray.ext (Array.toList_inj.mp h)
      rw [hb]
      exact (compressed p).symm
    · exact ih

def decode (b : Bytes) := cached b (1 :: points)

theorem decode_eq : decode = g1CodecC.ofCompressed? := funext (fun b => cached_eq b _)

def env : VerifierEnv r G₁z G2fold G₁z :=
  { input.E with g1 := { g1CodecC with ofCompressed? := decode } }

theorem env_eq : env = input.E := by unfold env; rw [decode_eq]; rfl

def params : ParamsVerifierKZG G₁z G2fold := ParamsVerifierKZG.ofParams input.srs.g2 input.srs.sG2

abbrev Result := Except Fault (DualMSM (Fr r) G₁z G2fold G₁z × Transcript)

def prepared (p : Bytes) : Result :=
  (prepare (Gₜ := G₁z) env Features.solidity key [[1]] [[u.toList]]).run
    (Transcript.initWithHash hash p)

theorem evaluation (p : Bytes) : verifyShape params (prepared p) = request.verify p u := by
  unfold prepared
  rw [hash_eq,env_eq]
  exact (verifyNative_eq_verifyShape input.E Features.solidity params key u p).symm

#assert_axioms evaluation [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
