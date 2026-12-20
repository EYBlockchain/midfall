import Midfall.Compiler.Backend.Alignment

/-!
Concrete public Poseidon test-SRS inputs. Load the exported binary as
a data literal. Proofs about the positive and changed calls refer to
this byte sequence and the same public scalar. No trace verdict is read.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM


local instance f1proofModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance f1proofModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace F1


set_option maxRecDepth 32768
set_option maxHeartbeats 950000

open Lean

local syntax "proofData%" : term
local elab_rules : term
  | `(proofData%) => do
    let ctx ← readThe Lean.Core.Context
    let some dir := (System.FilePath.mk ctx.fileName).parent | throwError "missing source directory"
    let raw ← IO.FS.readBinFile (dir / "../../../../fixtures/conformance/poseidon-testsrs/proof.bin")
    return toExpr (raw.data.toList.map UInt8.toNat)

def rawBytes : List UInt8 := (proofData% : List Nat).map Nat.toUInt8

def proof : Bytes := ⟨⟨rawBytes⟩⟩

def u : Array (Fr r) := #[0x5bc80c2903b88ec11dbfd6aea02fa8405d5e5a12dda02dd18e7d1a0e7ac8e43c]

/-- Replace the final opening point by the canonical identity encoding. -/
def invalid : Bytes := ⟨⟨rawBytes.take 2592 ++ (g1CodecC.toCompressed 1).data.toList⟩⟩

theorem sizes : proof.size = 2640 ∧ invalid.size = 2640 ∧ proof ≠ invalid := by
  have h : proof.data.toList[2592]? ≠ invalid.data.toList[2592]? := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,fun e => h (congrArg (fun b : Bytes => b.data.toList[2592]?) e)⟩

#assert_axioms sizes [propext, Classical.choice, Quot.sound] native []

end F1
end Midfall.CheckedGenerator.Backend
