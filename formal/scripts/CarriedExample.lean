import Midfall.Compiler.CarriedExample.Calls

/-!
Run the inline witnesses and write the unpinned evaluator with

    lake env lean --run scripts/CarriedExample.lean DEST

Compile DEST/external/Halo2QuotientEvaluator.sol. Pass the raw, deployed
runtime byte string as the second argument to issue the pinned triple.

    lake env lean --run scripts/CarriedExample.lean DEST RUNTIME.bin

The public test SRS uses τ = 1 and must never be deployed.
-/
set_option autoImplicit false

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance carriedG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance carriedG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.CheckedGenerator.CarriedExample

private def require' (ok : Bool) (msg : String) : IO Unit :=
  unless ok do throw (IO.userError msg)

private def evaluator : IO Bytes := do
  -- The generator requires a pin. Only the evaluator with both pin fields
  -- removed is retained, and the pinned build checks byte equality again.
  let gi := input (.external (1,1))
  let .ok o := Generator.Certified.generate gi | throw (IO.userError "External lowering failed")
  let some src := Evaluator.render (Decider.unpinned o)
    | throw (IO.userError "Evaluator rendering failed")
  return src

private def writeCase (path : System.FilePath) (name : String) (target : Decider.Target)
    (src : Bytes) : IO (Bytes × Bytes) := do
  let gi := input target
  let some job := Decider.generate 20000 gi target
    | throw (IO.userError s!"{name} failed certified generation")
  let f := job.files
  if target.mode == Solidity.Mode.qvm then
    require' (job.out.out.plan.vk.quotientProgramWords > 0) "Expected a nonempty VM program"
  if target == compact then
    let some source := String.fromUTF8? f.verifier | throw (IO.userError "Expected UTF-8")
    require' (source.contains ":= qc_conv(") "Compact convolution missing"
  require' (f.evaluator == target.pin.map (fun _ => src)) "Evaluator source changed"
  let .ok good := job.encode gi proof (instances true)
    | throw (IO.userError s!"{name} positive calldata failed")
  let .ok bad := job.encode gi proof (instances false)
    | throw (IO.userError s!"{name} negative calldata failed")
  require' (good.size == 1316 && bad.size == 1316 && good != bad) "Unexpected calldata"
  require' (good == calldata true && bad == calldata false) "Mismatch against proved calldata"
  let dest := path / name
  IO.FS.createDirAll dest
  IO.FS.writeBinFile (dest / "Halo2Verifier.sol") f.verifier
  IO.FS.writeBinFile (dest / "Halo2VerifyingKey.sol") f.key
  if let some code := f.evaluator then
    IO.FS.writeBinFile (dest / "Halo2QuotientEvaluator.sol") code
  IO.FS.writeBinFile (dest / "good.bin") good
  IO.FS.writeBinFile (dest / "bad.bin") bad
  IO.println s!"{name} verified {f.verifier.size} source bytes and {f.key.size} key bytes"
  return (good,bad)

def main (args : List String) : IO Unit := do
  let dest :: tail := args | throw (IO.userError "Expected DEST [RUNTIME.bin]")
  let path := System.FilePath.mk dest
  IO.FS.createDirAll path
  let src ← evaluator
  let targets ← match tail with
    | [] => do
      IO.FS.createDirAll (path / "external")
      IO.FS.writeBinFile (path / "external" / "Halo2QuotientEvaluator.sol") src
      IO.println s!"Wrote {src.size} bytes of unpinned evaluator source"
      pure []
    | [file] => do
      let runtime ← IO.FS.readBinFile file
      require' (runtime.size > 0) "Empty evaluator runtime"
      pure [("external", Decider.Target.external (runtime.size,keccak256 runtime))]
    | _ => throw (IO.userError "Expected DEST [RUNTIME.bin]")
  let gi := input .qvm
  for b in [true,false] do
    let .ok d := Decider.prepareProof gi proof (instances b)
      | throw (IO.userError "Outer preparation failed")
    let params := Decider.parameters gi
    require' (d.check params) "Outer proof failed"
    require' ((points b).check params #[] == b) "Unexpected carried check"
    require' ((Decider.verify gi proof (instances b)).isOk == b) "Unexpected batched check"
  IO.FS.writeBinFile (path / "proof.bin") proof
  let calls ← writeCase path "qvm" .qvm src
  for (name,t) in [("direct", Decider.Target.direct),("optimized",compact)] ++ targets do
    let generated ← writeCase path name t src
    require' (generated == calls) s!"{name} calldata disagreement"
  IO.println s!"Matched {calls.1.size}-byte accepting and {calls.2.size}-byte rejecting calls"

