import Midfall.Compiler.Request.Hybrid
import Midfall.Compiler.Request.Regression
import Midfall.Compiler.Optimized.Regression
import Midfall.Instances.NativeReplay

/-!
Executable test, separate from the generic proofs. This uses only the public
test SRS from poseidon-testsrs. Never use the generated files for production.
The compiler checks the profile and payload for this input. The replay is an execution test.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Demo

open Midfall Midfall.Yul Midfall.Halo2 Midfall.Generator Midfall.Generator.Certified
open Midfall.Instances Midfall.Instances.NativeReplay Midfall.Assumptions

/-- Evaluate L_i(s) at the public test scalar. The exported s lies outside the domain. -/
private def testParams (d : EvaluationDomain (Fr blsR)) : ParamsKZG G₁z G2fold :=
  let coeff := (sTrapdoor ^ d.n - 1) * d.barycentricWeight
  let basis := (List.range d.n).map fun i =>
    let z := d.omega ^ i
    gsmul (coeff * z / (sTrapdoor - z)) g1zGen
  { gLagrange := basis, g2 := g2foldExp 1, sG2 := Multiplicative.ofAdd sTrapdoor }

private def request (vk : VerifyingKey (Fr blsR) G₁z) : Release.Pinned.Request :=
  let params := testParams vk.domain
  { key := vk, basis := params.gLagrange, sG2 := params.sG2, instances := 1 }

private def requireTest (ok : Bool) (what : String) : IO Unit := do
  unless ok do throw (IO.userError what)

-- The replay instance uses the equivalent blsR definition of the scalar modulus.
local instance : Module (ZMod r) (Additive G₁z) := inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) := inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

def run (dir : System.FilePath) : IO Unit := do
  let some vk := vkF1 | throw (IO.userError "test VK did not decode")
  let some inst := instancesArr[0]?.bind (·[0]?) | throw (IO.userError "missing instance column")
  let proof ← IO.FS.readBinFile "fixtures/conformance/poseidon-testsrs/proof.bin"
  requireTest (proof == proofBytes && proof.size == 2640 && inst.size == 1) "test input mismatch"
  requireTest (vk.domain.n == 64 && sTrapdoor ^ vk.domain.n != 1) "bad test domain or scalar"
  requireTest Request.Regression.check "malformed request regression"
  let raw := Request.encode (request vk)
  let some q := Request.decode raw | throw (IO.userError "request did not decode")
  requireTest (Request.encode q == raw) "request changed on decoding"
  requireTest (Request.decode (raw.push 0)).isNone "accepted trailing request byte"
  requireTest (Request.decode (raw.extract 0 (raw.size - 1))).isNone "accepted truncated request"
  requireTest (Request.decode (raw.set! Request.magic.size 2)).isNone "accepted wrong version"
  IO.println s!"Public test request roundtrip passed ({raw.size} bytes)."
  let gi := q.input
  requireTest (Release.admissible gi) "public profile refused the test key"
  let short := { gi with srs := { gi.srs with gLagrange := gi.srs.gLagrange.drop 1 } }
  requireTest (!Release.admissible short) "accepted a short setup basis"
  let some (qvm, directSource) := Release.compilePair 20000 gi
    | throw (IO.userError "checked Solidity generation refused")
  requireTest (Optimized.Regression.check directSource) "Direct optimizer regression"
  let some hybrid := Optimized.optimize 20000 gi {} directSource
    | throw (IO.userError "optimized verifier refused")
  requireTest (hybrid.files.1 != directSource.files.1 && hybrid.files.2 == directSource.files.2)
    "Poseidon Direct optimization should change only the verifier"
  let (vm, literal) := (qvm.bundle, directSource.bundle)
  let (.qvm out, .direct direct families) := (vm.base, literal.base)
    | throw (IO.userError "incorrect quotient modes")
  for bundle in [vm, literal] do
    let R := renderOf gi bundle.base.output
    let code := R.slice .transcriptParser
    let some ops := Parser.translate 20000 R.pv R.helpers code
      | throw (IO.userError "missing transcript translation")
    requireTest (ops.length == 213 && decide (ops = Parser.expected R.vk R.plan R.pv))
      "unexpected transcript memory schedule"
    requireTest (Parser.translate 1 R.pv R.helpers code).isNone "parser ignored fuel"
    requireTest (Parser.translate 20000 R.pv R.helpers code.dropLast).isNone
      "missing final scalar check accepted"
    requireTest (Parser.translate 20000 R.pv R.helpers.reverse code).isNone
      "unexpected transcript helper order accepted"
    requireTest (!(Opening.check R.vk bundle.base.output bundle.reads (R.slice .pcs).dropLast))
      "truncated opening computation accepted"
    IO.println s!"Release checks passed with {ops.length} transcript operations."
    requireTest (bundle.pieces.guards.length == 1) "expected one lookup denominator check"
    requireTest (!(bundle.agrees gi bundle.base.files.1)) "missing guard accepted"
    let some src := String.fromUTF8? bundle.files.1 | throw (IO.userError "invalid UTF-8")
    let changed := src.replace "if x_n_minus_1 {" "if 1 {"
    requireTest (changed != src && !(bundle.agrees gi changed.toUTF8)) "edited inversion accepted"
    requireTest (!(bundle.matchesStamp gi bundle.files.1)) "missing point checks accepted"
    let some src := String.fromUTF8? (bundle.stamped gi).1 | throw (IO.userError "invalid stamp")
    let changed := src.replace "raw_g1_cursor" "unbound_cursor"
    requireTest (changed != src && !(bundle.matchesStamp gi changed.toUTF8))
      "unexpected point checker syntax accepted"
    requireTest (NativeSchedule.check vk bundle.base.output.out.plan.proofLayout)
      "native opening schedule disagrees"
    IO.println s!"Lookup guards {bundle.pieces.guards.length}, input cells {bundle.reads.addresses.length}."
  requireTest (families.length == 3) "unexpected number of structured families"
  requireTest (!profileCheck { gi with flags := { gi.flags with trace := true } })
    "accepted a tracing configuration"
  requireTest (!profileCheck { gi with cfg := { gi.cfg with numCommittedInstances := 0 } })
    "accepted the wrong instance shape"
  requireTest (!metadataCheck { gi with frDelta := gi.frDelta ++ " " })
    "accepted a noncanonical field literal"
  requireTest (!keyCheck { vk with csDegree := vk.csDegree + 1 })
    "accepted an incorrect key degree"
  requireTest (!rootCheck (1 : Fr blsR) 6) "accepted a root of order one instead of 64"
  let plan := out.out.plan
  requireTest (Vm.validate vk plan) "gate vector, VM stream, fold or VK binding failed"
  let some q := plan.quotient | throw (IO.userError "missing QVM plan")
  let some rows := Direct.compileGates vk.cs vk.cs.gates.toList
    | throw (IO.userError "missing gate vector")
  let sp := q.plan.selectorFold
  let gap := { sp with gapsByIdentity := sp.gapsByIdentity.set 4 (some 2) }
  let wrongGap := { q with plan := { q.plan with selectorFold := gap } }
  let wrongLabels := { q with plan := { q.plan with sortedSimple := q.plan.sortedSimple.reverse } }
  let wrongOp := { q with build := { q.build with bytes := q.build.bytes.set! 0 4 } }
  requireTest (!Vm.schedule plan rows wrongGap) "changed selector gap accepted"
  requireTest (!Vm.schedule plan rows wrongLabels) "changed selector labels accepted"
  requireTest (!Vm.pinned plan.vk wrongOp) "wrong bytecode matched VK"
  requireTest (!Vm.checkStream (Vm.frame plan) rows wrongOp) "changed bytecode accepted"
  requireTest (!Vm.Execution.check 1 vk out vm.reads vm.pieces) "short evaluator fuel accepted"
  requireTest (!(Direct.Structured.verify 2048 (LoweringV2.constTableOf direct.result.out.model)
    direct.build families.dropLast literal.reads literal.pieces)) "missing family accepted"
  let r := renderOf gi out
  requireTest (!programChecks 0 r) "insufficient scan fuel should fail"
  requireTest (verifyNative (Gₜ := G₁z) gi.E Features.solidity r.params vk inst proof).isOk
    "Lean verifier refused the fixture"
  let .ok cd := LoweringV3.calldataOfV3 r proof inst | throw (IO.userError "repacking failed")
  let expected ← IO.FS.readBinFile "fixtures/conformance/poseidon-testsrs/calldata.bin"
  requireTest (cd == expected && cd.size == 4484) "calldata differs from the fixture"
  let some x := inst[0]? | throw (IO.userError "empty instance")
  let other := #[x + 1]
  requireTest (!(verifyNative (Gₜ := G₁z) gi.E Features.solidity r.params vk other proof).isOk)
    "Lean accepted the changed public instance"
  let .ok cd' := LoweringV3.calldataOfV3 r proof other | throw (IO.userError "repacking failed")
  requireTest (cd' != cd) "changed instance did not change calldata"
  let b := direct.build
  requireTest (checkShared gi direct.result) "Direct common validation failed"
  requireTest (Direct.validate gi direct) "Direct validation failed"
  requireTest (sameLayout out direct.result) "quotient modes disagree on proof layout"
  let dr := renderOf gi direct.result
  let .ok dcd := LoweringV3.calldataOfV3 dr proof inst | throw (IO.userError "Direct repack")
  let .ok dcd' := LoweringV3.calldataOfV3 dr proof other | throw (IO.userError "Direct repack")
  requireTest (dcd == cd && dcd' == cd') "quotient modes disagree on repacking"
  let (dver, dkey) := directSource.files
  let dd := dir / "direct"
  let od := dir / "optimized"
  IO.FS.createDirAll od
  IO.FS.writeBinFile (dir / "public-test.request") raw
  IO.FS.writeBinFile (od / "Halo2Verifier.sol") hybrid.files.1
  IO.FS.writeBinFile (od / "Halo2VerifyingKey.sol") hybrid.files.2
  IO.FS.writeBinFile (od / "vk-runtime.bin") hybrid.out.out.plan.vk.runtimeBytes
  IO.FS.writeBinFile (od / "calldata.bin") dcd
  IO.FS.writeBinFile (od / "changed-instance.bin") dcd'
  IO.FS.createDirAll dd
  IO.FS.writeBinFile (dd / "Halo2Verifier.sol") dver
  IO.FS.writeBinFile (dd / "Halo2VerifyingKey.sol") dkey
  IO.FS.writeBinFile (dd / "vk-runtime.bin") direct.result.out.plan.vk.runtimeBytes
  IO.FS.writeBinFile (dd / "calldata.bin") dcd
  IO.FS.writeBinFile (dd / "changed-instance.bin") dcd'
  IO.println s!"Direct identities {b.layout.count}, gates {b.gs.length}, constants {(Direct.pool b.gs).length}."
  let (verifier, key) := qvm.files
  for (v, k, vkPlan) in [(verifier, key, plan.vk), (dver, dkey, direct.result.out.plan.vk),
      (hybrid.files.1, hybrid.files.2, hybrid.out.out.plan.vk)] do
    requireTest (Source.verifier (v.push 0)).isNone "trailing byte after verifier accepted"
    requireTest (Source.key (k ++ "{".toUTF8)).isNone "trailing brace after key accepted"
    let some text := String.fromUTF8? v | throw (IO.userError "invalid UTF-8")
    let unsafeWrite := text.replace "mstore(0x00, shl(224, ERR_BAD_CALLDATA_SHAPE))"
      "mstore(0x40, shl(224, ERR_BAD_CALLDATA_SHAPE))"
    requireTest (unsafeWrite != text && (Source.verifier unsafeWrite.toUTF8).isSome &&
      !Permissions.check 20000 vkPlan.runtimeBytes unsafeWrite.toUTF8)
      "accepted a write to the free pointer on the revert path"
    let wrong := text.replace "authorizedVk.codehash ==" "authorizedVk.codehash ="
    requireTest (Source.verifier wrong.toUTF8).isNone "altered constructor accepted"
    let some keyText := String.fromUTF8? k | throw (IO.userError "invalid key UTF-8")
    let damaged := keyText.replace "mstore8(runtime, 0xfe)" "mstore8(runtime, 0x00)"
    requireTest (!(Source.Key.check damaged.toUTF8 vkPlan)) "changed runtime prefix accepted"
  requireTest (!(Source.Key.check dkey plan.vk) &&
    !(Source.Key.check key direct.result.out.plan.vk)) "cross-mode key accepted"
  IO.FS.createDirAll dir
  IO.FS.writeBinFile (dir / "Halo2Verifier.sol") verifier
  IO.FS.writeBinFile (dir / "Halo2VerifyingKey.sol") key
  IO.FS.writeBinFile (dir / "vk-runtime.bin") out.out.plan.vk.runtimeBytes
  IO.FS.writeBinFile (dir / "calldata.bin") cd
  IO.FS.writeBinFile (dir / "changed-instance.bin") cd'
  let some parsed := Source.verifier verifier | throw (IO.userError "bad verifier")
  IO.FS.writeFile (dir / "body.yul") (YulSemantics.EVM.print (parsed.body 0x1234))
  let input ← IO.FS.readBinFile (dir / "public-test.request")
  for (path,m) in [(dir, Solidity.Mode.qvm), (dd, Solidity.Mode.direct)] do
    let v ← IO.FS.readBinFile (path / "Halo2Verifier.sol")
    let k ← IO.FS.readBinFile (path / "Halo2VerifyingKey.sol")
    requireTest (Request.check 20000 input m (v,k)) "rechecking the saved source files failed"
    IO.println s!"Rechecked exact files for {repr m}."
  let ov ← IO.FS.readBinFile (od / "Halo2Verifier.sol")
  let ok ← IO.FS.readBinFile (od / "Halo2VerifyingKey.sol")
  requireTest (Request.checkOptimized 20000 input {} (ov,ok)) "rechecking optimized files failed"
  IO.println "Rechecked exact files for optimized Direct."
  IO.println s!"Test SRS only. Lean accepted. Proof {proof.size}, calldata {cd.size}, VK runtime {out.out.plan.vk.runtimeBytes.size} bytes."

end Midfall.CheckedGenerator.Demo

def main (args : List String) : IO Unit := do
  let [dir] := args | throw (IO.userError "pass a new scratch directory")
  if ← System.FilePath.pathExists dir then throw (IO.userError "output path already exists")
  Midfall.CheckedGenerator.Demo.run dir
