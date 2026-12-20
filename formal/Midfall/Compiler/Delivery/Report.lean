import Midfall.Compiler.Decider.Certificate
import Midfall.Compiler.DeciderRequest.Deploy
import Midfall.Compiler.Codegen.Manifest

/-! Inspect the entire source bundle and capture the typed input, placement and Direct settings. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Delivery

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Generator.QuotientBlocks
open Midfall.Instances Midfall.Yul
open Lean (Json toJson)
open Decider (Build Target Files)
open DeciderRequest (Model Input Certified Positive)
local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))


/-- The evaluator file must come from the independent first pass.
No bytecode compiler is needed to validate a supplied length and hash. -/
structure Job where
  input : Bytes
  profile : Codegen.Profile
  target : Target
  evaluator : Option Bytes
  maxK : Nat
  fuel : Nat
  deriving DecidableEq

namespace Report

open Codegen.Report (strategy wire region entry entries lowering)

def word (x : Word256) := hashHex x.toNat

def mode : Target → Json
  | .qvm | .external _ => strategy .qvm
  | .direct => strategy .direct
  | .optimized opts => strategy (.optimized opts)

def label : Codegen.Profile → String
  | .publicTest => "PUBLIC TEST ONLY (tau=1, no security)"
  | .ceremony => "Public G2 point, requires pairing attestation on pairing.bin"

def placement : Target → Json
  | .external (n,h) => Json.mkObj [("file","Halo2QuotientEvaluator.sol"),
      ("pinVersion","length-keccak256-1"),("runtimeBytes",toJson n),("keccak256",word h)]
  | _ => "inline"

def inspection (a : Build) : Option Bytes := do
  let p := Decider.Shell.detect a.files.verifier
  let v ← Decider.Shell.verifier p a.files.verifier
  let key ← Source.key a.files.key
  let showYul (b : Source.Body) := toJson (YulSemantics.EVM.print b)
  let describe (cs : Source.Table) := toJson (cs.map fun (k,n) => (k,hashHex n))
  let evaluator ← match a.files.evaluator with
    | none => some Json.null
    | some src => do
      let parsed ← Evaluator.parse src
      pure <| Json.mkObj [("fallback",showYul parsed.raw),("constants",describe parsed.constants)]
  let views := Json.mkObj [
    ("keyConstructor",showYul key),
    ("verifierProbe",showYul v.probe),("verifierGuard",showYul v.first),
    ("verifierMain",showYul v.second),("constants",describe v.head.constants),
    ("evaluator",evaluator)]
  return (views.compress ++ "\n").toUTF8

def manifest (j : Job) (q : Input) (a : Build) : Option Bytes := do
  let l := a.out.out.plan
  let n := l.meta_.protocol.quotient
  let .ok ids := entries Release.Pinned.delta q.key.cs l | none
  guard (ids.map (·.globalIndex) = List.range n.total)
  let ref := if q.accOffset.isSome then "Midfall.CheckedGenerator.Decider.verify"
    else "Midfall.Halo2.verifyNative"
  let doc := Json.mkObj [
    ("schema","midfall-decider-source-1"),("lean",Lean.versionString),("solidity","0.8.30"),
    ("reference",ref),("features","truncated-challenges"),
    ("compiler","Midfall.CheckedGenerator.Decider.generate"),
    ("theorem","Midfall.CheckedGenerator.Decider.check_files"),
    ("receiptTheorem","Midfall.CheckedGenerator.Delivery.Receipt.sound"),
    ("input",Json.mkObj [("profile",label j.profile),("requestBytes",toJson j.input.size),
      ("domainK",toJson q.key.domain.k),("domainN",toJson q.key.domain.n),
      ("instances",toJson q.instances),("accumulatorOffset",toJson q.accOffset),
      ("basisLength",toJson q.key.domain.n),("tag",toJson (q.tag.map word)),
      ("srsFingerprint",word a.out.fingerprint),("scalarModulus",hashHex r),
      ("delta",hashHex Release.Pinned.delta.val)]),
    ("verification",Json.mkObj [("budget",toJson j.fuel),("maximumK",toJson j.maxK),
      ("target",mode j.target),("placement",placement j.target),
      ("assumptions",toJson (["pinned Solidity subset","unmetered Yul","modeled EIP precompiles",
        "zero deployment value","canonical address","method call below 2^36 bytes"] ++
        (if j.profile.frame then ["pairing.bin must pair to one"] else []) ++
        (if j.target.pin.isSome then ["separate evaluator account with pinned runtime",
          "staticcall interpreted from evaluator source"] else [])))]),
    ("outputs",Json.mkObj [("buildId",word a.out.out.model.buildId),
      ("Halo2Verifier.sol",toJson a.files.verifier.size),
      ("Halo2VerifyingKey.sol",toJson a.files.key.size),
      ("Halo2QuotientEvaluator.sol",toJson (a.files.evaluator.map ByteArray.size)),
      ("vk-runtime.bin",toJson l.vk.runtimeBytes.size),("vkCodehash",word (expectedVkCodehashOf l.vk))]),
    ("calldata",wire l.proofLayout),("regions",toJson (l.memory.map.regions.map region)),
    ("identities",toJson (ids.map entry)),("selectorColumns",toJson l.sortedSimple),
    ("counts",Json.mkObj [("gates",toJson n.gates),("permutation",toJson n.permutation),
      ("lookup",toJson n.lookup),("trash",toJson n.trash)]),
    ("quotient",lowering l)]
  return (doc.pretty 110 ++ "\n").toUTF8

end Report




end Midfall.CheckedGenerator.Delivery
