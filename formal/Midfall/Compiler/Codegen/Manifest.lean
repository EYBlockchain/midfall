import Midfall.Compiler.Codegen.Layout
import Midfall.Compiler.Public.Pinned

/-! Deterministic compiler inspection and exact file receipts. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Codegen

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Generator.QuotientBlocks
open Release (Artifact Files)
open Lean (Json toJson)


open Midfall.Instances

inductive Profile where
  | publicTest
  | ceremony
  deriving DecidableEq, Repr

structure Job where
  profile : Profile
  target : Target
  fuel : Nat
  input : Bytes
  deriving DecidableEq

/-- Public parts required for inspection. No secret exponent is used
or retained here. -/
structure Details where
  vk : VerifyingKey (Fr r) G₁z
  basisLength : Nat
  instances : Nat
  tag : Option Word256

def Profile.label : Profile → String
  | .publicTest => "PUBLIC TEST ONLY (G2 exponent disclosed)"
  | .ceremony => "Public point (requires pairing attestation on pairing.bin)"

def Profile.frame : Profile → Bool
  | .publicTest => false
  | .ceremony => true

namespace Report

def version := "midfall-solidity-source-1"

def root := "Midfall.CheckedGenerator.Codegen"

/-- The serialized descriptions are diagnostics. The theorem is about
the parsed source bytes, independent of either pretty printer. -/
def inspection (a : Artifact) : Option Bytes := do
  let v ← Source.verifier a.files.1
  let key ← Source.key a.files.2
  let showYul (b : Source.Body) := toJson (YulSemantics.EVM.print b)
  let views := Json.mkObj [
    ("keyConstructor",showYul key),
    ("verifierProbe",showYul v.probe),("verifierGuard",showYul v.first),
    ("verifierMain",showYul v.second),
    ("constants",toJson (v.head.constants.map fun (k,n) => (k, hashHex n)))]
  return (views.compress ++ "\n").toUTF8

def manifest (j : Job) (d : Details) (a : Artifact) : Option Bytes := do
  let l := a.out.out.plan
  let n := l.meta_.protocol.quotient
  let .ok ids := entries Release.Pinned.delta d.vk.cs l | none
  guard (ids.map (·.globalIndex) = List.range n.total)
  let word (x : Word256) := hashHex x.toNat
  let doc := Json.mkObj [
    ("schema",version),("lean",Lean.versionString),("solidity","0.8.30"),
    ("reference","Midfall.Halo2.verifyNative"),("features","truncated-challenges"),
    ("compiler",root ++ ".generate"),("theorem",root ++ ".check_files"),
    ("receiptTheorem",root ++ ".Receipt.sound"),
    ("input",Json.mkObj [("profile",j.profile.label),("requestBytes",toJson j.input.size),
      ("domainK",toJson d.vk.domain.k),("domainN",toJson d.vk.domain.n),
      ("instances",toJson d.instances),("basisLength",toJson d.basisLength),
      ("tag",toJson (d.tag.map word)),("srsFingerprint",word a.out.fingerprint),
      ("scalarModulus",hashHex r),("delta",hashHex Release.Pinned.delta.val)]),
    ("verification",Json.mkObj [("budget",toJson j.fuel),("target",strategy j.target),
      ("placement","inline"),("accumulator",toJson false),
      ("assumptions",toJson (["pinned Solidity subset","unmetered Yul","modeled EIP precompiles",
        "zero deployment value","canonical address","method call below 2^36 bytes"] ++
        if j.profile.frame then ["pairing.bin must pair to one"] else []))]),
    ("outputs",Json.mkObj [("buildId",word a.out.out.model.buildId),
      ("Halo2Verifier.sol",toJson a.files.1.size),("Halo2VerifyingKey.sol",toJson a.files.2.size),
      ("vk-runtime.bin",toJson l.vk.runtimeBytes.size),("vkCodehash",word (expectedVkCodehashOf l.vk))]),
    ("calldata",wire l.proofLayout),("regions",toJson (l.memory.map.regions.map region)),
    ("identities",toJson (ids.map entry)),("selectorColumns",toJson l.sortedSimple),
    ("counts",Json.mkObj [("gates",toJson n.gates),("permutation",toJson n.permutation),
      ("lookup",toJson n.lookup),("trash",toJson n.trash)]),
    ("quotient",lowering l)]
  return (doc.pretty 110 ++ "\n").toUTF8

end Report

/-- Reproducible data for consumers of a specific request. The source
files and the key's whole runtime are compared without any digest. -/
structure Receipt where
  input : Bytes
  files : Files
  runtime : Bytes
  manifest : Bytes
  assembly : Bytes
  pairing : Option Bytes
  deriving DecidableEq

def bundle (j : Job) (d : Details) (a : Artifact) (frame : Option Bytes) :
    Option Receipt := do
  let summary ← Report.manifest j d a
  let syntaxView ← Report.inspection a
  return ⟨j.input,a.files,a.out.out.plan.vk.runtimeBytes,summary,syntaxView,frame⟩

variable {j : Job} {a : Artifact} {d : Details} {frame : Option Bytes} {b : Receipt}

theorem bundled : bundle j d a frame = some b ↔
    b.input = j.input ∧ b.files = a.files ∧ b.runtime = a.out.out.plan.vk.runtimeBytes ∧
    Report.manifest j d a = some b.manifest ∧ Report.inspection a = some b.assembly ∧
    b.pairing = frame := by
  cases b
  cases h : Report.manifest j d a <;> cases e : Report.inspection a <;>
    simp [bundle,h,e,eq_comm,and_assoc,and_left_comm,and_comm]


#assert_axioms bundled [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Codegen
