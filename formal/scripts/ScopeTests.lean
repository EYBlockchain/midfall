import Midfall.Compiler.Scope.Check

/-!
Run with four or six file paths, verifier then VK in each mode.

    lean --run scripts/ScopeTests.lean Q.sol QVK.sol D.sol DVK.sol [O.sol OVK.sol]

Start with real compiler output. Require every replacement to change
the file as well as fail its scope/grammar check. A missing mutation
anchor is a test failure, never an automatic pass.
-/
set_option autoImplicit false

namespace ScopeTests

open Midfall Midfall.CheckedGenerator
open Midfall.CheckedGenerator.Scope (check clean verifierCheck keyCheck)

def extras : List String := [
  "let _ := 0",
  "let add := 1",
  "let phantom := ff()",
  "let zzz := mload(0,2)",
  "let zzz := fail(1)",
  "let h,h := load_acc_coord_shifted(1,2,3,4,5)",
  "function fail() {}",
  "function 0() {}",
  "function x0() { pop(vk) }",
  "function x0() { pop(r) }",
  "function x0(p) -> p {}",
  "function x0(p,p) {}",
  "function x0() { let y := noname }",
  "{ function x0() {} } x0()",
  "let x0 := 0 { let x0 := 1 }",
  "let x0 := 0 { function x0() {} }",
  "let FR_MODULUS := 1",
  "FR_MODULUS := 1",
  "vk := 1",
  "let vk := 1",
  "missing := 1",
  "let z := z",
  "leave",
  "break",
  "continue",
  "let z := 00",
  "switch 0",
  "switch 1 case 1 {} case true {}",
  "switch 0 case 0 {} case 0x0 {}",
  "for { function x0() {} } 0 {} {}",
  "for {} 0 { break } {}",
  "mstore(0,1,2)",
  "let x0 : = 0",
  "let zz := 0x1g",
  "let zz := 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
  "let x0 := 1 x0,x0 := load_acc_coord_shifted(1,2,3,4,5)",
  "function x0() { let x := qo_identity_0() }",
  "function add(a,b) -> x { x := a }",
  "let z := unknown_CONSTANT",
  "let z := select.balance"
]

def demand (test : String) (yes : Bool) : IO Unit := do
  unless yes do throw (IO.userError ("scope test failed for " ++ test))

def positives : List String := [
  "{ later(1) function later(p) { pop(p) } }",
  "{ function f() -> r { r := 1 } { function g() -> t { t := f() } pop(g()) } }",
  "{ for { let i := 0 } lt(i, 3) { i := add(i,1) } { if i { continue } break } }",
  "{ function f(p) -> x,y { x := p y := 2 } let a,b := f(3) a,b := f(b) }",
  "{ { let x := 4 } { let x := 7 } }",
  "{ function f() { for {} 1 {} { leave } } f() }",
  "{ for {} 1 { function post() {} post() } { break } }",
  "{ let push := 1 let swapped := push pop(swapped) }"
]

/-- These cases parse as Yul in the vendored parser. The operational
subset also excludes `leave` in a loop initializer or post, for which
the current big-step semantics has no propagation rule. -/
def negatives : List String :=
  ["{ for { { function f() {} } } 0 {} {} }",
   "{ for { if 1 { function f() {} } } 0 {} {} }",
   "{ function f() { for { leave } 0 {} {} } }",
   "{ function f() { for {} 1 { if 1 { leave } } {} } }",
   "{ function f() { for { for {} 1 {} { leave } } 0 {} {} } }"] ++
  ["abi","assert","type","sha3","suicide","ecrecover","gasleft","ripemd160","sha256",
   "pc","difficulty","jump","jumpi","jumpdest","dup1","dup16","swap1","swap16",
   "push0","push1","push32"].map (fun name => "{ let " ++ name ++ " := 1 }")

def inserted (anchor s : String) := (anchor,anchor ++ " " ++ s)

def substitute (label v : String) (p : String × String) (valid : Bytes → Bool) : IO Unit := do
  let mutated := v.replace p.1 p.2
  demand (label ++ " missing anchor " ++ p.1) (mutated != v)
  demand (label ++ " accepted " ++ p.2) (!valid mutated.toUTF8)

def verifierChanges := [
  ("pragma solidity 0.8.30;","pragma solidity 0x0.0x8.0x1e;"),
  ("/// @title","/// @solidity memory-safe-assembly"),
  ("BUILD_ID = 0x","BUILD_ID = 0x0"),
  ("constant EXPECTED_VK_PAYLOAD_LENGTH","constant let"),
  ("function fail(sel)","function fail()"),
  ("function fail(sel)","function add(sel)")
]

def keyChanges :=
  ["function unknown() { missing() }","runtime := 1,1","let payload := 1","pop(not_bound)"]

def pair (mode verifierFile keyFile : String) : IO Unit := do
  let v ← IO.FS.readFile verifierFile
  let k ← IO.FS.readFile keyFile
  demand (mode ++ " original pair") (check (v.toUTF8,k.toUTF8))
  for s in extras do
    substitute mode v (inserted "let success := true" s) verifierCheck
  for p in verifierChanges do
    substitute mode v p verifierCheck
  for s in keyChanges do
    substitute mode k (inserted "let runtime := 0x80" s) keyCheck
  let mut count := extras.length + verifierChanges.length + keyChanges.length
  if mode == "qvm" then
    substitute mode v ("case 0x06 {","case 0x05 {") verifierCheck
    count := count + 1
  if mode == "optimized" then
    substitute mode v (inserted "function qo_identity_0() {" "pop(r)") verifierCheck
    count := count + 1
  IO.println s!"scope {mode} accepted both inputs and rejected {count} mutations"

end ScopeTests

def main (args : List String) : IO Unit := do
  for text in ScopeTests.positives do
    let some body := Midfall.CheckedGenerator.Source.block text
      | throw (IO.userError ("could not parse positive example " ++ text))
    ScopeTests.demand text (Midfall.CheckedGenerator.Scope.clean [] body)
  for text in ScopeTests.negatives do
    let some body := Midfall.CheckedGenerator.Source.block text
      | throw (IO.userError ("could not parse negative example " ++ text))
    ScopeTests.demand text (!Midfall.CheckedGenerator.Scope.clean [] body)
  IO.println s!"scope accepted {ScopeTests.positives.length} positive and rejected {ScopeTests.negatives.length} negative lexical examples"
  match args with
  | [qv,qk,dv,dk] =>
    ScopeTests.pair "qvm" qv qk
    ScopeTests.pair "direct" dv dk
  | [qv,qk,dv,dk,ov,ok] =>
    ScopeTests.pair "qvm" qv qk
    ScopeTests.pair "direct" dv dk
    ScopeTests.pair "optimized" ov ok
  | _ => throw (IO.userError "expected Q.sol QVK.sol D.sol DVK.sol [O.sol OVK.sol]")

