import Midfall.Compiler.Source

/-! A complete-file recognizer for the pinned two-contract Solidity
profile. Static syntax (including the constructor's checks) is required
literally after lexing. Dynamic components are returned as values.
Any additional declaration, alternative entry point, trailing token or
unparsed assembly causes rejection. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Source

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics YulSemantics.EVM

abbrev Toks := List String
abbrev Table := List (String × Nat)
abbrev Body := Block Op

def eat (expected input : Toks) : Option Toks :=
  if input.take expected.length == expected then some (input.drop expected.length) else none

theorem eat_iff (expected input rest : Toks) :
    eat expected input = some rest ↔ input = expected ++ rest := by
  unfold eat
  constructor
  · split
    · rename_i h
      intro he
      cases he
      exact (List.take_append_drop expected.length input).symm.trans
        (by rw [beq_iff_eq.mp h])
    · intro h; contradiction
  · rintro rfl
    simp

def start (name : String) : Toks :=
  ["pragma", "solidity", "0", ".", "8", ".", "30", ";", "contract", name, "{"]

def failures : Toks :=
  ["BadCalldataShape", "VkMismatch", "NonCanonicalScalar", "BadPointEncoding",
   "PrecompileFailed", "ProofRejected", "QuotientProgramInvalid", "MemoryLayoutViolated"]
     |>.flatMap fun name => ["error", name, "(", ")", ";"]

def asmIntro : Toks := ["assembly", "(", "\"memory-safe\"", ")"]

def uint (name : String) (ts : Toks) : Option (Nat × Toks) := do
  let v :: ";" :: rest ← eat ["uint256", "internal", "constant", name, "="] ts | none
  return (← v.toNat?, rest)

def uints : Toks → Option (Table × Toks)
  | "uint256" :: "internal" :: "constant" :: name :: "=" :: v :: ";" :: rest => do
      guard (YulParse.isIdentTok name)
      let n ← v.toNat?
      let (cs, ts) ← uints rest
      return ((name, n) :: cs, ts)
  | ts => some ([], ts)

structure Header where
  payload : Nat
  runtime : Nat
  codehash : Nat
  buildId : Nat
  params : Table

def Header.constants (h : Header) : Table :=
  [("EXPECTED_VK_PAYLOAD_LENGTH", h.payload), ("EXPECTED_VK_LENGTH", h.runtime),
    ("EXPECTED_VK_CODEHASH_WORD", h.codehash)] ++ h.params

def header (ts : Toks) : Option (Header × Toks) := do
  let ts ← eat (start "Halo2Verifier" ++ failures ++
    ["address", "public", "immutable", "AUTHORIZED_VK", ";"]) ts
  let (n, ts) ← uint "EXPECTED_VK_PAYLOAD_LENGTH" ts
  let (k, ts) ← uint "EXPECTED_VK_LENGTH" ts
  let (hash, ts) ← uint "EXPECTED_VK_CODEHASH_WORD" ts
  let ts ← eat ["bytes32", "internal", "constant", "EXPECTED_VK_CODEHASH", "=",
    "bytes32", "(", "EXPECTED_VK_CODEHASH_WORD", ")", ";"] ts
  let (front, ts) ← uints ts
  let id :: ";" :: ts ← eat ["bytes32", "public", "constant", "BUILD_ID", "="] ts | none
  let (back, ts) ← uints ts
  let h : Header := ⟨n, k, hash, ← id.toNat?, front ++ back⟩
  guard (decide ((["BUILD_ID", "EXPECTED_VK_CODEHASH", "AUTHORIZED_VK", "vk", "success"] ++
    h.constants.map Prod.fst).Nodup))
  return (h, ts)

def probeOpen : Toks :=
  ["function", "require_eip2537_precompiles", "(", ")", "private", "view", "{"] ++ asmIntro

def deploy : Toks :=
  ["constructor", "(", "address", "authorizedVk", ")", "{",
   "require_eip2537_precompiles", "(", ")", ";", "require", "(",
   "authorizedVk", ".", "code", ".", "length", "==", "EXPECTED_VK_LENGTH", "&&",
   "authorizedVk", ".", "codehash", "==", "EXPECTED_VK_CODEHASH", ",", "\"invalid vk\"",
   ")", ";", "AUTHORIZED_VK", "=", "authorizedVk", ";", "}"]

def entry : Toks :=
  ["function", "verifyProof", "(", "bytes", "calldata", "proof", ",",
    "uint256", "[", "]", "calldata", "instances", ")", "external", "view",
    "returns", "(", "bool", ")", "{"] ++ asmIntro

def localVk : Toks := ["address", "vk", "=", "AUTHORIZED_VK", ";"] ++ asmIntro

def readBlock (ts : Toks) : Option (Body × Toks) := do
  let (b, rest) ← YulParse.parseBlock (ts.length + 1) ts
  guard ((ts.take (ts.length - rest.length)).all fun t =>
    !([".", ";", "[", "]", "&&", "==", "\"memory-safe\"", "\"invalid vk\""].contains t))
  return (b, rest)

structure Verifier where
  head : Header
  probe : Body
  first : Body
  second : Body

def verifier (src : ByteArray) : Option Verifier := do
  let (h, ts) ← header (← lex src)
  let (probe, ts) ← readBlock (← eat probeOpen ts)
  let (g, ts) ← readBlock (← eat (["}"] ++ deploy ++ entry) ts)
  let (b, ts) ← readBlock (← eat localVk ts)
  guard (ts == ["}", "}"])
  return ⟨h, probe, g, b⟩

def key (src : ByteArray) : Option Body := do
  let ts ← eat (start "Halo2VerifyingKey" ++
    ["constructor", "(", ")", "{", "assembly"]) (← lex src)
  let (b, ts) ← readBlock ts
  guard (ts == ["}", "}"])
  return b

#assert_axioms eat_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Source
