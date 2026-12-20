import Midfall.Compiler.Coverage.SyntaxJoin
import Midfall.Compiler.Coverage.SyntaxHeader

/-! Lexical constants for the authorized key and the optional pinned evaluator. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Constants
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)
open YulSemantics.EVM
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV2 (Model constTableOf)

open Decider

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

def authorizedVK := "    /// @notice Verifying-key contract address authorized for this verifier.\n    /// @dev The runtime length and codehash are pinned by generated constants and checked at construction time.\n    address public immutable AUTHORIZED_VK;\n    // Expected VK runtime metadata. The deployed VK runtime is\n    // INVALID || payload, hence EXPECTED_VK_LENGTH is one byte longer than\n    // EXPECTED_VK_PAYLOAD_LENGTH."

def keyDigest := "    bytes32 internal constant EXPECTED_VK_CODEHASH = bytes32(EXPECTED_VK_CODEHASH_WORD);"

def authorizedEvaluator := "    /// @notice Quotient evaluator contract authorized for split quotient reconstruction.\n    /// @dev The evaluator returns the linearization expected scalar and selector buckets; its runtime may be pinned by generated constants.\n    address public immutable AUTHORIZED_QUOTIENT;\n    // Expected split evaluator runtime metadata. It is checked at deployment\n    // and again immediately before each external quotient reconstruction."

def evaluatorDigest := "    bytes32 internal constant EXPECTED_QUOTIENT_CODEHASH = bytes32(EXPECTED_QUOTIENT_CODEHASH_WORD);"

def addressDecl (x : String) : Toks := ["address","public","immutable",x,";"]

def keyTable (n : Nat) (hash : Word256) : Table :=
  [("EXPECTED_VK_PAYLOAD_LENGTH",n),("EXPECTED_VK_LENGTH",n+1),
   ("EXPECTED_VK_CODEHASH_WORD",hash.toNat)]

def keyText (n : Nat) (hash : Word256) := lf
  authorizedVK (lf
  (row "EXPECTED_VK_PAYLOAD_LENGTH" 0 0 (toString n)) (lf
  (row "EXPECTED_VK_LENGTH" 0 0 (toString (n+1))) (lf
  (row "EXPECTED_VK_CODEHASH_WORD" 0 0 (hexPaddedFilter 64 hash.toNat))
  keyDigest)))

def keyWords (n : Nat) (hash : Word256) :=
  addressDecl "AUTHORIZED_VK" ++ (keyTable n hash).flatMap declaration ++ Shell.hashDecl

theorem key (n : Nat) (hash : Word256) (h : n+1 < 2^256) :
    Section (keyText n hash).toList (keyWords n hash) (keyTable n hash) := by
  have a : Section authorizedVK.toList
      (addressDecl "AUTHORIZED_VK") [] := by
    simp only [authorizedVK,Text.literalChars]
    exact Section.checked (by decide +kernel)
  have b : Section keyDigest.toList Shell.hashDecl [] := by
    simp only [keyDigest,Text.literalChars]
    exact Section.checked (by decide +kernel)
  have u := Section.row (x := "EXPECTED_VK_PAYLOAD_LENGTH") 0 0
    (by decide +kernel) (Printed.nat (show n < 2^256 by omega))
  have v := Section.row (x := "EXPECTED_VK_LENGTH") 0 0
    (by decide +kernel) (Printed.nat h)
  have w := Section.row (x := "EXPECTED_VK_CODEHASH_WORD") 0 0
    (by decide +kernel) (Printed.full hash.isLt)
  exact a.lf (u.lf (v.lf (w.lf b)))

def evalText (p : Evaluator.Pin) := lf
  authorizedEvaluator (lf
  (row "EXPECTED_QUOTIENT_LENGTH" 0 0 (toString p.1)) (lf
  (row "EXPECTED_QUOTIENT_CODEHASH_WORD" 0 0 (hexPaddedFilter 64 p.2.toNat))
  evaluatorDigest))

theorem evaluator (p : Evaluator.Pin) (h : p.1 < 2^256) :
    Section (evalText p).toList (Shell.pinDecl p) (Shell.constants p) := by
  have a : Section authorizedEvaluator.toList
      (addressDecl "AUTHORIZED_QUOTIENT") [] := by
    simp only [authorizedEvaluator,Text.literalChars]
    exact Section.checked (by decide +kernel)
  have b : Section evaluatorDigest.toList
      ["bytes32","internal","constant","EXPECTED_QUOTIENT_CODEHASH","=",
       "bytes32","(","EXPECTED_QUOTIENT_CODEHASH_WORD",")",";"] [] := by
    simp only [evaluatorDigest,Text.literalChars]
    exact Section.checked (by decide +kernel)
  have u := Section.row (x := "EXPECTED_QUOTIENT_LENGTH") 0 0
    (by decide +kernel) (Printed.nat h)
  have w := Section.row (x := "EXPECTED_QUOTIENT_CODEHASH_WORD") 0 0
    (by decide +kernel) (Printed.full p.2.isLt)
  exact a.lf (u.lf (w.lf b))

#assert_axioms key [propext, Classical.choice, Quot.sound] native []
#assert_axioms evaluator [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Constants
