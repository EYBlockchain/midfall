import Midfall.Compiler.Coverage.SyntaxEnding
import Midfall.Compiler.Backend.Constants

/-! Factor the original constants template at the same line boundaries
used by the two lexical proofs. -/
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

set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
open Decider

def standardText (ctx : PartialCtx) : String :=
  lf (calldataText ctx) <|
  lf (keyMemoryText ctx) <|
  lf (challengesText ctx) <|
  lf (evaluationsText ctx) <|
  lf (scratchText ctx) <|
  lf (commitmentsText ctx) <|
  gasText ctx

def standardTable (ctx : PartialCtx) :=
  calldataTable ctx ++
  keyMemoryTable ctx ++
  challengesTable ctx ++
  evaluationsTable ctx ++
  scratchTable ctx ++
  commitmentsTable ctx ++
  gasTable ctx

def optionalText : Shell.Pin → String
  | some p => "\n" ++ evalText p
  | none => ""

def rawEvaluator (ctx : PartialCtx) : String :=
    (match ctx.quotientExternal with 
    | some _ =>
      "\n    /// @notice Quotient evaluator contract authorized for split quotient reconstruction.\n    /// @dev The evaluator returns the linearization expected scalar and selector buckets; its runtime may be pinned by generated constants.\n    address public immutable AUTHORIZED_QUOTIENT;" ++
      (match ctx.expectedQuotientCodehash with 
      | some expectedQuotientCodehash =>
        "\n    // Expected split evaluator runtime metadata. It is checked at deployment\n    // and again immediately before each external quotient reconstruction.\n    uint256 internal constant EXPECTED_QUOTIENT_LENGTH = " ++
        toString (ctx.expectedQuotientLen.getD 0) ++
        ";\n    uint256 internal constant EXPECTED_QUOTIENT_CODEHASH_WORD = " ++
        hexPaddedFilter 64 (expectedQuotientCodehash.toNat) ++
        ";\n    bytes32 internal constant EXPECTED_QUOTIENT_CODEHASH = bytes32(EXPECTED_QUOTIENT_CODEHASH_WORD);"
      | none =>
        "")
    | none =>
      "")

def certification (ctx : PartialCtx) (hash : Word256) (p : Shell.Pin) :=
  "\n" ++ keyText ctx.vkLen hash ++ optionalText p ++ "\n" ++ standardText ctx ++
  (if ctx.expectedHasAccumulator then "\n" ++ carryText ctx else "") ++
  "\n" ++ lastText ctx.buildId.toNat ++ Text.tailText ctx

def Linked (ctx : PartialCtx) : Shell.Pin → Prop
  | none => ctx.quotientExternal = none
  | some p => ctx.quotientExternal.isSome = true ∧
    ctx.expectedQuotientCodehash = some p.2 ∧ ctx.expectedQuotientLen = some p.1

variable {ctx : PartialCtx} {p : Shell.Pin} {hash : Word256}

theorem raw_eval (h : Linked ctx p) : rawEvaluator ctx = optionalText p := by
  cases p with
  | none => rw [Linked] at h; rw [rawEvaluator,h,optionalText]
  | some p =>
    obtain ⟨he,hc,hl⟩ := h
    obtain ⟨ext,he⟩ := Option.isSome_iff_exists.mp he
    simp only [rawEvaluator,he,hc,hl,Option.getD_some,optionalText,
      evalText,authorizedEvaluator,evaluatorDigest,row,lf,endWord,Bool.false_eq_true,ite_false,
      String.append_assoc,formatLead,combine]

private theorem extend_cond {p : Prop} [Decidable p] (x y : String) (zs : Chars) :
    Text.extend (if p then x else y) zs =
      if p then Text.extend x zs else Text.extend y zs := by split <;> rfl

theorem rendered (hk : ctx.expectedVkCodehash = some hash) (h : Linked ctx p) :
    renderConstants ctx = certification ctx hash p := by
  apply String.toList_inj.mp
  rw [Text.extend_empty, Text.extend_empty (certification ctx hash p),
    certification,←raw_eval h]
  delta renderConstants
  simp only [hk,keyText,authorizedVK,keyDigest,
    standardText,calldataText,keyMemoryText,challengesText,evaluationsText,scratchText,commitmentsText,gasText,carryText,
    comment2005,comment2013,comment2017_0,comment2017_1,comment2047,comment2049,comment2069,comment2073,comment2077,comment2089,comment2103,comment2107,comment2111,comment2113_0,comment2113_1,comment2115_0,comment2115_1,comment2127_0,comment2127_1,comment2127_2,comment2141_0,comment2141_1,comment2141_2,comment2141_3,comment2141_4,comment2149,comment2152,lastText,build,noticeText,errorsText,
    notice_1,notice_2,notice_3,errors_1,errors_2,errors_3,errors_4,errors_5,errors_6,errors_7,errors_8,
    row,lf,endWord,Bool.false_eq_true,ite_false,ite_true,formatLead,
    Text.extend_append,extend_cond]
  simp only [Text.extend,Text.literalChars]
  rfl

#assert_axioms raw_eval [propext, Classical.choice, Quot.sound] native []
#assert_axioms rendered [propext, Classical.choice, Quot.sound] native []
end Midfall.CheckedGenerator.Coverage.Syntax.Constants
