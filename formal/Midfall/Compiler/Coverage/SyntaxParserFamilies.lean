import Midfall.Compiler.Coverage.SyntaxParserSplit

/-! Read each optional family only when its advertised count is positive. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Parser
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst
set_option maxRecDepth 32768
set_option maxHeartbeats 2300000
variable {ctx : PartialCtx} {pv : PlanView} {z : Flow.Site}
open Flow (headRaw endRaw squeezeRaw visitRaw optionalRaw rowRaw lookRaw fieldRaw cutRaw)
variable {n a k : Nat}

theorem count_words (a : Nat) (he : ctx.proofLayout.lookupMultiplicities.byteLen = ctx.numLookups * 128)
    (hu : ctx.numLookups * 128 < 2^256) :
    Piece (count ctx a).toList (body (optionalRaw "lookup_m_walk" "LOOKUP_M_COMMS_MPTR_BASE" ctx.numLookups)) := by
  unfold count optionalRaw
  split
  · simp only [String.toList_append,Text.hex_eq,List.append_assoc,he]
    lexical_runs
    exact hu
  · exact .empty


theorem permutation_words (a : Nat) (he : ctx.proofLayout.permutationProducts.byteLen = ctx.numPermutationZs * 128)
    (hu : ctx.numPermutationZs * 128 < 2^256) :
    Piece (permutation ctx a).toList (body (optionalRaw "perm_z_walk" "PERM_Z_COMMS_MPTR_BASE" ctx.numPermutationZs)) := by
  unfold permutation optionalRaw
  split
  · simp only [String.toList_append,Text.hex_eq,List.append_assoc,he]
    lexical_runs
    exact hu
  · exact .empty


theorem trash_words (a : Nat) (he : ctx.proofLayout.trash.byteLen = ctx.numTrashcans * 128)
    (hu : ctx.numTrashcans * 128 < 2^256) :
    Piece (trash ctx a).toList (body (optionalRaw "trashcan_walk" "TRASHCAN_COMMS_MPTR_BASE" ctx.numTrashcans)) := by
  unfold trash optionalRaw
  split
  · simp only [String.toList_append,Text.hex_eq,List.append_assoc,he]
    lexical_runs
    exact hu
  · exact .empty

#assert_axioms count_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms permutation_words [propext, Classical.choice, Quot.sound] native []
#assert_axioms trash_words [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Parser
