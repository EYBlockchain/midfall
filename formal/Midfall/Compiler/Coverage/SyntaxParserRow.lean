import Midfall.Compiler.Coverage.SyntaxParserNotes

/-! A lookup row absorbs a variable-length helper section and a single accumulator copy. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Parser
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
variable {ctx : PartialCtx} {pv : PlanView} {z : Flow.Site}
open Flow (headRaw endRaw squeezeRaw visitRaw optionalRaw rowRaw lookRaw fieldRaw cutRaw)
variable {n a k : Nat}

open WirePlan (Row)

def helperWalk (len : Nat) :=
  "            for { let end := add(proof_cptr, " ++ hexFilter len ++
    ") }\n                lt(proof_cptr, end)\n                {} {" ++
    "\n                buf_len := common_uncompressed_g1(buf_len, proof_cptr)" ++
    "\n                calldatacopy(lookup_helper_walk, proof_cptr, 0x80)" ++
    "\n                lookup_helper_walk := add(lookup_helper_walk, 0x80)" ++
    "\n                proof_cptr := add(proof_cptr, 0x80)\n            }"

def accumulatorWalk :=
  "            // always one G1 when the lookup section is present." ++
    "\n            buf_len := common_uncompressed_g1(buf_len, proof_cptr)" ++
    "\n            calldatacopy(lookup_z_walk, proof_cptr, 0x80)" ++
    "\n            lookup_z_walk := add(lookup_z_walk, 0x80)" ++
    "\n            proof_cptr := add(proof_cptr, 0x80)"

theorem row_encoding (row : Row) (j : JinjaLoop) :
    (entries.val.2 row j).toList =
      (notes j.index0 row.helpers.itemCount).toList ++
      ((helperWalk row.helpers.byteLen).toList ++
      ((accNote j.index0).toList ++ accumulatorWalk.toList)) := by
  simp only [entries,helperWalk,accNote,notes,accumulatorWalk,String.toList_append,
    Text.literalChars,Text.hex_eq,List.append_assoc]
  kernel_rfl

theorem helper (hu : n < 2^256) :
    Piece (helperWalk n).toList (body [g1WalkLoop "lookup_helper_walk" n]) := by
  delta helperWalk
  rewrite [Text.extend_empty]
  simp only [Text.extend_append]
  simp only [Text.extend,Text.hex_eq,Text.literalChars]
  lexical_runs
  exact hu

theorem accumulator :
    Piece accumulatorWalk.toList (body (g1WalkBody "lookup_z_walk")) :=
  by
    simp only [accumulatorWalk,String.toList_append,Text.literalChars,List.append_assoc]
    lexical_runs

theorem row_shifted (row : Row) (j : JinjaLoop) (h : row.helpers.byteLen < 2^256) :
    Shifted (entries.val.2 row j).toList (body (rowRaw row)) := by
  rw [row_encoding,rowRaw,Envelope.body_append]
  obtain ⟨ds,he,hp⟩ := note_valid j.index0 row.helpers.itemCount
  rw [he,List.cons_append]
  exact ⟨_,rfl,hp.append ((helper h).append ((acc_valid j.index0).append accumulator))⟩

#assert_axioms row_encoding [propext, Classical.choice, Quot.sound] native []
#assert_axioms helper [propext, Classical.choice, Quot.sound] native []
#assert_axioms accumulator [propext, Classical.choice, Quot.sound] native []
#assert_axioms row_shifted [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Parser
