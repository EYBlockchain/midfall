import Midfall.Compiler.Coverage.SyntaxParserSplit

/-! Consume the public inputs, advice commitments and fixed challenge squeezes. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Parser
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst
set_option maxRecDepth 65536
set_option maxHeartbeats 2300000
variable {ctx : PartialCtx} {pv : PlanView} {z : Flow.Site}
open Flow (headRaw endRaw squeezeRaw visitRaw optionalRaw rowRaw lookRaw fieldRaw cutRaw)
variable {n a k : Nat}

theorem first (hn : ctx.numInstances < 2^128) (ha : a * 128 < 2^256) :
    Piece (opening ctx (a * 128)).toList (body (headRaw ctx.numInstances ++
      visitRaw "advice_walk" "ADVICE_COMMS_MPTR_BASE" a ++ [squeezeRaw "THETA_MPTR"])) := by
  delta opening
  rewrite [Text.extend_empty]
  simp only [Text.extend_append]
  simp only [Text.extend,Text.hex_eq,Text.decimal_chars,Text.literalChars]
  lexical_runs
  all_goals omega

theorem beta (ctx : PartialCtx) (a : Nat) :
    Piece (challenges ctx a).toList (body [squeezeRaw "BETA_MPTR",squeezeRaw "GAMMA_MPTR"]) := by
  apply literal
  kernel_rfl

theorem challenge (ctx : PartialCtx) (a : Nat) :
    Piece (trashValue ctx a).toList (body [squeezeRaw "TRASH_CHALLENGE_MPTR"]) := by
  apply literal
  kernel_rfl

#assert_axioms first [propext, Classical.choice, Quot.sound] native []
#assert_axioms beta [propext, Classical.choice, Quot.sound] native []
#assert_axioms challenge [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Parser
