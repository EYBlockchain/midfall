import Midfall.Compiler.Coverage.SyntaxParserSplit

/-! Lex the quotient limbs, evaluations, truncated x3, multi-open proof and cursor guards. -/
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

theorem finish (a : Nat) {q e k : Nat}
    (hq : ctx.proofLayout.quotientLimbs.byteLen = q * 128)
    (he : ctx.proofLayout.evals.byteLen = e * 32)
    (hk : ctx.proofLayout.qEvals.byteLen = k * 32)
    (uq : q * 128 < 2^256) (ue : e * 32 < 2^256) (uk : k * 32 < 2^256) :
    Piece (late ctx a).toList
      (body ([squeezeRaw "Y_MPTR"] ++
        (visitRaw "quotient_walk" "QUOTIENT_LIMB_COMMS_MPTR_BASE" q ++
          [squeezeRaw "X_MPTR"] ++ fieldRaw e) ++
        ([squeezeRaw "X1_MPTR",squeezeRaw "X2_MPTR"] ++ g1AbsorbCopy "F_COM_MPTR" ++
          cutRaw k ++ g1AbsorbCopy "PI_MPTR") ++ endRaw)) := by
  delta late
  rewrite [Text.extend_empty]
  simp only [Text.extend_append]
  simp only [Text.extend,Text.hex_eq,Text.literalChars,hq,he,hk]
  lexical_runs
  all_goals assumption

#assert_axioms finish [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Parser
