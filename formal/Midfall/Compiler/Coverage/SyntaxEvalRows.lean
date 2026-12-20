import Midfall.Compiler.Coverage.SyntaxEvalLayout
import Midfall.Compiler.Evaluator.Generate

/-! Recover every declaration line and comment from the pinned evaluator template. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Eval

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open YulSemantics.EVM
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator.PlanNew (pn)
open Midfall.LoweringV3 (cAddr)
open Evaluator
open Scope.Grammar (body statement declaration braces)

set_option maxRecDepth 65536
set_option maxHeartbeats 3000000

variable {l : Vm.Plan} {ext : QuotientExternal} {o : CertOut} {q : PlannedQuotient}
  {a : Window} {d : Ports} {c : PartialCtx}

private def note0 := "    // Start of the copied verifier-key payload in memory. The VK payload also\n    // carries the compact quotient VM constant/program tables used by the\n    // included numerator block."

private theorem note0_ok : Section note0.toList [] [] := by
  simp only [note0,Text.literalChars]
  exact Section.checked (by decide +kernel)

private def note1 := "\n    // Fiat-Shamir challenge slots. Halo2Verifier sampled these in transcript\n    // order before the external call. The evaluator only reads them."

private theorem note1_ok : Section note1.toList [] [] := by
  simp only [note1,Text.literalChars]
  exact Section.checked (by decide +kernel)

private def note12 := "\n    // Common polynomial values at x. Halo2Verifier computes these once after\n    // sampling x and places them in the frame so the numerator block can share\n    // the exact Rust verifier inputs."

private theorem note12_ok : Section note12.toList [] [] := by
  simp only [note12,Text.literalChars]
  exact Section.checked (by decide +kernel)

private def note19 := "\n    // Proof evaluation table. Values are already decoded as canonical Fr words\n    // by Halo2Verifier. The generated numerator code indexes this table by the\n    // same query order as the Rust verifier."

private theorem note19_ok : Section note19.toList [] [] := by
  simp only [note19,Text.literalChars]
  exact Section.checked (by decide +kernel)

private def note20 := "\n    // Scratch/output region for simple-selector linearization accumulators.\n    // The numerator block writes one bucket per simple selector, then the\n    // fallback copies those buckets into the compact return frame."

private theorem note20_ok : Section note20.toList [] [] := by
  simp only [note20,Text.literalChars]
  exact Section.checked (by decide +kernel)

private def note21 := "    // Callee-local scratch for trace hooks. Trace-enabled verifier builds call\n    // this evaluator with CALL so quotient identity logs can be compared with\n    // the native Rust trace. Production verifier builds keep using STATICCALL\n    // and render this evaluator without trace hooks."

private theorem note21_ok : Section note21.toList [] [] := by
  simp only [note21,Text.literalChars]
  exact Section.checked (by decide +kernel)

private def note23 := "\n    // External-call frame metadata. The main verifier calls this contract with\n    // exactly QUOTIENT_FRAME_LEN bytes starting at\n    // QUOTIENT_FRAME_BASE, then checks the return length and QUOTIENT_MAGIC."

private theorem note23_ok : Section note23.toList [] [] := by
  simp only [note23,Text.literalChars]
  exact Section.checked (by decide +kernel)

def rows (l : Vm.Plan) (ext : QuotientExternal) : String :=
  lf note0 <|
  lf (row "VK_MPTR" 15 0 (printPtr l.memory.vkMptr.value)) <|
  lf note1 <|
  lf (row "CHALLENGE_MPTR" 7 0 (printPtr l.memory.challengeMptr.value)) <|
  lf (row "THETA_MPTR" 11 0 (printPtr l.memory.thetaMptr.value)) <|
  lf (row "BETA_MPTR" 12 0 (printPtr l.memory.betaMptr.value)) <|
  lf (row "GAMMA_MPTR" 11 0 (printPtr l.memory.gammaMptr.value)) <|
  lf (row "TRASH_CHALLENGE_MPTR" 0 0 (printPtr l.memory.trashChallengeMptr.value)) <|
  lf (row "Y_MPTR" 15 0 (printPtr l.memory.yMptr.value)) <|
  lf (row "X_MPTR" 15 0 (printPtr l.memory.xMptr.value)) <|
  lf (row "X1_MPTR" 14 0 (printPtr l.memory.x1Mptr.value)) <|
  lf (row "X2_MPTR" 14 0 (printPtr l.memory.x2Mptr.value)) <|
  lf (row "X3_MPTR" 14 0 (printPtr l.memory.x3Mptr.value)) <|
  lf (row "X4_MPTR" 14 0 (printPtr l.memory.x4Mptr.value)) <|
  lf note12 <|
  lf (row "X_N_MPTR" 13 0 (printPtr l.memory.xNMptr.value)) <|
  lf (row "X_N_MINUS_1_INV_MPTR" 1 0 (printPtr l.memory.xNMinus1InvMptr.value)) <|
  lf (row "L_LAST_MPTR" 10 0 (printPtr l.memory.lLastMptr.value)) <|
  lf (row "L_BLIND_MPTR" 9 0 (printPtr l.memory.lBlindMptr.value)) <|
  lf (row "L_0_MPTR" 13 0 (printPtr l.memory.l0Mptr.value)) <|
  lf (row "INSTANCE_EVAL_MPTR" 4 0 (printPtr l.memory.instanceEvalMptr.value)) <|
  lf (row "QUOTIENT_EVAL_MPTR" 4 0 (printPtr l.memory.quotientEvalMptr.value)) <|
  lf note19 <|
  lf (row "REVERSED_EVALS_MPTR" 4 0 (printPtr l.memory.reversedEvalsMptr.value)) <|
  lf note20 <|
  lf (row "SELECTOR_ACC_MPTR" 5 0 (hexFilter l.memory.selectorAccMptr)) <|
  lf note21 <|
  lf (row "TRACE_U256_MPTR" 7 0 (hexFilter l.memory.quotientReturnMptr)) <|
  lf (row "QUOTIENT_OUTPUT_MPTR" 3 0 (hexFilter l.memory.quotientReturnMptr)) <|
  lf note23 <|
  lf (row "QUOTIENT_FRAME_BASE" 0 0 (hexFilter ext.frameBase)) <|
  lf (row "QUOTIENT_FRAME_LEN" 0 0 (hexFilter ext.frameLen)) <|
  lf (row "QUOTIENT_OUTPUT_LEN" 0 0 (hexFilter ext.outputLen)) <|
  (row "QUOTIENT_MAGIC" 0 0 (hexPaddedFilter 64 ext.magic))

theorem columns (l : Vm.Plan) (ext : QuotientExternal) :
    Template.columns (context l ext) = rows l ext ++ "\n\n" := by
  delta Template.columns rows
  simp only [context,row,lf,endWord,Bool.false_eq_true,ite_false,
    note0,note1,note12,note19,note20,note21,note23,String.append_assoc,formatLead,combine]

theorem rows_ok (h : Layout l ext) :
    Section (rows l ext).toList ((values l ext).flatMap declaration) (values l ext) := by
  exact note0_ok.lf <|
    (Section.row (x := "VK_MPTR") 15 0 (by decide +kernel) h.vkMptr.printed).lf <|
    note1_ok.lf <|
    (Section.row (x := "CHALLENGE_MPTR") 7 0 (by decide +kernel) h.challengeMptr.printed).lf <|
    (Section.row (x := "THETA_MPTR") 11 0 (by decide +kernel) h.thetaMptr.printed).lf <|
    (Section.row (x := "BETA_MPTR") 12 0 (by decide +kernel) h.betaMptr.printed).lf <|
    (Section.row (x := "GAMMA_MPTR") 11 0 (by decide +kernel) h.gammaMptr.printed).lf <|
    (Section.row (x := "TRASH_CHALLENGE_MPTR") 0 0 (by decide +kernel) h.trashChallengeMptr.printed).lf <|
    (Section.row (x := "Y_MPTR") 15 0 (by decide +kernel) h.yMptr.printed).lf <|
    (Section.row (x := "X_MPTR") 15 0 (by decide +kernel) h.xMptr.printed).lf <|
    (Section.row (x := "X1_MPTR") 14 0 (by decide +kernel) h.x1Mptr.printed).lf <|
    (Section.row (x := "X2_MPTR") 14 0 (by decide +kernel) h.x2Mptr.printed).lf <|
    (Section.row (x := "X3_MPTR") 14 0 (by decide +kernel) h.x3Mptr.printed).lf <|
    (Section.row (x := "X4_MPTR") 14 0 (by decide +kernel) h.x4Mptr.printed).lf <|
    note12_ok.lf <|
    (Section.row (x := "X_N_MPTR") 13 0 (by decide +kernel) h.xNMptr.printed).lf <|
    (Section.row (x := "X_N_MINUS_1_INV_MPTR") 1 0 (by decide +kernel) h.xNMinus1InvMptr.printed).lf <|
    (Section.row (x := "L_LAST_MPTR") 10 0 (by decide +kernel) h.lLastMptr.printed).lf <|
    (Section.row (x := "L_BLIND_MPTR") 9 0 (by decide +kernel) h.lBlindMptr.printed).lf <|
    (Section.row (x := "L_0_MPTR") 13 0 (by decide +kernel) h.l0Mptr.printed).lf <|
    (Section.row (x := "INSTANCE_EVAL_MPTR") 4 0 (by decide +kernel) h.instanceEvalMptr.printed).lf <|
    (Section.row (x := "QUOTIENT_EVAL_MPTR") 4 0 (by decide +kernel) h.quotientEvalMptr.printed).lf <|
    note19_ok.lf <|
    (Section.row (x := "REVERSED_EVALS_MPTR") 4 0 (by decide +kernel) h.reversedEvalsMptr.printed).lf <|
    note20_ok.lf <|
    (Section.row (x := "SELECTOR_ACC_MPTR") 5 0 (by decide +kernel) (Printed.hex h.selectorAccMptr)).lf <|
    note21_ok.lf <|
    (Section.row (x := "TRACE_U256_MPTR") 7 0 (by decide +kernel) (Printed.hex h.quotientReturnMptr)).lf <|
    (Section.row (x := "QUOTIENT_OUTPUT_MPTR") 3 0 (by decide +kernel) (Printed.hex h.quotientReturnMptr)).lf <|
    note23_ok.lf <|
    (Section.row (x := "QUOTIENT_FRAME_BASE") 0 0 (by decide +kernel) (Printed.hex h.frameBase)).lf <|
    (Section.row (x := "QUOTIENT_FRAME_LEN") 0 0 (by decide +kernel) (Printed.hex h.frameLen)).lf <|
    (Section.row (x := "QUOTIENT_OUTPUT_LEN") 0 0 (by decide +kernel) (Printed.hex h.outputLen)).lf <|
    (Section.row (x := "QUOTIENT_MAGIC") 0 0 (by decide +kernel) (Printed.full h.magic))

#assert_axioms columns [propext, Classical.choice, Quot.sound] native []
#assert_axioms rows_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Eval
