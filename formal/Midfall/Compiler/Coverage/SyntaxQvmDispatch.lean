import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmCallbacks
import Midfall.Compiler.Coverage.SyntaxQvmMem
import Midfall.Compiler.Coverage.SyntaxQvmOff

/-! All and only emitted cases are present in the complete switch, in source order. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Qvm

open Midfall Midfall.Generator Midfall.Lowering
open GenAst PlanNew
open Direct (Write)
open Source (Body Toks)
open YulSemantics (Stmt Literal)
open YulSemantics.EVM

set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

open Scope.Grammar (body statement expression braces)
open Backend
open Backend.Lex (Chars)

variable {c : PartialCtx} {p : QuotientProgram} {a : Replies}

open Scope (Cases)

def basic (c : PartialCtx) (p : QuotientProgram) : Cases :=
  entry p.opUsage.pushConst tc.op.pushConst (qArmBodyPushConst c p tc) ++
  entry p.opUsage.pushMemLiteral tc.op.pushMemLiteral (qArmBodyPushMemLiteral c p tc) ++
  entry p.opUsage.pushMemToken tc.op.pushMemToken (qArmBodyPushMemToken c p tc) ++
  entry p.opUsage.pushMemTokenOffset tc.op.pushMemTokenOffset (qArmBodyPushMemTokenOffset c p tc) ++
  entry p.opUsage.add tc.op.add (qArmBodyAdd c p tc) ++
  entry p.opUsage.mul tc.op.mul (qArmBodyMul c p tc) ++
  entry p.opUsage.neg tc.op.neg (qArmBodyNeg c p tc)

def callbacks (p : QuotientProgram) (a : Replies) : Cases :=
  entry (p.opUsage.nativePermutation && a.permutation.length > 0) tc.op.nativePermutation (respond p a.permutation) ++
  entry (p.opUsage.nativeLookup && a.lookup.length > 0) tc.op.nativeLookup (respond p a.lookup)

def folds (c : PartialCtx) (p : QuotientProgram) : Cases :=
  entry p.opUsage.foldMain tc.op.foldMain (qArmBodyFoldMain c p tc) ++
  entry p.opUsage.foldSelector tc.op.foldSelector (qArmBodyFoldSelector c p tc)

theorem basic_eq (c : PartialCtx) (h : Disabled p) :
    qvmOpcodeArms c p templateConstantsDefault.quotientVm = basic c p := by
  delta qvmOpcodeArms
  simp only [h.pushMemU16,h.pushConstU8,
    h.addConstU8,h.mulConstU8,h.addConst,
    h.mulConst,h.addMemU16,h.mulMemU16,
    h.addMulMemMemConstU8,h.addMulConstU8MemU16,h.addMulMemMem,
    h.runAddMulMemMemConstU8,h.runAddMulConstU8MemU16,h.affineSum,
    h.lin7,h.bilin7Row,h.bilin7Pairwise,
    h.modarith7,h.pow5,
    Bool.false_eq_true,ite_false,List.append_nil]
  rfl

theorem arms_eq (c : PartialCtx) (a : Replies) (h : Disabled p) :
    arms c p a = basic c p ++ callbacks p a ++ folds c p := by
  rw [arms,basic_eq c h]
  rfl

theorem branch_text (e : Disabled p) (h : Bounds c p) (v : Valid a) :
    Span (Surface.branchText c p a) (Scope.Grammar.cases (arms c p a)) := by
  rw [arms_eq _ _ e]
  simp only [basic,callbacks,folds,cases_append,← List.append_assoc]
  exact ((((((((((pushConst_text a h).append
      (pushMemLiteral_text a h)).append (pushMemToken_text a h)).append
      (pushMemTokenOffset_text a h)).append (add_text a h)).append (mul_text a h)).append
      (neg_text a c p)).append (permutation_text h v)).append (lookup_text h v)).append
      (main_text a h)).append (selector_text a h)

#assert_axioms basic_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms arms_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms branch_text [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
