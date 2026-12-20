import Midfall.Compiler.Coverage.SyntaxQvmSplit
import Midfall.Compiler.Coverage.SyntaxWeave
import Midfall.Compiler.Coverage.SyntaxQvmPrinted
import Midfall.Compiler.Coverage.SyntaxQvmBranch
import Midfall.Compiler.Coverage.SyntaxQvmPrepare
import Midfall.Compiler.Coverage.SyntaxQvmFinish

/-! Kernel-checked parser equation for both inline and standalone QVM sources. -/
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

open Scope (Ctx Cases Names Prototypes prototypes LiteralOK Labels expressionAllowance)
open Typing

structure Certificate (c : PartialCtx) (p : QuotientProgram) (a : Replies) : Prop where
  active : Active c p a
  bounds : Bounds c p
  valid : Valid a
  pow : c.quotientPow5Helper = false
  limb : c.quotientLimb7Helper = false
  wide : c.quotientWideLimb7Helper = false

theorem typed (h : Active c p a) (hb : Bounds c p) (hv : Valid a) :
    region 63 names root (inner c p a) = true := by
  apply good_all
  · rw [inner,prototypes_append,prototypes_append,prologue_prototypes h.calls,suffix_prototypes]
    rfl
  · rw [inner,List.append_assoc,seq_append,prologue_ok h.calls hb,
      Bool.true_and,prologue_after h.calls,List.cons_append,List.nil_append,seq,spine,
      loop_ok h.unused hb hv,Bool.true_and]
    exact suffix_ok hb hv

theorem block (h : Active c p a) (hb : Bounds c p) (hv : Valid a) :
    Source.block (renderQuotientNumeratorBlock c) = some (inner c p a) :=
  (parsed_body (typed h hb hv)).block (printed h hb hv)

theorem parsed (h : Active c p a) (hb : Bounds c p) (hv : Valid a)
    (hf : c.quotientPow5Helper = false) : Solidity.vmNumerator c = program c p a := by
  rw [Solidity.vmNumerator,hf,block h hb hv]
  rfl

def helper : {s : String // ∀ c : PartialCtx, c.quotientPow5Helper = false →
    c.quotientLimb7Helper = false → c.quotientWideLimb7Helper = false →
    renderQuotientHelpers c = s} := by
  refine ⟨?_,by
    intro c hp hl hw
    delta renderQuotientHelpers
    simp only [hp,hl,hw,Bool.false_eq_true,ite_false,String.append_empty]
    rfl⟩

theorem helpers_text (hp : c.quotientPow5Helper = false) (hl : c.quotientLimb7Helper = false)
    (hw : c.quotientWideLimb7Helper = false) :
    Piece ((renderQuotientHelpers c).toList ++ ['\n']) (body (emitQuotientHelpersAt false)) := by
  rw [helper.property _ hp hl hw]
  simp only [helper,Text.literalChars]
  exact literal (by decide +kernel)

theorem program_text (h : Active c p a) (hb : Bounds c p) (hv : Valid a)
    (hp : c.quotientPow5Helper = false) (hl : c.quotientLimb7Helper = false)
    (hw : c.quotientWideLimb7Helper = false) :
    Piece (renderQuotientHelpers c ++ renderQuotientNumeratorBlock c).toList
      (body (Solidity.vmNumerator c)) := by
  rw [parsed h hb hv hp,program,Envelope.body_append,body,body,List.append_nil,
    statement,String.toList_append]
  obtain ⟨d,hd,ht⟩ := shifted h hb hv
  rw [hd,show '\n' :: d = ['\n'] ++ d from rfl,← List.append_assoc]
  exact (helpers_text hp hl hw).append ht

theorem program_ok (h : Active c p a) (hb : Bounds c p) (hv : Valid a)
    (hp : c.quotientPow5Helper = false) :
    seq 63 names root (Solidity.vmNumerator c) = true := by
  rw [parsed h hb hv hp,program,seq_append]
  have start : seq 63 names root (emitQuotientHelpersAt false) = true := by decide +kernel
  rw [start,Bool.true_and,seq,spine,line]
  exact Bool.and_eq_true_iff.mpr ⟨typed h hb hv,rfl⟩

theorem program_sig (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    prototypes (program c p a) = signatures := rfl

theorem program_decl (c : PartialCtx) (p : QuotientProgram) (a : Replies) :
    declared (program c p a) = [] := rfl

#assert_axioms typed [propext, Classical.choice, Quot.sound] native []
#assert_axioms block [propext, Classical.choice, Quot.sound] native []
#assert_axioms parsed [propext, Classical.choice, Quot.sound] native []
#assert_axioms helpers_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms program_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms program_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms program_sig [propext, Classical.choice, Quot.sound] native []
#assert_axioms program_decl [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
