import Midfall.Compiler.Coverage.SyntaxQvm
import Midfall.Compiler.Coverage.SyntaxQvmUsage
import Midfall.Compiler.Coverage.SyntaxEnvelope

/-! Use the nontracing opcode subset and default fixed template constants. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Qvm

open Midfall Midfall.Generator Midfall.Lowering
open GenAst PlanNew
open Direct (Write)
open Source (Body Toks)
open YulSemantics (Stmt Literal)
open YulSemantics.EVM

set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

variable {c : PartialCtx} {p : QuotientProgram} {a : Replies}

structure Bounds (c : PartialCtx) (p : QuotientProgram) : Prop where
  first : p.constMptr < 2^256
  next : p.programMptr < 2^256
  acc : p.evalNumerMptr < 2^256
  selector : c.simpleSelectorCols.length * 32 < 2^256
  max : p.selectorMaxPower + 1 < 2^256
  powers : p.selectorPowerMptr < 2^256
  len : p.len < 2^256
  stack : p.stackMptr < 2^256
  top : p.guards.stackLast < 2^256
  slots : p.guards.constMax < 2^256
  count : p.guards.numSelectorBuckets < 2^256
  tails : ∀ u ∈ p.selectorTailUpdates, u.selectorOffset < 2^256 ∧ u.powerOffset < 2^256

structure Active (c : PartialCtx) (p : QuotientProgram) (a : Replies) : Prop where
  program : c.quotientProgram = some p
  constants : c.templateConstants = templateConstantsDefault
  trace : c.trace = false
  calls : Match c a
  unused : Disabled p

private theorem empty_for {α : Type} (f : α → JinjaLoop → String) :
    jinjaFor [] f = "" := rfl

def surface : {f : PartialCtx → QuotientProgram → Replies → String //
    ∀ c p a, Active c p a → renderQuotientNumeratorBlock c = f c p a} := by
  refine ⟨?_,by
    intro c p a h
    delta renderQuotientNumeratorBlock
    simp only [h.program,h.constants,h.trace,h.calls.inlines,h.calls.identity,
      h.calls.permutation,h.calls.lookup,h.calls.post,List.length_map,List.length_nil,
      h.unused.pushMemU16,h.unused.pushConstU8,h.unused.addConstU8,
      h.unused.mulConstU8,h.unused.addConst,h.unused.mulConst,
      h.unused.addMemU16,h.unused.mulMemU16,h.unused.addMulMemMemConstU8,
      h.unused.addMulConstU8MemU16,h.unused.addMulMemMem,h.unused.runAddMulMemMemConstU8,
      h.unused.runAddMulConstU8MemU16,h.unused.affineSum,h.unused.lin7,
      h.unused.bilin7Row,h.unused.bilin7Pairwise,h.unused.modarith7,
      h.unused.pow5,
      Bool.false_eq_true,ite_false,empty_for,String.append_empty,Bool.false_or,Bool.and_false,
      Nat.lt_irrefl,decide_false]
    rfl⟩

#assert_axioms surface [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Qvm
