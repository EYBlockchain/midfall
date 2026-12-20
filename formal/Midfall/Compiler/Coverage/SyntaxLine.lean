import Midfall.Compiler.Coverage.SyntaxSwitch

/-! Lift the name-environment relation through every statement form, including loop scopes. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

variable {d : Nat}

theorem lift_line (ih : Nested d a) (h : Bridge a γ δ) (hl : Local sh)
    (hs : line (region d a) a γ s = true) : LineCheck d δ sh s := by
  cases s with
  | «switch» _ _ _ => exact switches ih h hl hs
  | block b =>
    have hb := ih h hl (b := b) hs
    exact ⟨rfl,hb.done,hb.ok⟩
  | funDef f ps rs b =>
    rw [line,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨⟨hi,hf,hn⟩,hb⟩ := hs
    have hp : Local (sh ++ ps ++ rs) := by rw [List.append_assoc]; exact hl.append hn.1
    have hr := ih (h.fn hn.1) hp hb
    refine ⟨hn.1,hr.done,?_⟩
    rw [step,Inline.inlineStmtStep,lineCheck,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨rfl,rfl,rfl,h.initFlag.trans hi,h.funs f _ hf,h.fresh hn⟩,hr.ok⟩
  | letDecl xs v =>
    cases v with
    | none =>
      rw [line,decide_eq_true_eq] at hs
      refine ⟨hs.2.1,rfl,?_⟩
      rw [step,Inline.inlineStmtStep,Option.map_none,lineCheck,decide_eq_true_eq]
      exact ⟨rfl,hs.1,h.fresh hs.2⟩
    | some e =>
      rw [line,Bool.and_eq_true,decide_eq_true_eq] at hs
      refine ⟨hs.1.2.1,rfl,?_⟩
      rw [step,Inline.inlineStmtStep,Option.map_some,lineCheck,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨⟨rfl,hs.1.1,h.fresh hs.1.2⟩,use h hl hs.2⟩
  | assign xs e =>
    rw [line,Bool.and_eq_true,decide_eq_true_eq] at hs
    refine ⟨h.targets_local hs.1,rfl,?_⟩
    rw [step,Inline.inlineStmtStep,lineCheck,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨rfl,h.targets hs.1⟩,use h hl hs.2⟩
  | «cond» e b =>
    rw [line,Bool.and_eq_true] at hs
    have hb := ih h hl hs.2
    refine ⟨rfl,hb.done,?_⟩
    rw [step,Inline.inlineStmtStep,lineCheck,Bool.and_eq_true]
    exact ⟨use h hl hs.1,hb.ok⟩
  | «forLoop» i e p b =>
    simp only [line,Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨hn,hi⟩,he⟩,hp⟩,hb⟩ := hs
    have wi := ih (h.loop false true) hl hi
    have h' := h.afterAll wi.safe
    have hl' : Local (sh ++ (inlineScan d δ.constants sh i).blks.flatMap boundOf) := by
      rw [bound_scan]
      exact hl.append wi.safe
    have wp := ih (h'.loop false false) hl' hp
    have wb := ih (h'.loop true false) hl' hb
    refine ⟨rfl,?_,?_⟩
    · simp only [step,Inline.inlineStmtStep,Bool.or_eq_false_iff]
      have wd := wp.done
      have wd' := wb.done
      simp only [Ctx.loop,Backend.Lex.const_after] at wd wd'
      exact ⟨⟨wi.done,wd⟩,wd'⟩
    · simp only [step,Inline.inlineStmtStep,lineCheck,Bool.and_eq_true]
      have we := use h' hl' he
      have wpo := wp.ok
      have wbo := wb.ok
      simp only [Ctx.loop,Backend.Lex.const_after] at wpo wbo ⊢
      rw [Backend.Lex.const_after] at we
      exact ⟨⟨⟨⟨hn,wi.ok⟩,we⟩,wpo⟩,wbo⟩
  | exprStmt e => exact ⟨rfl,rfl,use h hl (e := e) (k := 0) hs⟩
  | «break» | «continue» => exact ⟨rfl,rfl,h.loopFlag.trans hs⟩
  | «leave» => exact ⟨rfl,rfl,h.funFlag.trans hs⟩

#assert_axioms lift_line [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
