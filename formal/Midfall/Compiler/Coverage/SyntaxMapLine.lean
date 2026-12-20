import Midfall.Compiler.Coverage.SyntaxMapRaw

/-! Resolve statement operands, switch cases and loop shadows independently of the enclosing shadow list. -/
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

variable {d n : Nat}

theorem map_line (ih : MapScan d a) (h : Bridge a γ δ) (hl : Local sh)
    (hs : line (region d a) a γ s = true) (n : Nat) :
    (step n δ.constants sh s).1 = mapStmt (mapRaw n δ.constants) δ.constants s := by
  cases s with
  | block b =>
    exact congrArg YulSemantics.Stmt.block (ih n h hl (b := b) hs)
  | funDef f ps rs b =>
    rw [line,Bool.and_eq_true,decide_eq_true_eq] at hs
    have fresh := hs.1.2.2.1
    have hp : Local (sh ++ ps ++ rs) := by rw [List.append_assoc]; exact hl.append fresh
    exact congrArg (YulSemantics.Stmt.funDef f ps rs) (ih (δ := δ.fn ps rs) n (h.fn fresh) hp hs.2)
  | «switch» e bs v =>
    simp only [line,Bool.and_eq_true,List.all_eq_true] at hs
    obtain ⟨⟨_,hc⟩,ho⟩ := hs
    have hz : branches n δ.constants sh bs = bs.map (fun p => (p.1,mapRaw n δ.constants p.2)) := by
      apply List.map_congr_left
      intro p hp
      exact congrArg (Prod.mk p.1) (ih n h hl (hc p hp))
    cases v with
    | none => simp only [step,Inline.inlineStmtStep,rezip,hz,mapStmt,mapExpr,raw_expr h.supply hl,
        Option.map_none]
    | some b =>
      have hd := ih n h hl ho
      rw [Option.getD_some] at hd
      simp only [step,Inline.inlineStmtStep,rezip,hz,mapStmt,mapExpr,raw_expr h.supply hl,
        Option.map_some,hd]
  | «forLoop» i e p b =>
    simp only [line,Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨_,hi⟩,_⟩,hp⟩,hb⟩ := hs
    have hi' := h.loop false true
    have fi := (check hi' hl hi).safe
    have locals := hl.append fi
    have wi := h.afterAll fi
    have wp := ih n (wi.loop false false) locals hp
    have wb := ih n (wi.loop true false) locals hb
    have w0 := ih n hi' hl hi
    simp only [Ctx.loop,Backend.Lex.const_after] at wp wb w0
    simp only [step,Inline.inlineStmtStep,mapStmt,mapExpr,bound_scan]
    rw [w0,wp,wb,raw_expr h.supply locals]
  | «cond» e b =>
    rw [line,Bool.and_eq_true] at hs
    simp only [step,Inline.inlineStmtStep,mapStmt,mapExpr,raw_expr h.supply hl,ih n h hl hs.2]
  | letDecl xs v =>
    cases v <;> simp only [step,Inline.inlineStmtStep,mapStmt,mapExpr,raw_expr h.supply hl,
      Option.map_none,Option.map_some]
  | assign xs e | exprStmt e =>
    simp only [step,Inline.inlineStmtStep,mapStmt,mapExpr,raw_expr h.supply hl]
  | «break» | «continue» | «leave» => rfl

#assert_axioms map_line [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
