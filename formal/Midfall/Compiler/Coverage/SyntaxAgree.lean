import Midfall.Compiler.Coverage.SyntaxMapUse

/-! Substitution only observes the named constants permitted by the typing environment. -/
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

variable {ds : Table} {k : Nat} {e : E}

structure Agree (a : Names) (cs ds : Table) : Prop where
  left : Supply a cs
  right : Supply a ds
  equal : ∀ x ∈ a, cs.lookup x = ds.lookup x

theorem Bridge.local_vars (h : Bridge a γ δ) : Local γ.vars :=
  List.all_eq_true.mpr (fun _ hx => h.locals.mem (h.vars hx))

theorem Agree.term (h : Agree a cs ds) (hg : Local γ.vars)
    (he : expr d a γ k e = true) (n : Nat) : inExpr n e cs [] = inExpr n e ds [] := by
  induction d generalizing k e n with
  | zero => cases he
  | succ d ih =>
    cases n with
    | zero => rfl
    | succ n =>
      cases e with
      | lit => rfl
      | var x =>
        rw [expr,decide_eq_true_eq] at he
        have hn : cs.lookup x = ds.lookup x := by
          rcases he.2 with v | v
          · exact (h.left.none (hg.mem v)).trans (h.right.none (hg.mem v)).symm
          · exact h.equal x v.2
        simp [inExpr,Inline.shadowed,hn]
      | builtin op es =>
        rw [expr,Bool.and_eq_true,List.all_eq_true] at he
        rw [inExpr,inExpr]
        exact congrArg (YulSemantics.Expr.builtin op)
          (List.map_congr_left (fun x hx => ih (he.2 x hx) n))
      | call f es =>
        rw [expr,Bool.and_eq_true,List.all_eq_true] at he
        rw [inExpr,inExpr]
        exact congrArg (YulSemantics.Expr.call f)
          (List.map_congr_left (fun x hx => ih (he.2 x hx) n))

theorem Agree.map (h : Agree a cs ds) (hg : Local γ.vars)
    (he : expr expressionAllowance a γ k e = true) : mapExpr cs e = mapExpr ds e :=
  h.term hg he _

def Consistent (a : Names) (cs ds : Table) (d : Nat) :=
  ∀ {γ : Ctx} {b : Body}, Local γ.vars → region d a γ b = true →
    ∀ n, mapRaw n cs b = mapRaw n ds b

theorem Agree.map_line (h : Agree a cs ds) (ih : Consistent a cs ds d)
    (hg : Local γ.vars) (hs : line (region d a) a γ s = true) (n : Nat) :
    mapStmt (mapRaw n cs) cs s = mapStmt (mapRaw n ds) ds s := by
  cases s with
  | block b =>
    rw [mapStmt,mapStmt,ih hg (b := b) hs]
  | funDef f ps rs b =>
    rw [line,Bool.and_eq_true,decide_eq_true_eq] at hs
    rw [mapStmt,mapStmt,ih (γ := γ.fn ps rs) hs.1.2.2.1 hs.2]
  | letDecl xs v =>
    cases v with
    | none => rfl
    | some e =>
      rw [line,Bool.and_eq_true] at hs
      rw [mapStmt,mapStmt,Option.map_some,Option.map_some,h.map hg hs.2]
  | assign xs e =>
    rw [line,Bool.and_eq_true] at hs
    rw [mapStmt,mapStmt,h.map hg hs.2]
  | exprStmt e =>
    rw [mapStmt,mapStmt,h.map hg (e := e) (k := 0) hs]
  | «cond» e b =>
    rw [line,Bool.and_eq_true] at hs
    rw [mapStmt,mapStmt,h.map hg hs.1,ih hg hs.2]
  | «switch» e bs v =>
    simp only [line,Bool.and_eq_true,List.all_eq_true] at hs
    obtain ⟨⟨⟨he,_⟩,hb⟩,hv⟩ := hs
    have hc : bs.map (fun p => (p.1,mapRaw n cs p.2)) =
        bs.map (fun p => (p.1,mapRaw n ds p.2)) :=
      List.map_congr_left (fun p hp => congrArg (Prod.mk p.1) (ih hg (hb p hp) n))
    rw [mapStmt,mapStmt,h.map hg he,hc]
    cases v with
    | none => rfl
    | some b =>
      rw [Option.getD_some] at hv
      rw [Option.map_some,Option.map_some,ih hg hv]
  | «forLoop» i e p b =>
    simp only [line,Bool.and_eq_true] at hs
    obtain ⟨⟨⟨⟨_,hi⟩,he⟩,hp⟩,hb⟩ := hs
    have w := local_bridge (γ := γ) h.left hg
    have fi := (check (w.loop false true) (sh := []) rfl hi).safe
    have hz := (w.afterAll fi).local_vars
    rw [mapStmt,mapStmt,ih (γ := γ.loop false true) hg hi,h.map hz he,
      ih (γ := (γ.afterAll i).loop false) hz hp,ih (γ := (γ.afterAll i).loop true) hz hb]
  | «break» | «continue» | «leave» => rfl

theorem Agree.map_seq (h : Agree a cs ds) (ih : Consistent a cs ds d)
    (hg : Local γ.vars) (hs : seq d a γ b = true) (n : Nat) :
    mapRaw n cs b = mapRaw n ds b := by
  cases n with
  | zero => rfl
  | succ n =>
    unfold seq at hs
    induction b generalizing γ with
    | nil => rfl
    | cons s b ind =>
      rw [spine,Bool.and_eq_true] at hs
      have w := local_bridge (γ := γ) h.left hg
      have fs := (lift_line (nested d a) w (sh := []) rfl hs.1).safe
      rw [raw_cons,raw_cons,h.map_line ih hg hs.1,ind (w.after fs).local_vars hs.2]

theorem Agree.consistent (h : Agree a cs ds) (d : Nat) : Consistent a cs ds d := by
  induction d with
  | zero => intro _ _ _ hs; cases hs
  | succ d ih =>
    intro γ b hg hs n
    rw [region_eq] at hs
    exact h.map_seq ih (γ := γ.enter b) hg hs.2 n

theorem Agree.inline_seq (h : Agree a cs ds) (hg : Local γ.vars)
    (hs : seq d a γ b = true) :
    Inline.inlineContractConstants cs b = Inline.inlineContractConstants ds b := by
  rw [mapSeq_eq h.left hg hs,mapSeq_eq h.right hg hs]
  exact h.map_seq (h.consistent d) hg hs _

#assert_axioms Bridge.local_vars [propext, Classical.choice, Quot.sound] native []
#assert_axioms Agree.term [propext, Classical.choice, Quot.sound] native []
#assert_axioms Agree.map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Agree.map_line [propext, Classical.choice, Quot.sound] native []
#assert_axioms Agree.map_seq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Agree.consistent [propext, Classical.choice, Quot.sound] native []
#assert_axioms Agree.inline_seq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
