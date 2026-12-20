import Midfall.Compiler.Backend.ParseStmt

/-!
Round-trip lemmas for compound Yul statements. The fuel bound is the
number of printed tokens plus the block parser's existing one-step margin.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Parse

open Midfall Midfall.Lowering YulParse Scope Scope.Grammar
open YulSemantics (Expr Stmt Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table)


theorem braces_clean {ts : Toks} (h : Clean ts) : Clean (braces ts) := by
  rw [braces,clean_append,clean_cons]
  exact ⟨⟨rfl,h⟩,rfl⟩

theorem braces_start {x : String} (h : "{" ≠ x) (ts rest : Toks) :
    NoStart x (braces ts ++ rest) := by
  rw [braces,List.cons_append,List.cons_append]
  exact .cons h

theorem StmtOK.block {a : Body} (h : Statements a) : StmtOK (.block a) := by
  refine ⟨?_,?_,?_⟩
  · rw [statement]
    exact braces_clean h.clean
  · rw [statement,braces,List.cons_append]
    exact ⟨_,_,rfl,by unfold First GoodStart; decide⟩
  intro rest _ n hn
  simp only [statement,braces,List.length_append,List.length_cons,List.length_nil] at hn
  cases n with
  | zero => omega
  | succ n =>
    simp only [statement,braces,List.append_assoc,List.cons_append,List.nil_append]
    rw [parseStmt.eq_2,h.parse rest n (by omega)]
    rfl

theorem StmtOK.cond {e : E} {a : Body} (h : ExprOK e) (ha : Statements a) :
    StmtOK (.cond e a) := by
  refine ⟨?_,?_,?_⟩
  · rw [statement,clean_append,clean_cons]
    exact ⟨⟨rfl,h.clean⟩,braces_clean ha.clean⟩
  · rw [statement,List.cons_append]
    exact ⟨_,_,rfl,by unfold First GoodStart; decide⟩
  intro rest _ n hn
  simp only [statement,List.length_append,List.length_cons] at hn
  cases n with
  | zero => omega
  | succ n =>
    rw [statement,List.append_assoc,List.cons_append,parseStmt.eq_7,
      h.parse _ (braces_start (by decide) _ _) n (by omega)]
    simp only [ha.block rest n (by omega)]
    rfl

theorem StmtOK.loop {e : E} {a i p : Body} (hi : Statements i) (h : ExprOK e)
    (hp : Statements p) (ha : Statements a) : StmtOK (.forLoop i e p a) := by
  refine ⟨?_,?_,?_⟩
  · simp only [statement,clean_append,clean_cons]
    exact ⟨⟨⟨⟨rfl,braces_clean hi.clean⟩,h.clean⟩,braces_clean hp.clean⟩,braces_clean ha.clean⟩
  · simp only [statement,List.cons_append]
    exact ⟨_,_,rfl,by unfold First GoodStart; decide⟩
  intro rest _ n hn
  simp only [statement,List.length_append,List.length_cons] at hn
  cases n with
  | zero => omega
  | succ n =>
    simp only [statement,List.append_assoc,List.cons_append]
    rw [parseStmt.eq_9,hi.block _ n (by omega)]
    simp only [h.parse _ (braces_start (by decide) _ _) n (by omega),
      hp.block _ n (by omega),ha.block _ n (by omega)]
    rfl


structure CasesOK (cs : Cases) (d : Option Body) : Prop where
  clean : Clean (cases cs ++ otherwise d)
  lead : ∀ rest, Follows rest → NoStart "(" ((cases cs ++ otherwise d) ++ rest)
  parse : ∀ rest, Follows rest → ∀ n, (cases cs ++ otherwise d).length + 1 ≤ n →
    parseCases n ((cases cs ++ otherwise d) ++ rest) = some (cs,d,rest)

theorem CasesOK.empty {d : Option Body} (h : Statements (d.getD [])) : CasesOK [] d := by
  cases d with
  | none =>
    refine ⟨by rw [cases,otherwise]; rfl,?_,?_⟩
    · intro rest hr
      rw [cases,otherwise,List.nil_append,List.nil_append]
      exact hr.opening
    intro rest hr n hn
    cases n with
    | zero => omega
    | succ n =>
      rw [cases,otherwise,List.nil_append,List.nil_append]
      exact parseCases.eq_4 _ n (fun _ _ => hr.cases _) hr.other
  | some a =>
    change Statements a at h
    refine ⟨?_,?_,?_⟩
    · rw [cases,otherwise,List.nil_append,clean_cons]
      exact ⟨rfl,braces_clean h.clean⟩
    · intro rest _
      rw [cases,otherwise,List.nil_append,List.cons_append]
      exact .cons (by decide)
    intro rest _ n hn
    rw [cases,otherwise,List.nil_append,List.length_cons] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [cases,otherwise,List.nil_append,List.cons_append,parseCases.eq_3,h.block rest n (by omega)]
      rfl

theorem CasesOK.cons {cs : Cases} {d : Option Body} {l : Literal} {a : Body}
    (hl : LiteralOK l) (ha : Statements a) (h : CasesOK cs d) :
    CasesOK ((l,a)::cs) d := by
  refine ⟨?_,?_,?_⟩
  · rw [cases,List.append_assoc,clean_append,clean_append,
      clean_cons,clean_cons]
    exact ⟨⟨⟨rfl,(lit_token hl).2.1,rfl⟩,braces_clean ha.clean⟩,h.clean⟩
  · intro rest _
    simp only [cases,List.cons_append]
    exact .cons (by decide)
  intro rest hr n hn
  simp only [cases,List.length_append,List.length_cons,List.length_nil] at hn
  cases n with
  | zero => omega
  | succ n =>
    rw [cases,List.append_assoc _ (cases cs),List.append_assoc,List.append_assoc,
      List.cons_append,List.cons_append,List.nil_append]
    rw [parseCases.eq_2,(lit_token hl).1,ha.block _ n (by omega)]
    simp only [h.parse rest hr n (by rw [List.length_append]; omega)]
    rfl

theorem StmtOK.switch {e : E} {cs : Cases} {d : Option Body} (h : ExprOK e)
    (hc : CasesOK cs d) : StmtOK (.switch e cs d) := by
  refine ⟨?_,?_,?_⟩
  · rw [statement,List.append_assoc,clean_append,clean_cons]
    exact ⟨⟨rfl,h.clean⟩,hc.clean⟩
  · simp only [statement,List.cons_append]
    exact ⟨_,_,rfl,by unfold First GoodStart; decide⟩
  intro rest hr n hn
  rw [statement,List.append_assoc,List.length_append,List.length_cons] at hn
  cases n with
  | zero => omega
  | succ n =>
    rw [statement,List.append_assoc _ (cases cs),List.append_assoc,List.cons_append,
      parseStmt.eq_8,h.parse _ (hc.lead _ hr) n (by omega)]
    simp only [hc.parse rest hr n (by omega)]
    rfl


theorem StmtOK.function {f : String} {ps rs : Names} {a : Body} (hf : Name f)
    (hp : ListOK ps) (hr : ListOK rs) (ha : Statements a) : StmtOK (.funDef f ps rs a) := by
  refine ⟨?_,?_,?_⟩
  · simp only [statement,clean_append,clean_cons]
    refine ⟨⟨⟨⟨⟨rfl,hf.safe,rfl,rfl⟩,hp.clean⟩,⟨rfl,rfl⟩⟩,?_⟩,braces_clean ha.clean⟩
    split
    · rfl
    · rw [clean_append]
      exact ⟨rfl,hr.clean⟩
  · simp only [statement,List.cons_append]
    exact ⟨_,_,rfl,by unfold First GoodStart; decide⟩
  intro rest _ n hn
  simp only [statement,List.length_append,List.length_cons,List.length_nil] at hn
  cases n with
  | zero => omega
  | succ n =>
    simp only [statement,List.append_assoc,List.cons_append,List.nil_append]
    have block := ha.block rest n (by omega)
    by_cases hps : ps = []
    · subst ps
      rw [show names [] = [] from rfl,List.nil_append]
      by_cases hrs : rs = []
      · subst rs
        rw [List.isEmpty_nil,ite_eq_left (show true = true from rfl),List.nil_append,parseStmt.eq_4 _ _ _
          (fun xs => braces_start (by decide) _ _ _),block]
        rfl
      · simp only [List.isEmpty_iff,hrs,ite_false,List.length_cons,List.length_nil,
          List.length_append] at hn ⊢
        rw [List.cons_append,List.cons_append,
          parseStmt.eq_3,hr.parse hrs _ (braces_start (by decide) _ _) n (by omega)]
        simp only [block]
        rfl
    · have noClose (rest : Toks) : NoStart ")" (names ps ++ rest) := by
        obtain ⟨x,xs,eq,hx⟩ := hp.lead hps
        rw [eq,List.cons_append]
        exact .cons (hx.ne (by decide))
      rw [parseStmt.eq_5 _ _ _ (noClose _),hp.parse hps _ (.cons (by decide)) n (by omega)]
      by_cases hrs : rs = []
      · subst rs
        rw [List.isEmpty_nil,ite_eq_left (show true = true from rfl),List.nil_append]
        change (parseBlock n (braces (body a) ++ rest)).map
          (fun x => (Stmt.funDef f ps [] x.1,x.2)) = _
        rw [block]
        rfl
      · simp only [List.isEmpty_iff,hrs,ite_false,List.length_cons,List.length_nil,
          List.length_append] at hn ⊢
        simp only [List.cons_append,
          hr.parse hrs _ (braces_start (by decide) _ _) n (by omega),block]
        rfl

theorem StmtOK.break : StmtOK .break := by
  refine ⟨by rw [statement]; rfl,?_,?_⟩
  · rw [statement]
    exact ⟨_,_,rfl,by unfold First GoodStart; decide⟩
  intro rest _ n hn
  cases n with
  | zero => omega
  | succ n => rw [statement,List.cons_append,List.nil_append,parseStmt]

theorem StmtOK.continue : StmtOK .continue := by
  refine ⟨by rw [statement]; rfl,?_,?_⟩
  · rw [statement]
    exact ⟨_,_,rfl,by unfold First GoodStart; decide⟩
  intro rest _ n hn
  cases n with
  | zero => omega
  | succ n => rw [statement,List.cons_append,List.nil_append,parseStmt]

theorem StmtOK.leave : StmtOK .leave := by
  refine ⟨by rw [statement]; rfl,?_,?_⟩
  · rw [statement]
    exact ⟨_,_,rfl,by unfold First GoodStart; decide⟩
  intro rest _ n hn
  cases n with
  | zero => omega
  | succ n => rw [statement,List.cons_append,List.nil_append,parseStmt]

#assert_axioms StmtOK.switch [propext, Classical.choice, Quot.sound] native []
#assert_axioms StmtOK.function [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Parse
