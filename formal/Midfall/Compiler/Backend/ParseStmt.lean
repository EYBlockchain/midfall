import Midfall.Compiler.Backend.ParseExpr

/-!
Identifier lists and simple statements, including lookahead. A following
statement cannot start with throwaway tokens that would turn the previous
declaration into an assignment or extend a variable into a call.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Parse

open Midfall Midfall.Lowering YulParse Scope Scope.Grammar
open YulSemantics (Expr Stmt Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table)


def GoodStart (x : String) : Prop :=
  x ≠ "(" ∧ x ≠ "," ∧ x ≠ ":" ∧ x ≠ "case" ∧ x ≠ "default"

def First (x : String) : Prop := x ≠ "}" ∧ GoodStart x

def Follows (ts : Toks) : Prop := ∃ x xs, ts = x :: xs ∧ GoodStart x

theorem follows {x : String} (h : GoodStart x) (xs : Toks) : Follows (x :: xs) :=
  ⟨x,xs,rfl,h⟩

theorem Name.first {x : String} (h : Name x) : First x :=
  ⟨h.ne (by decide),h.ne (by decide),h.ne (by decide),h.ne (by decide),
    h.ne (by decide),h.ne (by decide)⟩

theorem Follows.opening {ts : Toks} (h : Follows ts) : NoStart "(" ts := by
  obtain ⟨_,_,rfl,h⟩ := h
  exact .cons h.1

theorem Follows.comma {ts : Toks} (h : Follows ts) : NoStart "," ts := by
  obtain ⟨_,_,rfl,h⟩ := h
  exact .cons h.2.1

theorem Follows.assign {ts : Toks} (h : Follows ts) : NoStart ":" ts := by
  obtain ⟨_,_,rfl,h⟩ := h
  exact .cons h.2.2.1

theorem Follows.cases {ts : Toks} (h : Follows ts) : NoStart "case" ts := by
  obtain ⟨_,_,rfl,h⟩ := h
  exact .cons h.2.2.2.1

theorem Follows.other {ts : Toks} (h : Follows ts) : NoStart "default" ts := by
  obtain ⟨_,_,rfl,h⟩ := h
  exact .cons h.2.2.2.2

structure StmtOK (s : S) : Prop where
  clean : Clean (statement s)
  lead : ∃ x xs, statement s = x :: xs ∧ First x
  parse : ∀ rest, Follows rest → ∀ fuel, (statement s).length + 1 ≤ fuel →
    parseStmt fuel (statement s ++ rest) = some (s,rest)

structure Statements (a : Body) : Prop where
  clean : Clean (body a)
  parse : ∀ rest fuel, (body a).length + 2 ≤ fuel →
    parseStmts fuel (body a ++ "}" :: rest) = some (a,rest)
  lead : ∀ rest, Follows (body a ++ "}" :: rest)

theorem Statements.empty : Statements [] := by
  refine ⟨by rw [body]; rfl,?_,?_⟩
  · intro rest n hn
    cases n with
    | zero => omega
    | succ n => rw [body,List.nil_append,parseStmts]
  · intro rest
    rw [body,List.nil_append]
    exact follows (by unfold GoodStart; decide) _

theorem Statements.cons {s : S} {a : Body} (hs : StmtOK s) (ha : Statements a) :
    Statements (s :: a) := by
  obtain ⟨x,xs,e,hx⟩ := hs.lead
  have length : 0 < (statement s).length := by rw [e,List.length_cons]; omega
  refine ⟨by rw [body,clean_append]; exact ⟨hs.clean,ha.clean⟩,?_,?_⟩
  · intro rest fuel hn
    cases fuel with
    | zero => omega
    | succ n =>
      rw [body,List.length_append] at hn
      rw [body,List.append_assoc,parseStmts.eq_3 _ _ (by rw [e,List.cons_append]; exact NoStart.cons hx.1),hs.parse _ (ha.lead _) n (by omega)]
      simp only [ha.parse rest n (by omega)]
      rfl
  · intro rest
    rw [body,e,List.cons_append,List.cons_append]
    exact follows hx.2 _

theorem Statements.block {a : Body} (ha : Statements a) (rest : Toks) (n : Nat)
    (hn : (braces (body a)).length + 1 ≤ n) :
    parseBlock n (braces (body a) ++ rest) = some (a,rest) := by
  simp only [braces,List.length_cons,List.length_append,List.length_nil] at hn
  cases n with
  | zero => omega
  | succ n =>
    simp only [braces,List.append_assoc,List.cons_append,List.nil_append,
      parseBlock,ha.parse rest n (by omega)]


structure ListOK (xs : Names) : Prop where
  clean : Clean (names xs)
  lead : ∀ _ : xs ≠ [], ∃ x ts, names xs = x :: ts ∧ Name x
  parse : xs ≠ [] → ∀ rest, NoStart "," rest → ∀ fuel, (names xs).length ≤ fuel →
    identList fuel (names xs ++ rest) = some (xs,rest)

theorem list_ok {xs : Names} (h : ∀ x ∈ xs, Name x) : ListOK xs := by
  induction xs with
  | nil => exact ⟨rfl,fun ne => False.elim (ne rfl),fun ne => False.elim (ne rfl)⟩
  | cons x xs ih =>
    have hx := h _ List.mem_cons_self
    have ht := ih (fun _ hp => h _ (List.mem_cons_of_mem _ hp))
    cases xs with
    | nil =>
      refine ⟨?_,fun _ => ⟨x,[],rfl,hx⟩,?_⟩
      · change Clean [x]
        rw [clean_cons]
        exact ⟨hx.safe,rfl⟩
      · intro _ rest hr n hn
        change 1 ≤ n at hn
        cases n with
        | zero => omega
        | succ n =>
          change identList _ (x :: rest) = _
          rw [identList.eq_3 _ _ _ hr,ite_eq_left hx.1]
    | cons y ys =>
      have he : names (x :: y :: ys) = x :: "," :: names (y :: ys) := by
        simp only [names,List.intersperse]
      refine ⟨?_,fun _ => ⟨x,_,he,hx⟩,?_⟩
      · rw [he,clean_cons,clean_cons]
        exact ⟨hx.safe,rfl,ht.clean⟩
      · intro _ rest hr n hn
        rw [he,List.length_cons,List.length_cons] at hn
        cases n with
        | zero => omega
        | succ n =>
          rw [he,List.cons_append,List.cons_append,identList.eq_2,ite_eq_left hx.1,
            ht.parse (by simp) _ hr n (by omega)]
          rfl


private theorem ordinary {ts : Toks} {x : String} {xs : Toks}
    (he : ts = x :: xs) (h : Name x) (n : Nat) :
    parseStmt (n+1) ts =
      match identList n ts with
      | some (ys, ":" :: "=" :: rest) =>
        (parseExpr n rest).map fun (e,r) => (.assign ys e,r)
      | _ => (parseExpr n ts).map fun (e,r) => (.exprStmt e,r) := by
  subst ts
  rw [parseStmt.eq_13]
  all_goals first
  | rfl
  | intros
    rename_i he
    have hbad := (List.cons.inj he).1
    exact h.ne (by decide) hbad

theorem StmtOK.zero {xs : Names} (h : ListOK xs) (hne : xs ≠ []) :
    StmtOK (.letDecl xs none) := by
  refine ⟨?_,⟨"let",_,statement.eq_3 xs,by unfold First GoodStart; decide⟩,?_⟩
  · rw [statement,clean_cons]
    exact ⟨rfl,h.clean⟩
  intro rest hr n hn
  rw [statement,List.length_cons] at hn
  cases n with
  | zero => omega
  | succ n =>
    rw [statement,List.cons_append,parseStmt,h.parse hne rest hr.comma _ (by omega)]
    cases rest with
    | nil => rfl
    | cons x xs =>
      have hx : x ≠ ":" := fun he => hr.assign xs (by rw [he])
      simp [hx]

theorem StmtOK.init {xs : Names} {e : E} (h : ListOK xs) (hne : xs ≠ []) (he : ExprOK e) :
    StmtOK (.letDecl xs (some e)) := by
  refine ⟨?_,⟨"let",_,statement.eq_4 xs e,by unfold First GoodStart; decide⟩,?_⟩
  · rw [statement,Grammar.assign,clean_cons,clean_append,clean_append]
    exact ⟨rfl,⟨h.clean,rfl⟩,he.clean⟩
  intro rest hr n hn
  simp only [statement,Grammar.assign,List.length_cons,List.length_append,List.length_nil] at hn
  cases n with
  | zero => omega
  | succ n =>
    simp only [statement,Grammar.assign,List.append_assoc,List.cons_append,List.nil_append]
    rw [parseStmt,h.parse hne _ (.cons (by decide)) n (by omega)]
    simp only [he.parse _ hr.opening n (by omega)]
    rfl

theorem StmtOK.assign {xs : Names} {e : E} (h : ListOK xs) (hne : xs ≠ []) (he : ExprOK e) :
    StmtOK (.assign xs e) := by
  obtain ⟨x,ys,ey,hx⟩ := h.lead hne
  have hp : statement (.assign xs e) = x :: (ys ++ [":","="] ++ expression e) := by
    rw [statement,Grammar.assign,ey,List.cons_append,List.cons_append]
  refine ⟨?_,⟨x,_,hp,hx.first⟩,?_⟩
  · rw [statement,Grammar.assign,clean_append,clean_append]
    exact ⟨⟨h.clean,rfl⟩,he.clean⟩
  intro rest hr n hn
  simp only [statement,Grammar.assign,List.length_append,List.length_cons,List.length_nil] at hn
  cases n with
  | zero => omega
  | succ n =>
    have hd := congrArg (· ++ rest) hp
    rw [List.cons_append] at hd
    rw [ordinary hd hx]
    simp only [statement,Grammar.assign,List.append_assoc,List.cons_append,List.nil_append]
    rw [h.parse hne _ (.cons (by decide)) n (by omega)]
    simp only [he.parse _ hr.opening n (by omega)]
    rfl


theorem StmtOK.effect {γ : Ctx} {e t : E} (h : Bound γ) (r : Read γ 0 e t) :
    StmtOK (.exprStmt e) := by
  have he := read h r
  have shape : ∃ x xs, expression e = x :: "(" :: xs ∧ Name x := by
    cases r with
    | call user _ _ _ =>
      rw [expression,List.cons_append,List.cons_append,List.cons_append,List.cons_append]
      exact ⟨_,_,rfl,name_of_safe user⟩
    | builtin =>
      rw [expression,List.cons_append,List.cons_append,List.cons_append,List.cons_append]
      exact ⟨_,_,rfl,name_of_builtin _⟩
  obtain ⟨x,xs,ex,hx⟩ := shape
  refine ⟨by rw [statement]; exact he.clean,
    ⟨x,"(" :: xs,by rw [statement,ex],hx.first⟩,?_⟩
  intro rest hr n hn
  rw [statement] at hn ⊢
  cases n with
  | zero => omega
  | succ n =>
    have len : 2 ≤ (expression e).length := by rw [ex,List.length_cons,List.length_cons]; omega
    have eq := congrArg (· ++ rest) ex
    rw [List.cons_append,List.cons_append] at eq
    rw [ordinary eq hx,he.parse _ hr.opening n (by omega)]
    cases n with
    | zero => omega
    | succ n =>
      rw [eq,identList.eq_3 _ _ _ (NoStart.cons (by decide)),ite_eq_left hx.1]
      rfl

#assert_axioms Statements.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms StmtOK.effect [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Parse
