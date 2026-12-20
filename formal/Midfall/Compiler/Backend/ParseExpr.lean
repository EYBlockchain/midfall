import Midfall.Compiler.Backend.ParseWords

/-!
Scope-correct expressions round trip through the fuel parser. The parser
can retain any suffix that cannot extend the expression with arguments.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Parse

open Midfall Midfall.Lowering YulParse Scope Scope.Grammar
open YulSemantics (Expr Stmt Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Table)


def NoStart (t : String) (ts : Toks) : Prop := ∀ us, ts ≠ t :: us

theorem NoStart.cons {t u : String} {xs : Toks} (h : u ≠ t) : NoStart t (u :: xs) :=
  fun _ he => h (List.cons.inj he).1

structure ExprOK (e : E) : Prop where
  clean : Clean (expression e)
  lead : ∃ x xs, expression e = x :: xs ∧ x ≠ ")"
  parse : ∀ rest, NoStart "(" rest → ∀ fuel, (expression e).length ≤ fuel →
    parseExpr fuel (expression e ++ rest) = some (e,rest)

theorem ExprOK.literal {l : Literal} (h : LiteralOK l) : ExprOK (.lit l) := by
  obtain ⟨hl,hs,hn⟩ := lit_token h
  refine ⟨by rw [expression]; simp only [clean_cons,hs,clean_nil,and_self],
    ⟨_,_,expression.eq_1 l,hn⟩,?_⟩
  intro rest hr n hf
  rw [expression] at hf ⊢
  cases n with
  | zero => contradiction
  | succ n =>
    rw [List.cons_append,List.nil_append,parseExpr.eq_4 _ _ _ (fun _ => hr _) hr,hl]

theorem ExprOK.variable {x : String} (h : Name x) : ExprOK (.var x) := by
  refine ⟨by rw [expression]; simp only [clean_cons,h.safe,clean_nil,and_self],
    ⟨x,[],by rw [expression],h.ne (by decide)⟩,?_⟩
  intro rest hr n hf
  rw [expression] at hf ⊢
  cases n with
  | zero => contradiction
  | succ n =>
    rw [List.cons_append,List.nil_append,parseExpr.eq_4 _ _ _ (fun _ => hr _) hr,h.noLit]
    simp only [h.1,ite_true]

private theorem args_clean (es : List E) (h : ∀ e ∈ es, ExprOK e) :
    Clean (arguments es) := by
  induction es with
  | nil => rw [arguments]; exact clean_nil
  | cons e es ih =>
    rw [arguments,clean_append]
    refine ⟨(h _ List.mem_cons_self).clean,?_⟩
    split
    · exact clean_nil
    · rw [clean_cons]
      exact ⟨rfl,ih (fun _ he => h _ (List.mem_cons_of_mem _ he))⟩

private theorem parse_args {es : List E} (h : ∀ e ∈ es, ExprOK e) (ne : es ≠ [])
    (rest : Toks) (fuel : Nat) (hf : (arguments es).length + 1 ≤ fuel) :
    parseArgs fuel (arguments es ++ ")" :: rest) = some (es,rest) := by
  induction es generalizing fuel with
  | nil => contradiction
  | cons e es ih =>
    have he := h _ List.mem_cons_self
    have ht : ∀ x ∈ es, ExprOK x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [arguments] at hf ⊢
      cases es with
      | nil =>
        simp only [List.isEmpty_nil,ite_true,List.append_nil] at hf ⊢
        rw [parseArgs,he.parse _ (.cons (by decide)) _ (by omega)]
        rfl
      | cons a es =>
        simp only [List.isEmpty_cons,Bool.false_eq_true,ite_false,List.length_append,
          List.length_cons,List.append_assoc,List.cons_append] at hf ⊢
        rw [parseArgs,he.parse _ (.cons (by decide)) _ (by omega)]
        simp only [ih ht (by simp) fuel (by omega)]
        rfl


theorem ExprOK.ofCall {e : E} {f : String} {es : List E} (h : Name f)
    (call : mkCall f es = e) (print : expression e = [f,"("] ++ arguments es ++ [")"])
    (args : ∀ a ∈ es, ExprOK a) : ExprOK e := by
  refine ⟨?_,⟨f,"(" :: (arguments es ++ [")"]),?_,h.ne (by decide)⟩,?_⟩
  · rw [print,clean_append,clean_append,clean_cons]
    exact ⟨⟨⟨h.safe,rfl⟩,args_clean _ args⟩,rfl⟩
  · rw [print]; rfl
  intro rest _ fuel hf
  rw [print] at hf ⊢
  simp only [List.length_append,List.length_cons,List.length_nil,List.append_assoc,
    List.cons_append,List.nil_append] at hf ⊢
  cases fuel with
  | zero => omega
  | succ fuel =>
    cases es with
    | nil =>
      rw [arguments,List.nil_append,parseExpr.eq_2,h.noLit]
      simp only [h.1,ite_true,call]
    | cons e es =>
      have noClose : NoStart ")" (arguments (e :: es) ++ ")" :: rest) := by
        obtain ⟨x,xs,he,hx⟩ := (args _ List.mem_cons_self).lead
        rw [arguments,he,List.cons_append,List.cons_append]
        exact .cons hx
      rw [parseExpr.eq_3 _ _ _ noClose,h.noLit]
      simp only [h.1,ite_true,parse_args args (by simp) rest fuel (by omega)]
      simp only [Option.map_some,call]

theorem unpair {α β : Type} {p : α → Prop} {xs : List α} {ys : List β}
    (sz : xs.length = ys.length) (ih : ∀ x ∈ xs.zip ys, p x.1) :
    ∀ x ∈ xs, p x := by
  intro x hx
  rw [← List.map_fst_zip (Nat.le_of_eq sz)] at hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact ih _ hy

theorem read {γ : Ctx} {e t : E} {k : Nat} (h : Bound γ) (r : Read γ k e t) :
    ExprOK e := by
  induction r with
  | literal ok => exact .literal ok
  | «variable» live _ => exact .variable (h.mem _ live)
  | «constant» _ found _ => exact .variable (h.known _ (lookup found))
  | builtin _ sz _ ih =>
    exact .ofCall (name_of_builtin _) (builtin_call _ _) (by rw [expression]) (unpair sz ih)
  | call user _ sz _ ih =>
    exact .ofCall (name_of_safe user) (no_builtin user _) (by rw [expression]) (unpair sz ih)

#assert_axioms read [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Parse
