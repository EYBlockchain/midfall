import Midfall.Compiler.Coverage.SyntaxPrinted
import Midfall.Compiler.Scope.Proof

/-! Printing expressions and tuples is faithful on all well-bound source expressions. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Print

open Midfall Midfall.Generator
open Scope Scope.Grammar Backend
open Source (Body Table Toks)
open Backend.Lex (Chars)
open YulSemantics (Stmt Literal ppExpr ppExprs ppStmts ppStmt ppLiteral ppCases pad)
open YulSemantics.EVM

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {d i : Nat} {cs ds : Chars} {s t x : String} {ts us ws : Toks}
  {e : E} {es : List E} {b : Body} {l : Literal} {xs : Names}


variable {γ : Ctx} {n : Nat} {tgt : E}

def Words (xs : Names) := ∀ x ∈ xs, Grammar.Word x
instance (xs : Names) : Decidable (Words xs) := by unfold Words; infer_instance

structure Spelling (γ : Ctx) : Prop where
  constants : Words (γ.constants.map Prod.fst)
  live : Words γ.vars
  functions : Words (γ.functions.map Prod.fst)

theorem Spelling.root {cs : Table} (hc : Scope.Constants cs) (hx : Words xs) :
    Spelling (.root cs xs) := by
  refine ⟨?_,hx,by simp [Words,Ctx.root]⟩
  intro x hm
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
  exact name (hc.2 p hp).1

theorem Words.lookup {α : Type} {cs : List (String × α)} {v : α}
    (h : Words (cs.map Prod.fst)) (he : cs.lookup x = some v) : Grammar.Word x := by
  obtain ⟨head,tail,rfl,_⟩ := List.lookup_eq_some_iff.mp he
  exact h _ (List.mem_map.mpr ⟨_,List.mem_append_right _ List.mem_cons_self,rfl⟩)

theorem Words.append {ys : Names} (a : Words xs) (b : Words ys) : Words (xs ++ ys) :=
  List.forall_mem_append.mpr ⟨a,b⟩

theorem fresh (hf : γ.Fresh xs) : Words xs := fun _ hx => name (hf.2 _ hx).1

theorem comma : Lead ", " [","] :=
  gap (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem tuple (hx : Words xs) : Pending (String.intercalate ", " xs) (names xs) := by
  induction xs with
  | nil => exact empty.pending
  | cons x xs ih =>
    have hh := word (hx x List.mem_cons_self)
    have ht := ih (fun _ h => hx _ (List.mem_cons_of_mem x h))
    cases xs with
    | nil => rw [String.intercalate_singleton]; exact hh
    | cons y ys =>
      rw [String.intercalate_cons_cons]
      exact (hh.close comma).prefix ht

def Expression (e : E) := Pending (ppExpr opName e) (Grammar.expression e)

theorem args (h : ∀ e ∈ es, Expression e) :
    Pending (ppExprs opName es) (arguments es) := by
  induction es with
  | nil => exact empty.pending
  | cons e es ih =>
    have hh := h _ List.mem_cons_self
    have ht := ih (fun _ he => h _ (List.mem_cons_of_mem e he))
    cases es with
    | nil =>
      simp only [ppExprs,arguments,List.isEmpty_nil,ite_true,List.append_nil]
      exact hh
    | cons y ys =>
      simp only [ppExprs,arguments,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte]
      have q := ((show Pending _ _ from hh).close comma).prefix ht
      rw [List.append_assoc] at q
      exact q

theorem invocation (hx : Grammar.Word x) (h : ∀ e ∈ es, Expression e) :
    Full (x ++ "(" ++ ppExprs opName es ++ ")") ([x,"("] ++ arguments es ++ [")"]) := by
  have l : Lead "(" ["("] := gap (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have r : Lead ")" [")"] := gap (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact (((word hx).close l).prefix (args h)).close r

theorem left_zip {α β : Type} {xs : List α} {ys : List β} {P : α → Prop}
    (hl : xs.length = ys.length) (hp : ∀ p ∈ xs.zip ys, P p.1) : ∀ x ∈ xs, P x := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      exact List.forall_mem_cons.mpr
        ⟨hp _ List.mem_cons_self,ih (Nat.succ.inj hl) (fun _ h => hp _ (List.mem_cons_of_mem _ h))⟩

theorem from_read (h : Read γ n e tgt) (hv : Spelling γ) : Expression e := by
  induction h with
  | literal hl => exact literal_word hl
  | «variable» hx _ => exact word (hv.live _ hx)
  | «constant» _ hf _ => exact word (hv.constants.lookup hf)
  | @builtin op es ts k _ hs _ ih =>
    rw [Expression,ppExpr,Grammar.expression]
    exact (invocation (operator op) (left_zip hs ih)).pending
  | call hf _ hs _ ih =>
    rw [Expression,ppExpr,Grammar.expression]
    exact (invocation (name hf) (left_zip hs ih)).pending

#assert_axioms tuple [propext, Classical.choice, Quot.sound] native []
#assert_axioms args [propext, Classical.choice, Quot.sound] native []
#assert_axioms invocation [propext, Classical.choice, Quot.sound] native []
#assert_axioms from_read [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Print
