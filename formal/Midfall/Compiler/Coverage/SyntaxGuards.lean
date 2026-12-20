import Midfall.Compiler.Coverage.SyntaxWriteLines

/-! Guard stores and their zero-test rows lex and resolve in any local scope. -/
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

variable {d i : Nat} {cs ds : Chars} {s t x : String} {ts us : Toks}
  {e : E} {es : List E} {b : Body} {l : Literal} {xs : Names}

open Direct (Tree Write)
open Direct.Structured (asTree guardBody guardText reject test Output)
open Typing (treeLimit typed_writes typed_store)
open Vm (Term)

variable {γ : Ctx} {u : Vm.Term} {o : Output} {ws : List Write} {a : Names}

def Guards (o : Output) := ∀ t ∈ o.guards, Writes.Shape treeLimit (asTree t)

def checkLine (u : Vm.Term) := "if iszero(" ++ (asTree u).text ++ ") { revert(0, 0) }"

theorem check_line (h : Writes.Shape treeLimit (asTree u)) :
    Full (checkLine u) (statement (test u)) := by
  have head : Full "if iszero(" ["if","iszero","("] := fixed (by decide) (by decide +kernel)
  have tail : Lead ") { revert(0, 0) }" [")","{","revert","(","0",",","0",")","}"] :=
    gap (by decide) (by decide) (by decide +kernel)
  have mid := Typing.tree_text h
  have row := (head.prefix mid).close tail
  simp only [checkLine,test,reject,statement,body,braces,expression,arguments,List.isEmpty_nil,
    List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.append_nil,List.cons_append,
    List.nil_append,List.append_assoc] at row ⊢
  exact row

theorem guards (h : Guards o) :
    Piece (Direct.indent (guardText o)).toList (body (guardBody o)) := by
  rw [guardBody,body,statement,body,List.append_nil]
  exact wrap (indented o.guards checkLine test (fun x hx => (check_line (h x hx)).piece) prefix12)

open Typing (region seq region_eq spine line expr)

theorem plain_region (hp : prototypes b = []) (h : seq d a γ b = true) :
    region (d+1) a γ b = true := by
  rw [region_eq,Ctx.enter,hp,List.map_nil,List.nil_append]
  exact ⟨by simp [Typing.Free,Typing.Local],h⟩

theorem reject_ok (d : Nat) (a : Names) (γ : Ctx) : region (d+1) a γ reject = true :=
  plain_region rfl rfl

theorem guard_ok (h : Writes.Shape treeLimit (asTree u)) (d : Nat) (a : Names) (γ : Ctx) :
    line (region (d+1) a) a γ (test u) = true := by
  rw [test,line,Bool.and_eq_true]
  refine ⟨?_,reject_ok _ _ _⟩
  have he := Typing.tree a γ (h.mono (show treeLimit ≤ expressionAllowance-1 by
    have := Typing.inside_limit; omega))
  rw [show expressionAllowance = (expressionAllowance-1)+1 by decide,expr,Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨rfl,Bool.and_eq_true_iff.mpr ⟨he,rfl⟩⟩

theorem guards_ok (h : Guards o) (d : Nat) (a : Names) (γ : Ctx) :
    seq (d+2) a γ (guardBody o) = true := by
  change (region (d+2) a γ (o.guards.map test) && true) = true
  rw [Bool.and_true]
  apply plain_region
  · generalize o.guards = us
    induction us with
    | nil => rfl
    | cons _ _ ih => exact ih
  · unfold Guards at h
    generalize o.guards = us at h ⊢
    induction us with
    | nil => rfl
    | cons u us ih =>
      exact Bool.and_eq_true_iff.mpr ⟨guard_ok (h _ List.mem_cons_self) d a γ,
        ih (fun _ hm => h _ (List.mem_cons_of_mem u hm))⟩

#assert_axioms check_line [propext, Classical.choice, Quot.sound] native []
#assert_axioms guards [propext, Classical.choice, Quot.sound] native []
#assert_axioms plain_region [propext, Classical.choice, Quot.sound] native []
#assert_axioms reject_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms guard_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms guards_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Print
