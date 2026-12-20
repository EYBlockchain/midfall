import Midfall.Compiler.Coverage.SyntaxTrees
import Midfall.Compiler.Coverage.SyntaxRead
import Midfall.Compiler.Coverage.SyntaxPrintExpr

/-! Literal trees are independent of the constant table, helper declarations,
and outer variables. Their composed expressions fit the exact lexical check. -/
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

open Direct (Tree Write num)
open Midfall.Assumptions (r)
open Writes (Reads Shape Fits depth Valid)

variable {d : Nat} {t : Tree} {w : Write} {ws : List Write} {p : Nat}

open Scope.Grammar
open Print (Expression Full Pending)

def treeLimit : Nat := 2^40

theorem inside_limit : treeLimit + 2 ≤ expressionAllowance := by decide +kernel

theorem empty_bridge : Bridge [] (.root [] []) (.root [] []) :=
  ⟨⟨by simp,by simp [Ctx.root]⟩,rfl,fun _ => id,fun _ _ => id,fun _ _ => id,rfl,rfl,rfl⟩

theorem print_tree (h : Writes.Shape treeLimit t) : Expression t.emit := by
  have eh := use (e := t.emit) empty_bridge (sh := []) rfl
    (tree _ _ (h.mono (by have := inside_limit; omega)))
  exact Print.from_read (read_sound eh)
    ⟨by simp [Print.Words,Ctx.root],by simp [Print.Words,Ctx.root],by simp [Print.Words,Ctx.root]⟩

theorem tree_text (h : Writes.Shape treeLimit t) : Pending t.text (expression t.emit) := by
  rw [← t.printed]
  exact print_tree h

theorem print_store (h : Writes.Fits treeLimit w) : Full w.text (statement w.emit) := by
  rw [← w.printed,printStmt,Write.emit,YulSemantics.ppStmt,YulSemantics.ppExpr,
    statement,expression]
  refine Print.invocation (operator .mstore) ?_
  rw [List.forall_mem_cons,List.forall_mem_cons]
  have hp : w.dst < 2^256 := by have := h.1.2; omega
  exact ⟨Print.numeral hp,print_tree h.2,by simp⟩

theorem typed_store (a : Names) (γ : Ctx) (k : Ctx → Body → Bool)
    (h : Writes.Fits treeLimit w) : line k a γ w.emit = true := by
  have hs := store a γ (h.mono (show treeLimit ≤ expressionAllowance-1 by
    have := inside_limit; omega))
  rw [Nat.sub_add_cancel (by decide : 1 ≤ expressionAllowance)] at hs
  exact hs

theorem typed_writes (d : Nat) (a : Names) (γ : Ctx) (h : Writes.Valid treeLimit ws) :
    seq d a γ (ws.map Write.emit) = true := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    exact Bool.and_eq_true_iff.mpr ⟨typed_store a γ _ (h _ List.mem_cons_self),
      ih (fun _ hx => h _ (List.mem_cons_of_mem w hx))⟩

theorem writes_prototypes (ws : List Write) : prototypes (ws.map Write.emit) = [] := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem writes_after (γ : Ctx) (ws : List Write) :
    γ.afterAll (ws.map Write.emit) = γ := by
  induction ws with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem writes_region (d : Nat) (a : Names) (γ : Ctx) (h : Writes.Valid treeLimit ws) :
    region (d+1) a γ (ws.map Write.emit) = true := by
  rw [region_eq,Ctx.enter,writes_prototypes,List.map_nil,List.nil_append]
  exact ⟨by simp [Free,Local],typed_writes d a γ h⟩

#assert_axioms print_tree [propext, Classical.choice, Quot.sound] native []
#assert_axioms tree_text [propext, Classical.choice, Quot.sound] native []
#assert_axioms print_store [propext, Classical.choice, Quot.sound] native []
#assert_axioms typed_store [propext, Classical.choice, Quot.sound] native []
#assert_axioms typed_writes [propext, Classical.choice, Quot.sound] native []
#assert_axioms writes_prototypes [propext] native []
#assert_axioms writes_after [propext] native []
#assert_axioms writes_region [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
