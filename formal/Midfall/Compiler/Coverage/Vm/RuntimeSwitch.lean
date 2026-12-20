import Midfall.Compiler.Coverage.Vm.RuntimeConstants

/-! Switch dispatch commutes with scoped contract-constant substitution. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

open Direct.Structured (Bindings Output asTree covered)
open Direct (Tree Write)
variable {α β γ : Formal.Algebra} {X Y : Vm.Term} {B : Bindings} {O : Output}

open Midfall.Generator (PlannedQuotient QuotientProgram Halo2VerifyingKey)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Writes (Storage)
open Evaluator (offset spanWords stream)
variable {l : Vm.Plan} {g : PlannedQuotient} {m : Nat}

open Midfall.Lowering Midfall.Lowering.GenAst Midfall.Lowering.Inline
open Midfall.Generator.PlanNew (pn)
open Midfall.Generator (templateConstantsDefault QuotientVmTemplateConstants)
open Midfall.LoweringV2 (Model constTableOf)
open YulSemantics (Literal)
open YulSemantics.EVM (evm)
open Syntax.Qvm (Replies)
variable {table : Source.Table} {sh : List String} {ctx : PartialCtx}
  {prog : QuotientProgram} {replies : Replies} {block : Source.Body}

abbrev Cases := List (Literal × Source.Body)

def close (n : Nat) (table : Source.Table) (sh : List String) (body : Source.Body) : Source.Body :=
  (inlineScan n table sh body).blks

def closeOne (n : Nat) (table : Source.Table) (sh : List String) (o : Scope.S) : Scope.S :=
  (inlineStmtStep (inlineScan n table) table sh o).1

def closeCases (n : Nat) (table : Source.Table) (sh : List String) (xs : Cases) : Cases :=
  (xs.map Prod.fst).zip
    ((xs.map fun (_,b) => inlineScan n table sh b).map (fun r => r.blks))

theorem close_append (n : Nat) (table : Source.Table) (sh : List String) (a b : Source.Body) :
    close (n+1) table sh (a ++ b) =
      close (n+1) table sh a ++ close (n+1) table (sh ++ a.flatMap boundOf) b :=
  inlineScan_append n table sh a b

theorem close_cons (n : Nat) (table : Source.Table) (sh : List String)
    (o : Scope.S) (a : Source.Body) :
    close (n+1) table sh (o :: a) =
      closeOne n table sh o :: close (n+1) table (sh ++ boundOf o) a := by
  refine (close_append n table sh [o] a).trans ?_
  simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

theorem close_switch (n : Nat) (table : Source.Table) (sh : List String) (e : Expr)
    (cases : Cases) (bad : Source.Body) :
    closeOne n table sh (.switch e cases (some bad)) =
      .switch (inExpr exprFuel e table sh) (closeCases n table sh cases)
        (some (close n table sh bad)) := rfl

def scanFor (q : U256) (p : Literal × Source.Body) : Bool :=
  decide (q = YulSemantics.EVM.litValue p.1)

def found (i : Nat) (xs : Cases) := xs.find? (scanFor (word i))

theorem find_append (i : Nat) (xs ys : Cases) :
    found i (xs ++ ys) = (found i xs).or (found i ys) :=
  List.find?_append

theorem find_optional (i j : Nat) (b : Source.Body) (ok : Bool) :
    found i (if ok then [(.number j,b)] else []) =
       if word i = word j then (if ok then some (.number j,b) else none) else none := by
  cases ok
  · simp [found]
  · simp only [found,ite_true,List.find?_cons,scanFor,YulSemantics.EVM.litValue,
      Direct.word]
    split
    · rename_i h; rw [ite_eq_left (of_decide_eq_true h)]
    · rename_i h; rw [ite_eq_right (of_decide_eq_false h)]; rfl

theorem found_close {i : Nat} {xs : Cases} {label : Literal}
    (h : found i xs = some (label,block)) (n : Nat) (table : Source.Table) (sh : List String) :
    found i (closeCases n table sh xs) = some (label,close n table sh block) := by
  unfold found at *
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    change List.find? _ ((a.1,close n table sh a.2) :: closeCases n table sh xs) = _
    rw [List.find?_cons] at h ⊢
    cases he : scanFor (word i) a
    · rw [he] at h
      rw [show scanFor (word i) (a.1,close n table sh a.2) = false from he]
      exact ih h
    · rw [he] at h
      rw [show scanFor (word i) (a.1,close n table sh a.2) = true from he]
      cases h
      rfl

theorem Exec.switch {i : Nat} {xs : Cases} {label : Literal} {bad : Source.Body}
    (h : Eval c s (inExpr exprFuel e table sh) (.lit (word i)) d)
    (hs : found i xs = some (label,block))
    (ht : Exec c s (.stmt (.block (close n table sh block))) t k) :
    Exec c s (.stmt (closeOne n table sh (.switch e xs (some bad)))) t (max d k + 1) := by
  rw [close_switch]
  apply Exec.casesOf h _ ht
  unfold YulSemantics.selectSwitch
  have he : List.find? (fun p : Literal × Source.Body => decide (word i = evm.litValue p.1))
      (closeCases n table sh xs) = some (label,close n table sh block) := found_close hs _ _ _
  erw [he]

#assert_axioms close_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms close_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms close_switch [propext, Classical.choice, Quot.sound] native []
#assert_axioms find_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms find_optional [propext, Classical.choice, Quot.sound] native []
#assert_axioms found_close [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.switch [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

