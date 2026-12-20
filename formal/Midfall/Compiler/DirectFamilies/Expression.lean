import Midfall.Compiler.DirectFamilies.Simulation

/-! A symbolic instance of the source AST's callback evaluator.
LogUp and Trash use distinct panic locations. They read the same indexed
query arrays on success, including the inserted simple selectors. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

private def query (xs : Array Term) (i : Option Nat) : Except Fault Term :=
  match i with
  | none => .error (.panic "unnumbered family query")
  | some j => Permutation.atIndex xs j "missing family query"

def symbolicCallbacks (v : Values Term) : Expression.Callbacks FrR (Except Fault Term) where
  constant c := .ok (.lit c)
  selectorColumn _ := .error (.panic "virtual selector in family expression")
  fixedColumn q := query v.fixed q.index
  adviceColumn q := query v.advice q.index
  instanceColumn q := query v.inst q.index
  challenge c := Permutation.atIndex v.challenges c.index "missing family challenge"
  negated a := do return .neg (← a)
  sum a b := do return .add (← a) (← b)
  product a b := do return .mul (← a) (← b)
  scaled a s := do return .mul (← a) (.lit s)

inductive Family where
  | lookup
  | trash

def Family.callbacks (v : Values FrR) : Family → Expression.Callbacks FrR (Except Fault FrR)
  | .lookup => Logup.evalCallbacks v.advice v.fixed v.inst v.challenges
  | .trash => Trash.evalCallbacks v.advice v.fixed v.inst v.challenges

private theorem query_correct (m : Memory) (xs : Array Term) (i : Option Nat) (site : String) :
    Sim (Term.eval m) (query xs i) (Logup.indexQuery (xs.map (Term.eval m)) i site) := by
  cases i with
  | none => exact Checks.reject _ _ _
  | some j => exact atIndex_correct (Term.eval m) xs j _ site

theorem expression_correct (m : Memory) (v : Values Term) (kind : Family)
    (e : Expression FrR) :
    Sim (Term.eval m) (Expression.evaluate (symbolicCallbacks v) e)
      (Expression.evaluate (kind.callbacks (evalValues m v)) e) := by
  cases kind <;> induction e <;> rw [Expression.evaluate, Expression.evaluate]
  all_goals
    first
    | exact Sim.pure rfl
    | exact Checks.reject _ _ _
    | exact query_correct m v.fixed _ _
    | exact query_correct m v.advice _ _
    | exact query_correct m v.inst _ _
    | exact atIndex_correct (Term.eval m) v.challenges _ _ _
    | (rename_i a b iha ihb; exact Sim.bind iha fun _ => Sim.bind ihb fun _ => Sim.pure rfl)
    | (rename_i ih; exact Sim.bind ih fun _ => Sim.pure rfl)

def trashTerms (v : Values Term) (challenge : Term) (ev : Trash.Eval Term)
    (arg : TrashArgument FrR) : Except Fault (Array Term) := do
  let eval := Expression.evaluate (symbolicCallbacks v)
  let compressed ← arg.constraintExpressions.toList.foldlM
    (init := Term.lit 0) fun acc e => do return .add (.mul acc challenge) (← eval e)
  let q ← eval arg.selector
  return #[minus compressed (.mul (minus (.lit 1) q) ev.trashEval)]

theorem trash_correct (m : Memory) (v : Values Term) (challenge : Term)
    (ev : Trash.Eval Term) (arg : TrashArgument FrR) :
    let q := evalValues m v
    Sim (Array.map (Term.eval m)) (trashTerms v challenge ev arg)
      (Trash.expressions (evalTrash m ev) arg (challenge.eval m)
        q.advice q.fixed q.inst q.challenges) := by
  dsimp only [trashTerms, Trash.expressions]
  refine Sim.bind (f := Term.eval m) ?_ fun acc => ?_
  · refine Sim.fold (a := Term.lit 0) ?_ _
    intro acc e
    exact Sim.bind (expression_correct m v .trash e) fun _ => Sim.pure rfl
  · refine Sim.bind (expression_correct m v .trash arg.selector) fun sel => Sim.pure ?_
    simp [Term.eval, evalTrash]

#assert_axioms expression_correct [propext, Classical.choice, Quot.sound] native []
#assert_axioms trash_correct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

