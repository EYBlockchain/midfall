import Midfall.Compiler.Coverage.SyntaxFragments

/-!
Extract the closed character runs around a template's variable fields.
This tactic only fills in lists of characters. The equality of the
decomposition and every resulting token stream are proved separately.
-/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax

open Lean Elab Tactic Meta

private def chunk? (e : Expr) : Option (Expr × Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOf ``HAppend.hAppend || e.isAppOf ``List.append then
    some (e.appFn!.appFn!,e.appFn!.appArg!,e.appArg!)
  else none

/-- Given a goal of the form
`text = ?a ++ field₁ ++ ?b ++ ... ++ fieldₙ ++ ?z`, fill in the closed
parts. Both sides must be right associated. -/
elab "fill_runs" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_,lhs,rhs) := (← instantiateMVars (← goal.getType)).eq?
    | throwError "Expected a character-list equality"
  let mut source := lhs
  let mut dest := rhs
  repeat
    if dest.isMVar then
      if source.hasFVar then throwError "Dynamic content left after the final field"
      dest.mvarId!.assign source
      break
    let some (app,part,ds) := chunk? dest
      | throwError "Expected a closed run, followed by a dynamic field, on the right"
    unless part.isMVar do throwError "Expected a character-list placeholder"
    let some (_,_,next) := chunk? ds
      | throwError "Expected a dynamic field on the right"
    let mut found : Array Expr := #[]
    repeat
      let some (_,x,xs) := chunk? source
        | throwError "No dynamic field available at position {found.size}"
      source := xs
      if x.hasFVar then break
      found := found.push x
    let some last := found.back? | throwError "Two adjacent fields need a delimiter"
    let pieces := found.pop.foldr (fun x y => mkApp2 app x y) last
    part.mvarId!.assign pieces
    dest := next
  evalTactic (← `(tactic| simp only [List.append_assoc]))

end Midfall.CheckedGenerator.Coverage.Syntax
