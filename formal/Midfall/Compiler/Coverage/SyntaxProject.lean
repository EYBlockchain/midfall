import Midfall.Compiler.Coverage.SyntaxRuns

/-!
Extract a consecutive run of concatenands from an existing string
template. Only term construction is performed here. Each extraction
has a kernel-checked reconstruction theorem at the point of use.
-/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax

open Lean Elab Term Meta

private def parts : Nat → Expr → Array Expr
  | 0,e => #[e]
  | d+1,e =>
    let e := e.consumeMData
    if e.isAppOf ``HAppend.hAppend then
      parts d e.appFn!.appArg! ++ parts d e.appArg!
    else #[e]

/-- Slice a first-order string template expressed as the value of a
subtype witness. Arguments and branches remain in the original order.
The endpoint is exclusive. -/
elab "template_run% " id:ident " [" lo:num "," hi:num "]" : term => do
  let name ← resolveGlobalConstNoOverload id
  let some raw := (← getConstInfo name).value? | throwError "Expected a template definition"
  let raw := raw.consumeMData
  unless raw.isAppOf ``Subtype.mk do throwError "Expected a template equation"
  let f := raw.appFn!.appArg!
  lambdaTelescope f fun vs e => do
    let e := e.consumeMData
    unless e.isAppOf ``HAppend.hAppend do throwError "Template lacks a concatenation"
    let xs := parts 4096 e
    unless lo.getNat < hi.getNat && hi.getNat ≤ xs.size do
      throwError "Run outside the {xs.size} concatenands"
    let mut y := xs[lo.getNat]!
    for i in [lo.getNat+1:hi.getNat] do
      y := mkApp2 e.appFn!.appFn! y xs[i]!
    mkLambdaFVars vs y

end Midfall.CheckedGenerator.Coverage.Syntax
