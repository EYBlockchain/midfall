import Midfall.Compiler.Coverage.SyntaxSpan

/-!
Construct a lexical proof from the renderer's actual sequence of
literal strings and numeric interpolations. Closed runs are checked by
the lexer, dynamic numerals generate explicit bounds, and both the
character and token equalities are checked by the kernel.
-/

set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax

open Backend.Lex (Chars)
open Source (Toks)

private theorem align {cs ds : Chars} {ts us : Toks} (p : Piece cs ts)
    (e : ds = cs) (f : us = ts) : Piece ds us := e.symm ▸ f.symm ▸ p

open Lean Elab Tactic Meta

private def pair (e : Expr) : Option (Expr × Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOf ``HAppend.hAppend || e.isAppOf ``List.append then
    some (e.appFn!.appFn!,e.appFn!.appArg!,e.appArg!)
  else none

private def groupChars (input : Expr) : MetaM (Array Expr) := do
  let mut pieces := #[]
  let mut current := input
  let mut closed := none
  repeat
    match pair current with
    | none =>
      if current.hasFVar then throwError "Missing final literal after the last numeral"
      if let some (op,cs) := closed then current := mkApp2 op cs current
      pieces := pieces.push current
      break
    | some (op,x,y) =>
      if x.hasFVar then
        let some (_,cs) := closed | throwError "Expected a literal before the numeral {x}"
        pieces := (pieces.push cs).push x.consumeMData
        closed := none
      else
        let cs := match closed with
          | none => x
          | some (_,old) => mkApp2 op old x
        closed := some (op,cs)
      current := y
  return pieces

private def staticRun (cs : Expr) (after : Bool) : MetaM (Expr × MVarId) := do
  if after then
    let p ← mkFreshExprSyntheticOpaqueMVar (mkApp (mkConst ``enclosed) cs)
    return (← mkAppM ``fence #[p], p.mvarId!)
  let ts := mkApp (mkConst ``projected) cs
  let t ← mkEq (mkApp2 (mkConst ``pieceCheck) cs ts) (mkConst ``Bool.true)
  let p ← mkFreshExprSyntheticOpaqueMVar t
  return (← mkAppM ``closed #[p], p.mvarId!)

private def dynamicRun (field right : Expr) : MetaM (Expr × MVarId) := do
  let rule ←
    if field.isAppOf ``Backend.Text.hex then pure ``Fenced.hex
    else if field.isAppOf ``Nat.toDigits then pure ``Fenced.dec
    else if field.isAppOf ``paddedWord then pure ``Fenced.padded64
    else throwError "Expected a hexadecimal or decimal interpolation, got {field}"
  let n := field.appArg!
  let bound ← mkAppM ``LT.lt #[n,mkNatLit (2^256)]
  let p ← mkFreshExprSyntheticOpaqueMVar bound
  return (← mkAppM rule #[right,p], p.mvarId!)

/-- Normalize the source character list with right-associated appends
first. Only numeric bounds may remain after this tactic succeeds. -/
elab "lexical_runs" : tactic => withMainContext do
  let goal ← getMainGoal
  let type := (← instantiateMVars (← goal.getType)).consumeMData
  unless type.isAppOf ``Piece do throwError "Expected a lexical Piece obligation"
  let chars := type.appFn!.appArg!
  let parts ← groupChars chars
  let (last,proof) ← staticRun parts.back! (parts.size > 1)
  let mut closed : Array MVarId := #[proof]
  let mut bounds : Array MVarId := #[]
  let mut core := last
  for j in [0:parts.size / 2] do
    let i := parts.size - 3 - j * 2
    let (after,p) ← dynamicRun parts[i+1]! core
    let (before,q) ← staticRun parts[i]! (i > 0)
    core ← mkAppM (if i > 0 then ``Fenced.more else ``Piece.append) #[before,after]
    closed := closed.push q
    bounds := bounds.push p
  let actual := (← inferType core).consumeMData
  let he ← mkFreshExprSyntheticOpaqueMVar (← mkEq chars actual.appFn!.appArg!)
  let hf ← mkFreshExprSyntheticOpaqueMVar (← mkEq type.appArg! actual.appArg!)
  goal.assign (← mkAppM ``align #[core,he,hf])
  replaceMainGoal (closed.toList ++ [he.mvarId!,hf.mvarId!] ++ bounds.reverse.toList)
  for _ in closed do evalTactic (← `(tactic| decide +kernel))
  evalTactic (← `(tactic| kernel_rfl))
  evalTactic (← `(tactic| kernel_rfl))

end Midfall.CheckedGenerator.Coverage.Syntax
