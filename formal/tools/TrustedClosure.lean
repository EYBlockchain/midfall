import Midfall.Statements

/-!
# TrustedClosure: the modules that give the statements their meaning

## Purpose
A gate (`tools/gates.py`). A theorem says what the definitions in its statement mean, so every file
with such a definition is trusted. This walk starts from the statements and follows types and the
values of definitions; it does not enter proofs, which Lean checks. It prints the modules of
`Midfall` that it reaches, and `gates.py` fails if one of them has no fingerprint.

`Coverage` is walked apart. Its class of keys (`Supported`) asks the generator's own planner some
questions, so it reaches files of `Gen`. An error there can make the class larger or smaller than
the documents say; it cannot make a wrong contract, since the other statements do not use them.

    lake env lean tools/TrustedClosure.lean

## References
PLAN §3, decision 94.
-/

open Lean

/-- The modules of `Midfall` with a definition that the meaning of `roots` depends on. -/
def modulesBehind (env : Environment) (roots : Array Name) : Array String := Id.run do
  let mut stack := roots
  let mut seen : Std.HashSet Name := {}
  let mut mods : Std.HashSet Name := {}
  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | continue
    if let some i := env.getModuleIdxFor? c then
      let m := env.header.moduleNames[i.toNat]!
      if (`Midfall).isPrefixOf m then mods := mods.insert m
    stack := stack ++ info.type.getUsedConstants
    match info with
    | .thmInfo _ => pure ()
    | .inductInfo i => stack := stack ++ i.ctors.toArray
    | .ctorInfo i => stack := stack.push i.induct
    | _ => stack := stack ++ ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]
  return (mods.toArray.map toString).qsort (· < ·)

run_cmd do
  let env ← getEnv
  -- every definition of the statement file, so that a new statement cannot be forgotten
  let mut roots : Array Name := #[]
  for (c, info) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if env.header.moduleNames[i.toNat]! == `Midfall.Statements && !info.isTheorem then
        roots := roots.push c
  let cov := ``Midfall.Statements.Coverage
  unless roots.contains cov do throwError "Coverage is not in the statement file"
  let main := modulesBehind env (roots.filter fun c => !cov.isPrefixOf c)
  let all := modulesBehind env #[cov]
  logInfo m!"statements: {" ".intercalate main.toList}"
  logInfo m!"coverage only: {" ".intercalate (all.filter (!main.contains ·)).toList}"
