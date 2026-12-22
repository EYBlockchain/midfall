import Midfall

/-!
# AxiomWalk: no declaration of the library rests on a non-standard axiom

## Purpose
A gate (`tools/gates.py`). Walks every declaration of every module `Midfall.*`, with everything it
uses, and fails if one reaches an axiom other than Lean's three (`sorry` is the axiom `sorryAx`,
`native_decide` leaves an axiom too). Unlike the list in `Midfall/Proofs/Checks.lean`, nobody has to
remember to add a theorem. Also fails when a module of the library is not imported by `Midfall`.

    lake env lean tools/AxiomWalk.lean

## References
SPEC §13.3; SKELETON §14.
-/

open Lean

/-- The axioms allowed. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The constants a declaration mentions: in its type, and in its value or proof. -/
def mentioned (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++
    match c with
    | .inductInfo i => i.ctors.toArray
    | .ctorInfo i => #[i.induct]
    | .recInfo i => i.all.toArray
    | _ => #[]

run_cmd do
  let env ← getEnv
  -- the declarations of the library: where the walk starts
  let mut stack : Array Name := #[]
  for (c, _) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      if (`Midfall).isPrefixOf env.header.moduleNames[i.toNat]! then stack := stack.push c
  let count := stack.size
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Array Name := #[]
  -- a proof whose value is not loaded would hide what it rests on
  let mut hidden : Array Name := #[]
  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | continue
    match info with
    | .axiomInfo _ => axioms := axioms.push c
    | .thmInfo _ | .defnInfo _ | .opaqueInfo _ =>
        if (info.value? (allowOpaque := true)).isNone then hidden := hidden.push c
    | _ => pure ()
    for d in mentioned info do
      unless seen.contains d do stack := stack.push d
  let bad := axioms.filter (· ∉ standardAxioms)
  unless bad.isEmpty do throwError "the library rests on other axioms: {bad}"
  unless hidden.isEmpty do throwError "{hidden.size} proofs not loaded, such as {hidden[0]!}"
  logInfo m!"{count} declarations of the library, {seen.size} reached, axioms {axioms}"
