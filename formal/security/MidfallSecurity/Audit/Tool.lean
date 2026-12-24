import Lean

/-!
# Two commands for auditing an imported library by the kernel's own record

`formal/docs/security/research/P1-package-and-arklib-audit.md` §3 uses them on ArkLib and VCVio.

* `#audit n₁ n₂ …` finds every declaration of the environment whose name ends with one of the
  given names, and for each prints its full name, the module and line that declare it, its kind,
  the axioms it depends on (`Lean.collectAxioms`, what `#print axioms` prints) and its statement.
  The line begins with `USABLE` when the axioms are among `propext`, `Classical.choice` and
  `Quot.sound`, and with `UNUSABLE` otherwise (in particular when `sorryAx` is among them).
* `#sorryScan p₁ p₂ …` lists the declarations, of the modules whose name begins with one of the
  given prefixes, whose type or body mentions `sorryAx` directly.

Both read the environment, not the source text: a `sorry` hidden behind a macro, a tactic or a
dependency is seen, and a `sorry` in a comment is not.

The files that use these commands are classic files (no `module` keyword) on purpose: a classic
file that imports a file of the module system loads its private data too, so the proofs are there
to be read. A `module` importer would see statements only.

Nothing here is trusted by a proof: the commands only print.
-/

open Lean Elab Command Meta

namespace Midfall.Security.Audit

/-- The three axioms of Lean's standard classical logic; a dependency on these only is accepted. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- The module that declares `c` and the line of the declaration, as `Module:line`. -/
def declPos (c : Name) : CoreM String := do
  let env ← getEnv
  let mod := match env.getModuleIdxFor? c with
    | some i => toString env.header.moduleNames[i.toNat]!
    | none => "(this file)"
  let line := match (← findDeclarationRanges? c) with
    | some r => toString r.range.pos.line
    | none => "?"
  return s!"{mod}:{line}"

/-- The kind of a declaration, in one word. -/
def kindOf : ConstantInfo → String
  | .thmInfo _ => "theorem"
  | .defnInfo _ => "def"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "constructor"
  | .recInfo _ => "recursor"
  | .quotInfo _ => "quot"

/-- Is `c` a name a user wrote (not a compiler or elaborator auxiliary)? -/
def isUserName (env : Environment) (c : Name) : Bool :=
  !c.isInternalDetail && !isAuxRecursor env c && !isNoConfusion env c

/-- `#audit n₁ n₂ …`: see the module docstring. -/
elab "#audit " ids:ident+ : command => do
  let env ← getEnv
  for id in ids do
    let suffix := id.getId
    let found := env.constants.fold (init := (#[] : Array Name)) fun acc c _ =>
      if suffix.isSuffixOf c && isUserName env c then acc.push c else acc
    if found.isEmpty then
      logInfo m!"NOTFOUND {suffix}"
    for c in found.qsort Name.lt do
      let some ci := env.find? c | continue
      let axs ← liftCoreM <| collectAxioms c
      let axs := axs.qsort Name.lt
      let ok := axs.all (standardAxioms.contains ·)
      let pos ← liftCoreM <| declPos c
      let ty ← liftTermElabM <| ppExpr ci.type
      logInfo m!"{if ok then "USABLE" else "UNUSABLE"} {c} | {pos} | {kindOf ci} | axioms {axs}\n{ty}"

/-- `#sorryScan p₁ p₂ …`: see the module docstring. -/
elab "#sorryScan " ids:ident+ : command => do
  let env ← getEnv
  let prefixes := ids.map (·.getId)
  let mut hits : Array (Name × String) := #[]
  let mut total : Nat := 0
  for (c, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? c | continue
    let mod := env.header.moduleNames[i.toNat]!
    unless prefixes.any (·.isPrefixOf mod) do continue
    total := total + 1
    if ci.getUsedConstantsAsSet.contains ``sorryAx then
      if isUserName env c then
        hits := hits.push (c, ← liftCoreM <| declPos c)
  logInfo m!"SORRYSCAN prefixes {prefixes}: {total} declarations read, {hits.size} mention sorryAx directly"
  for (c, pos) in hits.qsort (fun a b => a.2 < b.2 || (a.2 == b.2 && Name.lt a.1 b.1)) do
    logInfo m!"SORRYDIRECT {c} | {pos}"

end Midfall.Security.Audit

/-! A check of the commands on this file: a theorem proved with `sorry` must be reported as
    unusable, and a proved one as usable. The two theorems are used for nothing else. -/
namespace Midfall.Security.Audit.SelfTest

set_option warn.sorry false in
theorem withSorry : (1 : Nat) = 1 := by sorry

theorem proved : (1 : Nat) = 1 := rfl

#audit SelfTest.withSorry SelfTest.proved
#sorryScan MidfallSecurity

end Midfall.Security.Audit.SelfTest
