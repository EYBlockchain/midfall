import Lean

/-!
# Recheck: every declaration of the library is sent to Lean's kernel again

## Purpose
An optional gate (`tools/gates.py --recheck`). Lean's kernel checks a declaration when it is added
to the environment, unless the code that adds it asks for no check (`debug.skipKernelTC`,
`addDeclWithoutChecking`). A declaration added in that way is stored like any other: `#print axioms`
and `tools/AxiomWalk.lean` see nothing wrong with it. The text gate refuses the words with which a
file of the library could ask for that. This program does not depend on words. It reads the compiled
files (`.olean`) of `Midfall` and of the vendored model of Yul, and gives each of their constants to
the kernel, with the check, in an environment that starts with the other packages only.

    lake env lean --run tools/Recheck.lean

## Main definitions
* `readParts`: the compiled file of a module, all its parts.
* `ownModules`: the modules of the project below `Midfall`, each after those that it imports.
* `main`: the run. Exit code 0 when the kernel accepts everything.

## Why not `leanchecker`
The toolchain has this program, and it does the same with one module at a time (this file uses the
same function, `Lean.Kernel.Environment.replay`). It loads all imports again for each module, which
takes about 20 seconds, and there are almost 700 modules. Given more than one module, the version
of Lean 4.36.0 ends in a segmentation fault on the machine where this was written. Here the imports
are loaded once, and the whole takes about five minutes and 4 GB of memory.

## Not covered
* The kernel is Lean's own: this finds a declaration that was not checked, not an error of the
  kernel.
* The other packages (Lean, Mathlib, ArkLib, …) are taken as they are.
* Constants marked `unsafe` or `partial` are not sent; the kernel lets no other constant use them.
* It says nothing about axioms: that is `tools/AxiomWalk.lean`.

## References
SPEC §13.3 (the gates); `tools/AxiomWalk.lean`.
-/

open Lean

/-- Whether a module belongs to the project: the library, or the vendored model of Yul. -/
def ownModule (m : Name) : Bool := (`Midfall).isPrefixOf m || (`YulSemantics).isPrefixOf m

/-- The compiled file of the module `m`. A module may have its private part in files of their own;
    the last part has every constant. -/
def readParts (m : Name) : IO ModuleData := do
  let f ← findOLean m
  unless ← f.pathExists do throw <| .userError s!"{m}: no compiled file: run `lake build` first"
  let mut files := #[f]
  for l in [OLeanLevel.server, OLeanLevel.private] do
    let g := l.adjustFileName f
    if ← g.pathExists then files := files.push g
  let parts ← readModuleDataParts files
  let some (last, _) := parts.back? | throw <| .userError s!"{m}: empty compiled file"
  return last

/-- The modules of the project that `m` needs, each after its own imports, and the modules of other
    packages that they import. `done` has the names seen so far. -/
partial def ownModules (m : Name) (done : NameSet) (own : Array (Name × ModuleData))
    (others : NameSet) : IO (NameSet × Array (Name × ModuleData) × NameSet) := do
  if done.contains m then return (done, own, others)
  unless ownModule m do return (done, own, others.insert m)
  let d ← readParts m
  let mut (done, own, others) := (done.insert m, own, others)
  for i in d.imports do
    (done, own, others) ← ownModules i.module done own others
  return (done, own.push (m, d), others)

/-- See the module docstring. -/
unsafe def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let (_, own, others) ← ownModules `Midfall {} #[] {}
  let base ← importModules (others.toArray.map ({ module := · })) {}
  let mut env := base.toKernelEnv
  let mut count := 0
  for (m, d) in own do
    let mut new : Std.HashMap Name ConstantInfo := {}
    for n in d.constNames, c in d.constants do new := new.insert n c
    count := count + d.constNames.size
    try env ← env.replay new
    catch e =>
      IO.println s!"FAIL: {m}: the kernel does not accept it: {e}"
      return 1
  IO.println s!"{count} declarations of {own.size} modules accepted by the kernel"
  return 0
