import Midfall.Statements

/-!
# TrustedClosure: the definitions that give the statements their meaning

## Purpose
A gate (`tools/gates.py`). A theorem says what the definitions in its statement mean, so every
definition that a statement depends on is trusted. This walk starts from the statements and follows
types and the values of definitions; it does not enter proofs, which Lean checks. A theorem that a
definition mentions is reached, and its statement is followed, not its proof.

It prints two kinds of output.
* The modules of `Midfall` that it reaches (`statements: …`), and `gates.py` fails if one of them
  has no fingerprint.
* One line for each constant of the project that it reaches (a `C` line): its module, name, kind,
  a hash of its kernel type and value, and the lines of its source. `gates.py` writes these to
  `tools/trusted-definitions.txt` and `docs/TRUSTED-DEFINITIONS.md`, and compares the hashes with
  the recorded ones. Then a change to a trusted file can be approved as a short list of the
  definitions whose meaning changed.

"The project" is `Midfall` and the vendored model of Yul (`YulSemantics`). The walk does not enter
the constants of other packages (Lean, Mathlib, ...): their modules do not import the project, so
nothing in them leads back to it. It counts them, by package (an `X` line), and prints one line for
each, with the same hash of its type and value (an `O` line). So `gates.py` also notices when, say,
`PrimeOrderWith` of ArkLib comes to mean something else. This goes one step only: what these
constants mention in turn is fixed by `lake-manifest.json` and `lean-toolchain`, which are
fingerprinted as files.

`Coverage` is walked apart. Its class of keys (`Supported`) asks the generator's own planner some
questions, so it reaches files of `Gen`. An error there can make the class larger or smaller than
the documents say; it cannot make a wrong contract, since the other statements do not use them.
Its own constants are printed with the part `coverage`, and they are not fingerprinted.

    lake env lean tools/TrustedClosure.lean

Loading the imports takes most of its time; the walk and the hashes take about two seconds. The
output is the same from run to run and after a rebuild of the modules.

## Main definitions
* `ownModule`, `moduleOf`, `modulesOf`: where a constant is declared.
* `dependsOn`: the constants a constant's meaning depends on directly.
* `closure`: the walk.
* `levelHash`, `exprHash`, `constHash`: the hash of a constant, from the structure of its terms.
* `kindOf`, `rangeOf`: what the listing says of a constant.
* `hexHash`: the hash, as it is printed.
* `describe`: the `C` and `X` lines. `describeOutside`: the `O` lines.

## References
PLAN §3, decision 94; `docs/design/22-assessment.tex`, "What to do next", item 4.
-/

open Lean

/-- The modules whose constants the walk enters and lists: the library and the vendored model of
Yul. Both are fingerprinted (`TRUSTED` in `tools/gates.py`). -/
def ownModule (m : Name) : Bool := (`Midfall).isPrefixOf m || (`YulSemantics).isPrefixOf m

/-- The module that declares `c`, if `c` is imported. -/
def moduleOf (env : Environment) (c : Name) : Option Name :=
  (env.getModuleIdxFor? c).map fun i => env.header.moduleNames[i.toNat]!

/-- The constants that the meaning of `info` depends on directly: those in its type; the
constructors of an inductive; the inductive of a constructor; and, for anything but a theorem, those
in its value. A theorem's proof is left out: Lean checks it, and it does not change what the
theorem says. -/
def dependsOn (info : ConstantInfo) : Array Name :=
  info.type.getUsedConstants ++
    match info with
    | .thmInfo _ => #[]
    | .inductInfo i => i.ctors.toArray
    | .ctorInfo i => #[i.induct]
    | _ => ((info.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]

/-- The constants of the project that `roots` depend on, by `dependsOn` and again, and the
constants of other packages that these mention. The walk does not enter the latter: a module of
another package cannot mention a constant of the project, which it does not import. -/
def closure (env : Environment) (roots : Array Name) : Std.HashSet Name × Std.HashSet Name :=
  Id.run do
  let mut stack := roots
  let mut seen : Std.HashSet Name := {}
  let mut outside : Std.HashSet Name := {}
  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains c || outside.contains c then continue
    let some info := env.find? c | continue
    unless (moduleOf env c).any ownModule do
      outside := outside.insert c
      continue
    seen := seen.insert c
    stack := stack ++ dependsOn info
  return (seen, outside)

/-- The modules of `Midfall` that declare one of `cs`, sorted. -/
def modulesOf (env : Environment) (cs : Std.HashSet Name) : Array String :=
  let ms : Std.HashSet Name := cs.fold (init := {}) fun s c =>
    match moduleOf env c with
    | some m => if (`Midfall).isPrefixOf m then s.insert m else s
    | none => s
  (ms.toArray.map toString).qsort (· < ·)

/-- A hash of a universe level, from its structure and the names of its parameters. -/
def levelHash : Level → UInt64
  | .zero => 11
  | .succ l => mixHash 13 (levelHash l)
  | .max a b => mixHash 17 (mixHash (levelHash a) (levelHash b))
  | .imax a b => mixHash 19 (mixHash (levelHash a) (levelHash b))
  | .param n => mixHash 23 (hash n)
  | .mvar _ => 29

/-- A hash of a closed term, from its structure: its shape, the names and levels of the constants
it mentions, its literals. Binder names, binder kinds and metadata are left out, since they do not
change what the kernel checks. A number is hashed through its decimal digits, so that a large one
(a modulus) is hashed in full. Shared subterms are hashed once (the map is a cache); `Expr`'s `BEq`
is equality up to binder names, which the hash ignores too. The hash depends only on the term, so
it is the same in every build with the same toolchain.

Every case returns with `pure`, so that the value is stored in the cache. -/
partial def exprHash (e : Expr) : StateM (Std.HashMap Expr UInt64) UInt64 := do
  if let some h := (← get)[e]? then return h
  let h ← match e with
    | .bvar i => pure (mixHash 1 (hash i))
    | .fvar _ => pure 2
    | .mvar _ => pure 3
    | .sort l => pure (mixHash 4 (levelHash l))
    | .const n ls => pure (mixHash 5 (ls.foldl (fun h l => mixHash h (levelHash l)) (hash n)))
    | .app f a => do pure (mixHash 6 (mixHash (← exprHash f) (← exprHash a)))
    | .lit (.natVal n) => pure (mixHash 7 (hash (toString n)))
    | .lit (.strVal s) => pure (mixHash 8 (hash s))
    | .lam _ t b _ => do pure (mixHash 9 (mixHash (← exprHash t) (← exprHash b)))
    | .forallE _ t b _ => do pure (mixHash 10 (mixHash (← exprHash t) (← exprHash b)))
    | .letE _ t v b _ => do
        pure (mixHash 11 (mixHash (← exprHash t) (mixHash (← exprHash v) (← exprHash b))))
    | .mdata _ b => exprHash b
    | .proj s i b => do pure (mixHash 12 (mixHash (hash s) (mixHash (hash i) (← exprHash b))))
  modify (·.insert e h)
  return h

/-- The hash of what a constant says: the kind of declaration, its universe parameters, its type,
and, for a definition or an opaque constant, its value; for an inductive, the numbers of parameters
and indices and its constructors in order; for a constructor, its inductive and position. A
theorem's proof is left out, as in `dependsOn`. -/
def constHash (info : ConstantInfo) : UInt64 := Id.run do
  let (ty, cache) := (exprHash info.type).run {}
  let mut h := mixHash (hash info.levelParams) ty
  let tag : UInt64 := match info with
    | .axiomInfo _ => 1 | .defnInfo _ => 2 | .thmInfo _ => 3 | .opaqueInfo _ => 4
    | .quotInfo _ => 5 | .inductInfo _ => 6 | .ctorInfo _ => 7 | .recInfo _ => 8
  h := mixHash tag h
  match info with
  | .thmInfo _ => pure ()
  | .inductInfo i =>
      h := mixHash h (mixHash (hash i.numParams) (mixHash (hash i.numIndices) (hash i.ctors)))
  | .ctorInfo i =>
      h := mixHash h (mixHash (hash i.induct) (mixHash (hash i.cidx) (hash i.numFields)))
  | _ =>
      if let some v := info.value? (allowOpaque := true) then
        h := mixHash h ((exprHash v).run' cache)
  return h

/-- What the listing calls a constant: `structure`, `class`, `inductive`, `constructor`, `field`
(a projection of a structure), `instance`, `abbrev`, `def`, `opaque`, `theorem`, `recursor`,
`quot`, `axiom`. -/
def kindOf (env : Environment) (c : Name) (info : ConstantInfo) : String :=
  match info with
  | .thmInfo _ => "theorem"
  | .axiomInfo _ => "axiom"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .recInfo _ => "recursor"
  | .ctorInfo _ => "constructor"
  | .inductInfo _ =>
      if isClass env c then "class" else if isStructure env c then "structure" else "inductive"
  | .defnInfo d =>
      if Meta.isInstanceCore env c then "instance"
      else if (env.getProjectionFnInfo? c).isSome then "field"
      else if d.hints matches .abbrev then "abbrev" else "def"

/-- The first and the last line of the source of `c`, whether they are its own, and the
declaration they belong to. A constant that Lean made (a recursor, a `match`, a proof it abstracted,
a recursion's helper) has no range of its own; it gets the range of the nearest declaration whose
name is a prefix of its name, and that declaration is the one it belongs to. -/
def rangeOf (c : Name) : CoreM (Option (Nat × Nat × Bool × Name)) := do
  let mut n := c
  while !n.isAnonymous do
    if let some r ← findDeclarationRangesCore? n then
      return some (r.range.pos.line, r.range.endPos.line, n == c, n)
    n := n.getPrefix
  -- the constants of Lean itself have their ranges elsewhere
  return (← findDeclarationRanges? c).map fun r => (r.range.pos.line, r.range.endPos.line, false, c)

/-- The hash of a constant in 16 hexadecimal digits. -/
def hexHash (info : ConstantInfo) : String :=
  let digits := String.ofList (Nat.toDigits 16 (constHash info).toNat)
  "".pushn '0' (16 - digits.length) ++ digits

/-- The lines that describe the constants `cs` of the part `part` (`main` for the statements but
`Coverage`, `coverage` for what only `Coverage` reaches), and the constants of other packages they
mention, counted by package. Fields are separated by tabs:
`C part module name kind hash first last own owner` and `X part package count`. The name of a
private constant is the name it has in its file; the hash has 16 hexadecimal digits; `own` says
whether the lines are the constant's own, `owner` is the declaration they belong to (`rangeOf`). -/
def describe (part : String) (cs outside : Std.HashSet Name) : CoreM Unit := do
  let env ← getEnv
  for c in cs.toArray.qsort Name.quickLt do
    let some info := env.find? c | continue
    let m := (moduleOf env c).getD .anonymous
    let (first, last, own, owner) := (← rangeOf c).getD (0, 0, false, c)
    let hex := hexHash info
    let name := privateToUserName c
    let kind := kindOf env c info
    IO.println s!"C\t{part}\t{m}\t{name}\t{kind}\t{hex}\t{first}\t{last}\t{own}\t\
      {privateToUserName owner}"
  let mut byPackage : Std.HashMap Name Nat := {}
  for c in outside do
    let p := ((moduleOf env c).getD `«?»).getRoot
    byPackage := byPackage.insert p (byPackage.getD p 0 + 1)
  for (p, k) in byPackage.toArray.qsort (fun a b => a.1.quickLt b.1) do
    IO.println s!"X\t{part}\t{p}\t{k}"

/-- The lines for the constants of other packages, fields separated by tabs: `O module name kind
hash`. -/
def describeOutside (outside : Std.HashSet Name) : CoreM Unit := do
  let env ← getEnv
  for c in outside.toArray.qsort Name.quickLt do
    let some info := env.find? c | continue
    IO.println s!"O\t{(moduleOf env c).getD .anonymous}\t{privateToUserName c}\t\
      {kindOf env c info}\t{hexHash info}"

run_cmd do
  let env ← getEnv
  -- every definition of the statement file, so that a new statement cannot be forgotten
  let some idx := env.getModuleIdx? `Midfall.Statements
    | throwError "Midfall.Statements is not loaded"
  let roots := env.header.moduleData[idx.toNat]!.constNames.filter fun c =>
    (env.find? c).any (!·.isTheorem)
  let cov := ``Midfall.Statements.Coverage
  unless roots.contains cov do throwError "Coverage is not in the statement file"
  let (main, mainOut) := closure env (roots.filter fun c => !cov.isPrefixOf c)
  let (all, allOut) := closure env #[cov]
  let mods := modulesOf env main
  logInfo m!"statements: {" ".intercalate mods.toList}"
  let covMods := (modulesOf env all).filter (!mods.contains ·)
  logInfo m!"coverage only: {" ".intercalate covMods.toList}"
  Elab.Command.liftCoreM do
    describe "main" main mainOut
    describeOutside mainOut
    describe "coverage" (all.filter (!main.contains ·)) (allOut.filter (!mainOut.contains ·))
