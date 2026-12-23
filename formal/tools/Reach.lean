import Midfall

/-!
# Reach: the declarations of the library that no headline theorem uses

## Purpose
A report for `tools/gates.py` (PLAN §3, decision 121). It sorts every declaration of the library
written in a source file into one of five parts:

* `proof`: reached from the roots below, through every constant that a type, a value or a proof
  mentions. The roots are the theorems whose statement is one of the statements of
  `Midfall/Statements.lean` applied to the generator `Midfall.gen` (`gen_coverage`,
  `gen_certifiedText`, …), the counts of `Midfall/Proofs/Rarity.lean`, and the witness of
  `Midfall/Proofs/Witness/Headline.lean`.
* `example`: not in `proof`, but reached from a declaration of `Midfall.Examples`.
* `test`: in neither, but reached from a declaration whose name a test program or a tool uses
  (the words of `test/**/*.lean` and `tools/*.lean`, given in the file named by the environment
  variable `REACH_WORDS`, one per line).
* `check`: in none of these, but reached from a theorem whose axioms `Midfall/Proofs/Checks.lean`
  prints (the names in the file named by `REACH_CHECKED`): a fact the project states on its own,
  such as that the check's reason agrees with its decision (`AExpr.chk_eq`).
* `syntax`: in none of these, but reached from a declaration that proofs use as syntax, which no
  term records: a tactic or notation (its parser), a simp set or a simproc (`syntaxKinds`), a
  member of a simp set (a call `simp [text_ok]` names the set, not the lemma), or a declaration
  whose type is a class (a local instance, found by the search for instances).
* `none`: in none of them. `tools/gates.py` then moves to `named` those that a proof names in its
  text (a `simp` list, a tactic, `#guard`); see there.

A declaration of a mutual block reaches the other members: their calls to one another go through
a definition that Lean makes, so the walk would not see them.

Only declarations written in a source file count: a declaration with a range in its file, and
not a piece that Lean made for it (an equation lemma, a `match` function, a recursor, `noConfusion`,
`injEq`, …: `madeByLean`), nor a projection or a constructor, which share the range of their
structure.

    REACH_WORDS=words.txt REACH_CHECKED=printed.txt lake env lean tools/Reach.lean

## Output
One tab-separated line per declaration not in `proof`: `part`, `module`, `name`, `first line`,
`last line`. The last line gives the number of declarations and the size of each part.

## Not covered
Instances: the search for instances uses them where no name says so, and most of them are made by
`deriving`; they are left out of all five parts. A test that uses a declaration by a name that is not one of its words (by `open` and a short name
that another declaration also has, for example) is found by name, so the part `test` may be a
little too large and `none` a little too small; it is never the other way for `proof`.

## References
SPEC §13.3 (the gates); `tools/AxiomWalk.lean`, which walks the same way from every declaration.
-/

open Lean

/-- The constants a declaration mentions: in its type, in its value or proof, and for an
    inductive type its constructors (a constructor mentions its type in its own type). -/
def mentionedR (c : ConstantInfo) : Array Name :=
  c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[] ++
    match c with
    | .inductInfo i => i.ctors.toArray ++ i.all.toArray
    | .ctorInfo i => #[i.induct]
    | .recInfo i => i.all.toArray
    | .defnInfo i => i.all.toArray
    | .thmInfo i => i.all.toArray
    | .opaqueInfo i => i.all.toArray
    | _ => #[]

/-- The types of the declarations that proofs use as syntax: parsers of tactics and notations,
    macros and elaborators, simp sets and simprocs. -/
def syntaxKinds : List Name :=
  [``Lean.ParserDescr, ``Lean.TrailingParserDescr, ``Lean.Parser.Parser,
   ``Lean.Parser.TrailingParser, ``Lean.Macro, ``Lean.Elab.Tactic.Tactic,
   ``Lean.Elab.Term.TermElab, ``Lean.Elab.Command.CommandElab, ``Lean.Meta.Simp.Simproc,
   ``Lean.Meta.Simp.DSimproc, ``Lean.Meta.SimpExtension, ``Lean.Meta.Simp.SimprocExtension]

/-- Whether proofs use `info` as syntax: its type is one of `syntaxKinds`, or a class. -/
def isSyntax (env : Environment) (info : ConstantInfo) : Bool :=
  info.type.getForallBody.getAppFn.constName?.any fun h => syntaxKinds.contains h || isClass env h

/-- The members of every simp set: the declarations that `@[simp]`, `@[st_simp]`, `@[text_ok]`, …
    put into one. -/
def simpMembers : CoreM (Std.HashSet Name) := do
  let mut out : Std.HashSet Name := {}
  for (_, ext) in (← Meta.simpExtensionMapRef.get).toList do
    let th ← ext.getTheorems
    for o in th.lemmaNames.toList do
      if let .decl n .. := o then out := out.insert n
    for n in th.toUnfold.toList do out := out.insert n
  return out

/-- A root of the walk `proof`: a theorem whose statement is one of the statements of
    `Midfall/Statements.lean` applied to the generator `Midfall.gen`; a declaration of
    `Midfall/Proofs/Rarity.lean`; or a declaration of `Midfall/Proofs/Witness/Headline.lean`. -/
def isRoot (m c : Name) (info : ConstantInfo) : Bool :=
  let head := info.type.getAppFn.constName?
  let ofGen := info.type.getAppArgs.any (·.isConstOf `Midfall.gen)
  m == `Midfall.Proofs.Rarity || m == `Midfall.Proofs.Witness.Headline ||
    (info matches .thmInfo _ && ofGen && head.any (fun h => (`Midfall.Statements).isPrefixOf h)) &&
    !c.isInternalDetail

/-- The last parts of the names that Lean gives the declarations it makes for an inductive type or
    a structure, and for `@[ext]`; they carry the range of the type. -/
def madeNames : List String :=
  ["casesOn", "recOn", "rec", "brecOn", "binductionOn", "below", "ibelow", "noConfusion",
   "noConfusionType", "injEq", "inj", "sizeOf_spec", "ctorIdx", "toCtorIdx", "ext", "ext_iff",
   "mk", "eq_def", "ctorElim", "ctorElimType"]

/-- Whether Lean made `c` for another declaration: a recursor or `noConfusion` of an inductive
    type, an instance (written or derived: the search for instances uses them without a name)
    and what Lean made for one, or one of `madeNames` under a type or a constructor. -/
def madeByLean (env : Environment) (c : Name) : Bool :=
  isAuxRecursor env c || isNoConfusion env c || Meta.isInstanceCore env c || Meta.isInstanceCore env c.getPrefix ||
    (match c with
     | .str p s => madeNames.contains s &&
         (env.find? p matches some (.inductInfo _) || env.find? p matches some (.ctorInfo _))
     | _ => false)

/-- Every constant reached from `roots`, added to `seen`. -/
def walk (env : Environment) (roots : Array Name) (seen : Std.HashSet Name) :
    Std.HashSet Name := Id.run do
  let mut stack := roots
  let mut seen := seen
  while h : stack.size > 0 do
    let c := stack[stack.size - 1]
    stack := stack.pop
    if seen.contains c then continue
    seen := seen.insert c
    let some info := env.find? c | continue
    for d in mentionedR info do
      unless seen.contains d do stack := stack.push d
  return seen

/-- Whether a test program or a tool names `c`: some end of its name (`Gen.lower`, `lower`) is one
    of the words. -/
def named (words : Std.HashSet String) (c : Name) : Bool :=
  let parts := c.components.map (·.toString)
  (List.range parts.length).any fun i => words.contains (".".intercalate (parts.drop i))

run_cmd do
  let env ← getEnv
  let wordsFile ← IO.getEnv "REACH_WORDS"
  let lines ← match wordsFile with
    | some f => IO.FS.lines f
    | none => pure #[]
  let words : Std.HashSet String := Std.HashSet.ofList lines.toList
  let printed ← match (← IO.getEnv "REACH_CHECKED") with
    | some f => IO.FS.lines f
    | none => pure #[]
  let checkRoots : Array Name := printed.map String.toName
  let mut proofRoots : Array Name := #[]
  let mut exampleRoots : Array Name := #[]
  let mut testRoots : Array Name := #[]
  let mut syntaxRoots : Array Name := #[]
  let members ← Elab.Command.liftCoreM simpMembers
  let mut own : Array (Name × Name) := #[]
  for (c, info) in env.constants.map₁.toList do
    if let some i := env.getModuleIdxFor? c then
      let m := env.header.moduleNames[i.toNat]!
      if (`Midfall).isPrefixOf m then
        if isRoot m c info then proofRoots := proofRoots.push c
        if (`Midfall.Examples).isPrefixOf m then exampleRoots := exampleRoots.push c
        if named words c then testRoots := testRoots.push c
        if isSyntax env info || members.contains c then syntaxRoots := syntaxRoots.push c
        if !c.isInternalDetail then own := own.push (c, m)
  let proof := walk env proofRoots {}
  let byExample := walk env exampleRoots proof
  let byTest := walk env testRoots byExample
  let byCheck := walk env checkRoots byTest
  let bySyntax := walk env syntaxRoots byCheck
  let mut counts : Std.HashMap String Nat := {}
  let mut out : Array String := #[]
  for (c, m) in own do
    let some r ← findDeclarationRanges? c | continue
    if (env.getProjectionFnInfo? c).isSome || (env.find? c matches some (.ctorInfo _)) ||
        madeByLean env c then continue
    let part := if proof.contains c then "proof" else if byExample.contains c then "example"
      else if byTest.contains c then "test" else if byCheck.contains c then "check"
      else if bySyntax.contains c then "syntax" else "none"
    counts := counts.insert part (counts.getD part 0 + 1)
    unless part == "proof" do
      out := out.push s!"{part}\t{m}\t{c}\t{r.range.pos.line}\t{r.range.endPos.line}"
  for l in out.qsort (· < ·) do IO.println l
  IO.println s!"parts\tproof {counts.getD "proof" 0}\texample {counts.getD "example" 0}\t\
    test {counts.getD "test" 0}\tcheck {counts.getD "check" 0}\tsyntax {counts.getD "syntax" 0}\t\
    none {counts.getD "none" 0}\troots {proofRoots.size}"
