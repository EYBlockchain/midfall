import QuotientProgram
import BuildCheck
import Midfall.Gen.Plan.Direct.Recognize

/-!
# DirectProgram: the direct quotient's program against Rust's

## Purpose
For every circuit of `corpus/direct-outputs`: compute the program of the direct quotient from the
key and compare each part of it with the file `direct_program.json` that Rust wrote: the vectors,
the coefficient lists, the tables, the constants and every gate polynomial. Then make both contracts,
compare them with Rust's byte for byte, and let the generator's last stage check them in both
layouts.

    .lake/build/bin/midfall-corpus --direct corpus/direct-outputs corpus/pin-outputs [name …]

## Main definitions
* `Shown`: a program as text, part by part.
* `shownOf`, `Shown.read`: the text of the computed program and of the recorded one.
* `directContracts`, `textDiff`, `stageSays`: the contracts, their texts against Rust's, and what the
  last stage says of them.
* `conditionSays`: the condition `DirectOk` against the planner, also on changed keys.
* `directMain`: the run.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
The keys are those of `corpus/pin-outputs`: the direct quotient does not change them, except for the
table of constants in the key contract.

## References
`corpus/direct-outputs/README.md`; `docs/adr/0009-the-direct-quotient-is-a-proved-option.md`.
-/
set_option autoImplicit false

namespace Midfall.Corpus

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Conformance
open Midfall.Gen Midfall.Gen.Direct Midfall.Gen.Quotient

/-- **A program as text**: the name of each part, with its entries. -/
abbrev Shown := List (String × List String)

/-- A list between brackets. -/
def bracket (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"

/-- An expression as Rust writes it in the file, without quotes. -/
def showDExpr (P : DProgram (Fr r)) (gate : Nat) : DExpr (Fr r) → String
  | .const c => s!"[const, {hexS c.val}]"
  | .one => "[selector]"
  | .read (.advice c rot) => s!"[advice, {c}, {rot}]"
  | .read (.fixed c rot) => s!"[fixed, {c}, {rot}]"
  | .read (.inst c rot) => s!"[instance, {c}, {rot}]"
  | .read (.challenge i) => s!"[challenge, {i}]"
  | .neg a => s!"[neg, {showDExpr P gate a}]"
  | .add a b => s!"[add, {showDExpr P gate a}, {showDExpr P gate b}]"
  | .mul a b => s!"[mul, {showDExpr P gate a}, {showDExpr P gate b}]"
  | .sum cs v => s!"[sum_exprs, {P.runs.idxOf (.linear, cs)}, {P.vectors.idxOf v}]"
  | .pairs cs x y =>
      s!"[sum_exprs_by_degree, {P.runs.idxOf (.byDegree, cs)}, {P.tables.idxOf (gate, x, y)}]"

/-- The computed program. -/
def shownOf (P : DProgram (Fr r)) : Shown := [
  ("m", [toString P.m]),
  ("counts", [P.gates.length, P.counts.perm, P.counts.lookup, P.counts.trash].map toString),
  ("simple_selector_cols", P.cols.map toString),
  ("vectors", P.vectors.map fun v => bracket [P.vecName v, toString v.rot, toString v.first,
    toString v.len, (v.shift.map (hexS ·.val)).getD "null"]),
  ("runs", P.runs.map fun c => bracket [P.runName c,
    match c.1 with | .linear => "linear" | .byDegree => "by_degree",
    bracket (c.2.map (hexS ·.val))]),
  ("tables", P.tables.map fun t => bracket [tableName t, toString t.1,
    toString (P.vectors.idxOf t.2.1), toString (P.vectors.idxOf t.2.2)]),
  ("pool", P.pool.map fun c => bracket [P.constName c, hexS c.val]),
  ("small_constants", P.smalls.map (hexS ·.val)),
  ("table_words", [toString P.tableWords.length]),
  ("identities", P.gates.map fun g => bracket [toString g.gate, g.gateName, toString g.poly,
    g.constraint, match g.target with
      | .main => "main"
      | .sel s => s!"bucket {s} column {P.cols[s]?.getD 0}",
    showDExpr P g.gate g.expr])]

/-- An expression of the file, as `showDExpr` writes it. -/
partial def showJExpr (j : JValue) : String :=
  match j with
  | .arr #[.str "selector", _] => "[selector]"
  | .arr xs => bracket (xs.toList.map showJExpr)
  | .str s => s
  | j => j.compress

/-- The recorded program. -/
def Shown.read (j : JValue) : Except String Shown := do
  let arr (k : String) (f : JValue → Except String String) : Except String (String × List String) :=
    do return (k, ← (← jArray j k).toList.mapM f)
  let count (k : String) := do jNat (← jObject j k) "count"
  return [
    ("m", [toString (← jNat j "m")]),
    ("counts", (← ["gates", "permutation", "lookup", "trash"].mapM count).map toString),
    ← arr "simple_selector_cols" fun x => return x.compress,
    ← arr "vectors" fun v => do return bracket [← jString v "name",
      toString (← jIntVal (← v.getObjVal? "rotation")), toString (← jNat v "first_column"),
      toString (← jNat v "len"), ← match ← v.getObjVal? "shift" with
        | .null => pure "null"
        | s => jString s "value"],
    ← arr "runs" fun c => do return bracket [← jString c "name", ← jString c "kind",
      bracket (← (← jArray c "values").toList.mapM jStrVal)],
    ← arr "tables" fun t => do return bracket [← jString t "name", toString (← jNat t "gate_index"),
      toString (← jNat t "xs"), toString (← jNat t "ys")],
    ← arr "pool" fun c => do return bracket [← jString c "name", ← jString c "value"],
    ← arr "small_constants" jStrVal,
    ("table_words", [toString (← jNat (← jObject j "constant_table") "words")]),
    ← arr "identities" fun g => do return bracket [toString (← jNat g "gate_index"),
      ← jString g "gate_name", toString (← jNat g "polynomial_index"),
      ← jString g "constraint_name", ← match ← g.getObjVal? "target" with
        | .str s => pure s
        | t => do pure s!"bucket {← jNat t "bucket"} column {← jNat t "fixed_column"}",
      showJExpr (← g.getObjVal? "expr")]]

/-- The first difference in each part. -/
def Shown.diff (mine want : Shown) : List String :=
  (mine.zip want).filterMap fun ((k, a), (_, b)) =>
    if a == b then none else
    let i := ((a.zip b).takeWhile fun x => x.1 == x.2).length
    some s!"  {k}, entry {i} (of {a.length}, {b.length}):\n    Lean {(a[i]?).getD "-"}\n    \
      Rust {(b[i]?).getD "-"}"

/-! ### The texts -/

/-- **The two contracts with the direct quotient.** The plan is made without the checks of `Plan.of`,
    as in the other tests, so that the circuits which these refuse are compared as well. -/
def directContracts (J : GenInput) : Except String Contracts := do
  let some p := uncheckedPlan J ⟨0, 0, 0, 0, 0⟩ | throw "no layout"
  (p.completeDirect keccak256).mapError fun e => toString (repr e)

/-- **What the generator's last stage says of the contracts**, in one layout: its checks of the code,
    the memory map and the texts. The accumulator with fixed bases is refused, as with the
    interpreter (`tailRejection`). -/
def stageSays (name : String) (m : LayoutMode) (J : GenInput) : List String :=
  let J := { J with render := { J.render with layout := m } }
  let tail := buildRefusals.lookup name == some .accumulatorTail
  match directContracts J with
  | .error e => [s!"  {repr m}: {e}"]
  | .ok A => match assemble J A.main A.shell A.key with
    | .ok _ => if tail then [s!"  {repr m}: accepted, but the fixed bases should be refused"] else []
    | .error e =>
        if tail && (tailRejection m).all (has e.reason) then []
        else [s!"  {repr m}: refused by the last stage: {e.reason.take 600}"]

/-- Whether the condition holds of a key, and whether the planner's steps succeed. -/
def conditionAndPlan (J : GenInput) : Bool × Bool :=
  match uncheckedPlan J ⟨0, 0, 0, 0, 0⟩ with
  | none => (false, false)
  | some p => (decide (DirectOk J.vk.cs J.vk.csDegree p.qWords), p.directPlan.toOption.isSome)

/-- **The condition on the quotient against the planner.** `DirectOk` must hold of every recorded key,
    and the planner must succeed. Then one of the first eight advice queries is taken out of the key's
    list, each in turn. A gate that reads such a cell cannot be compiled, so the condition must fail
    exactly when the planner does. The number is how many of these keys both refuse. -/
def conditionSays (J : GenInput) : Nat × List String :=
  let cs := J.vk.cs
  let cut := (List.range (min 8 cs.adviceQueries.size)).map fun i =>
    (i, conditionAndPlan { J with vk := { J.vk with
      cs := { cs with adviceQueries := (cs.adviceQueries.toList.eraseIdx i).toArray } } })
  ((cut.filter fun c => c.2 == (false, false)).length,
    (if conditionAndPlan J == (true, true) then [] else ["  the condition fails on the key"]) ++
    (cut.filter fun c => c.2.1 != c.2.2).map fun c =>
      s!"  without advice query {c.1}: condition {c.2.1}, planner {c.2.2}")

/-- The first lines in which two texts differ, and how many lines differ if they have the same
    number. -/
def textDiff (what : String) (mine : List SolLine) (file : String) : List String :=
  if solText mine == file then [] else
    let a := (solText mine).splitOn "\n"
    let b := file.splitOn "\n"
    let i := ((a.zip b).takeWhile fun x => x.1 == x.2).length
    let n := ((a.zip b).filter fun x => x.1 != x.2).length
    [s!"  {what}, line {i + 1} ({a.length} lines, {b.length} lines, {n} different):\n    \
      Lean {(a[i]?).getD "-"}\n    Rust {(b[i]?).getD "-"}"]

/-- **The run**: every circuit of `root`, with its key from `keys`. -/
def directMain (root keys : String) (only : List String) : IO UInt32 := do
  let dirs := (← System.FilePath.readDir root).filter fun d =>
    only.isEmpty || only.contains d.fileName
  let mut bad := 0
  let mut done : List String := []
  for d in dirs.qsort (·.fileName < ·.fileName) do
    unless ← (d.path / "direct_program.json").pathExists do continue
    let c ← match ← Case.read (System.FilePath.mk keys / d.fileName) with
      | .error e => bad := bad + (← notRead d.fileName e); continue
      | .ok c => pure c
    done := c.name :: done
    let j := jParse (← IO.FS.readFile (d.path / "direct_program.json"))
    let verifier ← IO.FS.readFile (d.path / "Halo2Verifier.sol")
    let key ← IO.FS.readFile (d.path / "Halo2VerifyingKey.sol")
    let res : Except String (DProgram (Fr r) × List String × Nat) := do
      let some p := uncheckedPlan c.input ⟨0, 0, 0, 0, 0⟩ | throw "no layout"
      let P ← (program c.input.vk.cs p.qLayout c.input.vk.csDegree).mapError fun e =>
        toString (repr e)
      let J := { c.input with render := { c.input.render with quotientLowering := .direct } }
      let A ← directContracts J
      return (P, (shownOf P).diff (← Shown.read (← j)) ++
        textDiff "verifier" A.verifierLines verifier ++ textDiff "key" A.keyLines key ++
        stageSays c.name .pin J ++ stageSays c.name .raised J ++ (conditionSays J).2, (conditionSays J).1)
    match res with
    | .error e => IO.println s!"{c.name}: FAIL {e}"; bad := bad + 1
    | .ok (P, ds, no) =>
        IO.println s!"{c.name}: {if ds.isEmpty then "equal" else "FAIL"}; {P.gates.length} gate \
          identities, {P.vectors.length} vectors, {P.runs.length} coefficient lists, \
          {P.tables.length} tables, {P.tableWords.length} table words; {no} changed \
          keys refused by condition and planner"
        for w in ds do IO.println w
        unless ds.isEmpty do bad := bad + 1
  bad := bad + (← missing root only done (·.inV1))
  IO.println s!"{done.length} circuits, {bad} failures"
  return if bad == 0 && !done.isEmpty then 0 else 1

end Midfall.Corpus
