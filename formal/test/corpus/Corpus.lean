import Conformance.Bundle
import Conformance.Bls12_381
import Midfall.Spec.Input
import Midfall.Spec.Assumptions.TwoAdicity

/-!
# Corpus: the generator's input, read from a recorded circuit

## Purpose
Every directory of `corpus/pin-outputs` holds what the pinned Rust generator was given (`vk.json`,
`cs.json`, `params.json`, `generator_config.json`) and what it printed. This file turns the first
into a `GenInput`, the input type of the certified generator, so that the Lean generator can be run
on the same inputs and its output compared byte for byte.

## Main definitions
* `readExpr`: a gate expression. `readCs`: the constraint system. `readKey`: the verifying key.
* `readInput`: the whole `GenInput`.
* `audit`: facts recorded by the exporter that the Reference verifier's functions can recompute.
* `Case`, `Case.read`: a circuit's directory.
* `Listed`, `readList`: the list `circuits.txt` of a folder, which says what must be there.
* `notRead`, `missing`: what every program over a folder does with a circuit it cannot read,
  and with a listed circuit that it did not compare.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
The exporter could not read four private fields of the Rust constraint system (`cs.json`, key
`not_exported`): the queried cells of a gate, the unblinded advice columns, the minimum degree and
the column annotations and lookup names. They are filled with empty values here. The generator
reads none of them; the minimum degree enters `ConstraintSystem.degree`, and `audit` checks that
the degree computed without it is the recorded one.

## References
`corpus/pin-outputs/MANIFEST.md`; `Midfall/Spec/Input.lean`; PLAN §3 decision 61.
-/

set_option autoImplicit false

namespace Midfall.Corpus

open Midfall Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Conformance

/-- A field element from 32 big-endian bytes in hexadecimal; refused if it is not below `r`. -/
def readFr (s : String) : Except String (Fr r) := do
  let b ← jHexBytes s 32
  let n := bytesToNatBE b
  if n < r then .ok (n : Fr r) else .error s!"not a canonical scalar: {s}"

/-- A signed integer field of an object (rotations are signed). -/
def readInt (o : JValue) (k : String) : Except String Int := do jIntVal (← o.getObjVal? k)

/-- A column from its kind and its index (`permutation_columns` in `cs.json`). -/
def readColumn (o : JValue) : Except String Column := do
  let i ← jNat o "index"
  match ← jString o "type" with
  | "fixed" => .ok ⟨i, .fixed⟩
  | "instance" => .ok ⟨i, .instance⟩
  | "advice" => return ⟨i, .advice ⟨⟨← jNat o "phase"⟩⟩⟩
  | t => .error s!"unknown column type {t}"

/-- A gate expression. The exporter writes the degree of every node (`degree`); it is compared
with `Expression.degree`, so a reading that lost structure would be noticed. The key is final, so
selectors were already replaced by fixed columns; a remaining one is refused. Challenges and scaled
terms occur in no circuit of `corpus/pin-outputs`, only in `corpus/generated`. -/
partial def readExpr (o : JValue) : Except String (Expression (Fr r)) := do
  let col := jNat o "col"
  let rot := (Rotation.value ·) <$> readInt o "rot"
  let idx := some <$> jNat o "index"
  let sub (k : String) := do readExpr (← jObject o k)
  let e : Except String (Expression (Fr r)) := match jString o "k" with
    | .ok "constant" => do return .constant (← readFr (← jString o "f"))
    | .ok "fixed" => do return .fixed ⟨← idx, ← col, ← rot⟩
    | .ok "advice" => do return .advice ⟨← idx, ← col, ← rot, ⟨← jNat o "phase"⟩⟩
    | .ok "instance" => do return .instance ⟨← idx, ← col, ← rot⟩
    | .ok "negated" => do return .negated (← sub "a")
    | .ok "sum" => do return .sum (← sub "a") (← sub "b")
    | .ok "product" => do return .product (← sub "a") (← sub "b")
    | .ok "scaled" => do return .scaled (← sub "a") (← readFr (← jString o "f"))
    | .ok "challenge" => do return .challenge ⟨← jNat o "index", ⟨← jNat o "phase"⟩⟩
    | .ok k => .error s!"unknown expression {k}"
    | .error m => .error m
  let e ← e
  let d ← jNat o "degree"
  if e.degree = d then .ok e else .error s!"degree {e.degree}, recorded {d}"

/-- A list of expressions. -/
def readExprs (o : JValue) (k : String) : Except String (Array (Expression (Fr r))) := do
  (← jArray o k).mapM readExpr

/-- A list of queries, `[column, rotation]` pairs, of columns of one kind. -/
def readQueries (o : JValue) (k : String) (kind : Nat → Any) :
    Except String (Array (Column × Rotation)) := do
  return (← jQueryArr o k).map fun (c, x) => (⟨c, kind c⟩, .value x)

/-- The constraint system. The queries and the column counts are in `vk.json`, the rest in
`cs.json`. -/
def readCs (vk cs : JValue) : Except String (ConstraintSystem (Fr r)) := do
  let phases ← jNatArr vk "advice_column_phase"
  let nAdv ← jNat vk "num_advice_columns"
  let advQ ← readQueries vk "advice_queries" fun c => .advice ⟨⟨phases.getD c 0⟩⟩
  let flags ← (← jArray vk "selector_flags").mapM fun f => do
    let isSimple ← jBool f "is_simple"
    let col ← match f.getObjVal? "col_idx" with
      | .ok .null => .ok none
      | .ok v => some <$> jNatVal v
      | .error e => .error e
    return (⟨isSimple, col⟩ : SelectorFlag)
  let gates ← (← jArray cs "gates").mapM fun g => do
    let sels ← (← jArray g "queried_selectors").mapM fun s => do
      return (⟨← jNat s "index", ← jBool s "is_simple"⟩ : Selector)
    return ({ name := ← jString g "name"
              constraintNames := ← (← jArray g "constraint_names").mapM jStrVal
              polys := ← readExprs g "polys"
              queriedSelectors := sels, queriedCells := #[] } : Gate (Fr r))
  let lookups ← (← jArray cs "lookups").mapM fun l => do
    let ins ← (← jArray l "input_expressions").mapM fun x => do (← jArrVal x).mapM readExpr
    return ({ name := "", selector := ← readExpr (← jObject l "selector")
              inputExpressions := ins
              tableExpressions := ← readExprs l "table_expressions" } :
      LogupBatchedArgument (Fr r))
  let trash ← (← jArray cs "trashcans").mapM fun t => do
    return ({ name := ← jString t "name", selector := ← readExpr (← jObject t "selector")
              constraintExpressions := ← readExprs t "constraint_expressions" } :
      TrashArgument (Fr r))
  return {
    numFixedColumns := ← jNat vk "num_fixed_columns"
    numAdviceColumns := nAdv
    numInstanceColumns := ← jNat vk "num_instance_columns"
    numSelectors := flags.size, selectorFlags := flags
    numChallenges := ← jNat vk "num_challenges"
    unblindedAdviceColumns := #[]
    adviceColumnPhase := phases.map (⟨·⟩)
    challengePhase := (← jNatArr cs "challenge_phase").map (⟨·⟩)
    gates := gates, adviceQueries := advQ
    numAdviceQueries := (Array.range nAdv).map fun c => (advQ.filter (·.1.index == c)).size
    instanceQueries := ← readQueries vk "instance_queries" fun _ => .instance
    fixedQueries := ← readQueries vk "fixed_queries" fun _ => .fixed
    permutation := ⟨← (← jArray cs "permutation_columns").mapM readColumn⟩
    lookups := lookups, trashcans := trash
    generalColumnAnnotations := #[], constants := #[], minimumDegree := none }

/-- A list of compressed points, as their 128-byte EIP-2537 encodings. -/
def readPoints (o : JValue) (k : String) : Except String (Array Bytes) := do
  (← jHexArr o k).mapM fun b => match Instances.G1Affine.ofCompressed? b with
    | some P => .ok P.toEip
    | none => .error s!"{k}: not a point"

/-- The verifying key, its commitments as EIP-2537 encodings. The domain is computed by the port of
`EvaluationDomain::new`; `audit` compares it with the recorded constants.

The domain is built with the degree that key generation gave it, `quotient_poly_degree + 1`
(`EvaluationDomain::new` sets `quotient_poly_degree = j - 1`), not with `cs_degree`. The two differ
when key generation lowers the degree after it made the domain: `replace_selectors_with_fixed`
rebuilds the gates with `*`, which drops a product with the constant zero (register A9). Building
it from `cs_degree` made such a key look consistent, and `CountsAgree` could not refuse it. -/
def readKey (vk cs : JValue) : Except String (VerifyingKey (Fr r) Bytes) := do
  let deg ← jNat vk "cs_degree"
  let dom ← match EvaluationDomain.new frFc ((← jNat vk "quotient_poly_degree") + 1) (← jNat vk "k") with
    | .ok d => .ok d
    | .error _ => .error "the domain cannot be built"
  return { domain := dom
           fixedCommitments := ← readPoints vk "fixed_commitments_compressed_hex"
           permutation := ⟨← readPoints vk "permutation_commitments_compressed_hex"⟩
           cs := ← readCs vk cs, csDegree := deg
           transcriptRepr := ← readFr (← jString vk "transcript_repr_be_hex") }

/-- The accumulator's encoding, or none. -/
def readAcc (cfg : JValue) : Except String (Option AccumulatorEncoding) := do
  match ← cfg.getObjVal? "accumulator" with
  | .null => return none
  | a =>
      let kind ← match ← jString a "kind" with
        | "PointAndScalar" => .ok .pointAndScalar
        | "PointPair" => .ok .pointPair
        | k => .error s!"unknown accumulator kind {k}"
      return some ⟨← jNat a "offset", ← jNat a "num_limbs", ← jNat a "num_limb_bits", kind⟩

/-- The generator's input, for the pin's layout. Outputs written with an option that the v1 profile
fixes to another value are refused with the option's name. -/
def readInput (vk cs params cfg : JValue) : Except String GenInput := do
  let feat ← jObject cfg "features"
  let ren ← jObject cfg "render"
  for (o, k) in [(feat, "outer-fewer-point-sets"), (feat, "outer-single-h-commitment"),
      (ren, "gas_checkpoints"), (ren, "trace")] do
    if ← jBool o k then throw s!"outside the v1 profile: {k}"
  unless (← jString ren "vk") == "Separate" do throw "outside the v1 profile: embedded key"
  match ren.getObjVal? "quotient" with
  | .ok (.str "Inline") => pure ()
  | _ => throw "outside the v1 profile: external quotient"
  unless (← jNat cfg "num_committed_instances") == 1 do throw "one committed column expected"
  let eip2 (k : String) : Except String Bytes := do jHexBytes (← jString params k) 256
  return { vk := ← readKey vk cs
           srs := { g2 := ← eip2 "g2_eip_hex", sG2 := g2NegEip (← eip2 "neg_s_g2_eip_hex") }
           config := { numInstances := ← jNat cfg "num_instances", accumulator := ← readAcc cfg }
           render := { vk := .separate, quotient := .inline, diagnostics := ⟨false, false⟩
                       truncatedChallenges := ← jBool feat "truncated-challenges"
                       layout := .pin } }

/-- What the exporter recorded and the Reference's functions can recompute, by name. All must be
`true`. -/
def audit (vk cs : JValue) (I : GenInput) : Except String (List (String × Bool)) := do
  let c := I.vk.cs
  let isOk (x : Except Fault Nat) (n : Nat) : Bool := match x with
    | .ok m => m == n
    | .error _ => false
  let lk ← jArray cs "lookups"
  let chunks ← (lk.toList.zip c.lookups.toList).mapM fun (o, l) => do
    return isOk (l.numChunks I.vk.csDegree) (← jNat o "num_chunks_at_cs_degree")
  return [
    ("degree", isOk c.degree I.vk.csDegree),
    ("blinding factors", isOk c.blindingFactors (← jNat vk "blinding_factors")),
    ("omega", I.vk.domain.omega == (← readFr (← jString vk "omega_be_hex"))),
    ("omega_inv", I.vk.domain.omegaInv == (← readFr (← jString vk "omega_inv_be_hex"))),
    ("extended_k", I.vk.domain.extendedK == (← jNat vk "extended_k")),
    ("quotient_poly_degree", I.vk.domain.quotientPolyDegree == (← jNat vk "quotient_poly_degree")),
    ("simple selectors", c.numSimpleSelectors == (← jNat cs "num_simple_selectors")),
    ("lookup chunks", chunks.all id),
    ("fixed commitments", I.vk.fixedCommitments.size == c.numFixedColumns),
    ("permutation commitments", I.vk.permutation.commitments.size == c.permutation.columns.size),
    ("v1 profile", I.render.inV1)]

/-- A recorded circuit: its name, the input, the facts to check, and the two printed contracts. -/
structure Case where
  /-- The directory's name. -/
  name : String
  /-- What the generator is given. -/
  input : GenInput
  /-- The recorded facts (`audit`). -/
  facts : List (String × Bool)
  /-- The printed verifier. -/
  verifier : String
  /-- The printed key contract. -/
  key : String

/-- The file `n` of a circuit's directory. An output that only changes a generation option has no
copy of the circuit's files: they are those of the circuit, whose name is before `--`. -/
def fileOf (dir : System.FilePath) (n : String) : IO System.FilePath := do
  if ← (dir / n).pathExists then return dir / n
  let name := dir.fileName.getD ""
  return dir.withFileName ((name.splitOn "--").headD name) / n

/-- Read a circuit's directory. -/
def Case.read (dir : System.FilePath) : IO (Except String Case) := do
  let js (n : String) := do return jParse (← IO.FS.readFile (← fileOf dir n))
  let vk ← js "vk.json"
  let cs ← js "cs.json"
  let params ← js "params.json"
  let cfg ← js "generator_config.json"
  let sol ← IO.FS.readFile (dir / "Halo2Verifier.sol")
  let key ← if ← (dir / "Halo2VerifyingKey.sol").pathExists
    then IO.FS.readFile (dir / "Halo2VerifyingKey.sol") else pure ""
  return do
    let vk ← vk
    let cs ← cs
    let I ← readInput vk cs (← params) (← cfg)
    return ⟨dir.fileName.getD "", I, ← audit vk cs I, sol, key⟩

/-! ### What a folder must hold

A program that walks a folder says nothing about a circuit that is not there. So the folder has a
list, `circuits.txt`, and each program ends by comparing the circuits it compared with the list. -/

/-- What becomes of a listed circuit. -/
inductive Fate where
  /-- In version 1, and the generator makes its contracts. -/
  | accepted
  /-- Read, but the planner or the generator refuses the key, as it must (`mustRefuse`). -/
  | refused
  /-- Made with an option outside version 1: `readInput` refuses it. -/
  | outside
deriving DecidableEq, Repr

/-- A line of `circuits.txt`. -/
structure Listed where
  /-- The folder's name. -/
  name : String
  /-- Whether the folder has its own `vk.json`. The others use the file of the circuit whose name is
      before `--`, and some programs leave them out: their key is tested there. -/
  own : Bool
  /-- What becomes of it. -/
  fate : Fate

/-- One line, `name own|shared accepted|refused|outside`. -/
def Listed.ofLine (l : String) : Except String Listed :=
  match (l.splitOn " ").filter (· ≠ "") with
  | [n, k, f] => do
      let own ← match k with
        | "own" => .ok true
        | "shared" => .ok false
        | _ => .error s!"circuits.txt: {l}"
      let fate ← match f with
        | "accepted" => .ok Fate.accepted
        | "refused" => .ok .refused
        | "outside" => .ok .outside
        | _ => .error s!"circuits.txt: {l}"
      return ⟨n, own, fate⟩
  | _ => .error s!"circuits.txt: {l}"

/-- The list of a folder; none if it has no file `circuits.txt` (a folder that somebody made for his
    own circuits). A line that is not understood, and an empty list, are errors. -/
def readList (root : System.FilePath) : IO (Option (List Listed)) := do
  let file := root / "circuits.txt"
  unless ← file.pathExists do return none
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter fun l => l ≠ "" && !l.startsWith "#"
  let l ← IO.ofExcept (lines.mapM Listed.ofLine)
  if l.isEmpty then throw (IO.userError s!"{file}: an empty list")
  return some l

/-- Whether `readInput` refused the circuit because of an option that version 1 does not have. Any
    other message says that a file is damaged. -/
def isOutside (e : String) : Bool := e.startsWith "outside the v1 profile: "

/-- **A circuit that was not read**: `skipped` only for an option outside version 1; anything else is
    a failure. The result is the number of failures, 0 or 1. -/
def notRead (name e : String) : IO Nat := do
  if isOutside e then IO.println s!"{name}: skipped, {e}"; return 0
  else IO.println s!"{name}: FAIL, not read: {e}"; return 1

/-- **The listed circuits that were not compared**, each printed as a failure; the result is their
    number. `only`: the circuits that were asked for, all if none. `compared`: those that the program
    compared. `want`: those of the list that this program compares.

    When none was named, every wanted circuit of the list must have been compared, and every folder
    with a file `generator_config.json` or `direct_program.json` must be in the list. When some were
    named, each of them must have been compared. A folder without a list has only the second test, and
    the output says so. -/
def missing (root : System.FilePath) (only compared : List String) (want : Listed → Bool) :
    IO Nat := do
  let mut bad := 0
  let list ← readList root
  let due := match list with
    | some l => if only.isEmpty then (l.filter want).map Listed.name else only
    | none => only
  for n in due do
    unless compared.contains n do
      IO.println s!"{n}: FAIL, not compared"
      bad := bad + 1
  match list with
  | none => IO.println s!"{root} has no circuits.txt: a circuit that is missing is not noticed"
  | some l =>
      for d in (← root.readDir).qsort (·.fileName < ·.fileName) do
        if (← (d.path / "generator_config.json").pathExists) ||
            (← (d.path / "direct_program.json").pathExists) then
          unless l.any (·.name == d.fileName) do
            IO.println s!"{d.fileName}: FAIL, not in circuits.txt"
            bad := bad + 1
  IO.println s!"{compared.length} circuits compared{
    if bad = 0 then ", none missing" else ""}"
  return bad

/-- In version 1: the generator is given the key. -/
def Listed.inV1 (l : Listed) : Bool := l.fate != .outside

/-- In version 1, with the key's own files. -/
def Listed.ownV1 (l : Listed) : Bool := l.inV1 && l.own

/-- The planner accepts the key. -/
def Listed.planned (l : Listed) : Bool := l.fate == .accepted

/-- The planner accepts the key, which has its own files. -/
def Listed.ownPlanned (l : Listed) : Bool := l.planned && l.own

end Midfall.Corpus
