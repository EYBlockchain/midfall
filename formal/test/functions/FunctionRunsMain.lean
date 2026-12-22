import Midfall.Reference.Exec.Verifier
import Midfall.Spec.Assumptions.TwoAdicity

/-!
# FunctionRunsMain: the port against runs of Rust's own functions

## Purpose
The theorems compare the generated contract with the *port* of the Rust verifier
(`Midfall/Reference/Exec`). That the port does what Rust does is not a theorem. The recorded proofs of
`test/accumulator` test it on whole calls, but a call follows one path: the shapes of a few circuits,
and no broken data. This program tests single functions of the port on many random inputs.

The inputs and the results come from Rust. A test-only copy of the pinned workspace calls the real
functions and writes one line for each run (`corpus/function-runs/rust/function_runs.rs`):

    lagrange_interpolate 2 1 5 2 3 4 => ok 2 …          name, input, `=>`, result

This program reads the input, runs the port on it, writes the port's result in the same way, and
compares the two texts. A result is one of three things, and Rust and the port must agree on which:

* `ok` and the values;
* `err`: Rust returned an error;
* `panic` and the place: Rust stopped at that file and line. The port names the same place. Where the
  panic is in a library or in the test code, the line has `?`, and any place is right.

## Usage
    lake build midfall-function-runs
    .lake/build/bin/midfall-function-runs corpus/function-runs/runs.txt
    .lake/build/bin/midfall-function-runs --wrong corpus/function-runs/wrong.txt
    .lake/build/bin/midfall-function-runs --list <file>            only the lines that differ

With `--wrong` each line must *differ*. The file has results of copies of Rust with one planted
error each, so this shows that the comparison notices them (`corpus/function-runs/README.md`).

## Main definitions
* `Read`: a reader of the tokens of a line. `Read.expr`, `Read.cs`, …: one for each type.
* `Out.expr`, `Out.label`, …: the tokens of a result.
* `runs`: for each name, how to read the input and which function of the port to run.
* `judge`: one line. `main`: all lines, on all processors. Exit code 0 when everything agrees.

## What it does not show
It is a test, not a proof: it says nothing about inputs that were not drawn. The transcript, the
decoding of the proof, the final pairing and the `prepare` function that joins the pieces are not
here; the recorded proofs test them.
-/

namespace Midfall.FunctionRuns

open Midfall Midfall.Halo2 Midfall.Assumptions

/-- The scalar field of BLS12-381, the field of all runs. -/
abbrev S := Fr r

/-! ## Reading the input -/

/-- A reader of the tokens of a line; `none` when the line is not as expected. -/
abbrev Read := StateT (List String) Option

namespace Read

/-- The next token. -/
def tok : Read String := fun
  | [] => none
  | t :: ts => some (t, ts)

/-- A hexadecimal number without a sign. -/
def hex (s : String) : Option Nat :=
  if s.isEmpty then none else
  s.toList.foldlM (init := 0) fun n c =>
    if '0' ≤ c ∧ c ≤ '9' then some (16 * n + (c.toNat - '0'.toNat))
    else if 'a' ≤ c ∧ c ≤ 'f' then some (16 * n + (c.toNat - 'a'.toNat + 10))
    else none

/-- A natural number. -/
def nat : Read Nat := do hex (← tok)

/-- An integer: a minus sign may come first. -/
def int : Read Int := do
  let t ← tok
  if t.startsWith "-" then return -((← hex (t.drop 1).toString) : Int) else return ((← hex t) : Int)

/-- A field element, by its canonical representative. -/
def fe : Read S := do
  let n ← nat
  guard (n < r)
  return (n : S)

/-- `0` or `1`. -/
def bool : Read Bool := do
  match ← nat with
  | 0 => return false
  | 1 => return true
  | _ => failure

/-- A list: its length, then its items. -/
def list {α : Type} (item : Read α) : Read (Array α) := do
  let n ← nat
  (Array.range n).mapM fun _ => item

/-- A list of field elements. -/
def fes : Read (Array S) := list fe

/-- `-` for nothing, or a number. -/
def opt : Read (Option Nat) := do
  let t ← tok
  if t = "-" then return none else return some (← hex t)

/-- A rotation, by its number of rows. -/
def rot : Read Rotation := Rotation.value <$> int

/-- A phase, by its number. -/
def phase : Read Phase := Phase.mk <$> nat

/-- An expression: a letter for the constructor, then its parts. -/
partial def expr : Read (Expression S) := do
  match ← tok with
  | "C" => return .constant (← fe)
  | "S" => return .selector { index := ← nat, isSimple := ← bool }
  | "F" => return .fixed { index := ← opt, columnIndex := ← nat, rotation := ← rot }
  | "A" =>
      let (index, columnIndex) := (← opt, ← nat)
      return .advice { index, columnIndex, rotation := ← rot, phase := ← phase }
  | "I" => return .«instance» { index := ← opt, columnIndex := ← nat, rotation := ← rot }
  | "H" => return .challenge { index := ← nat, phase := ← phase }
  | "N" => return .negated (← expr)
  | "P" => return .sum (← expr) (← expr)
  | "M" => return .product (← expr) (← expr)
  | "X" => return .scaled (← expr) (← fe)
  | _ => failure

/-- A list of expressions. -/
def exprs : Read (Array (Expression S)) := list expr

/-- The kind of a column. -/
def any : Read Any := do
  match ← tok with
  | "a" => return .advice { phase := ← phase }
  | "f" => return .fixed
  | "i" => return .«instance»
  | _ => failure

/-- A lookup argument. The names of arguments and gates have no effect and are not in the files. -/
def batched : Read (LogupBatchedArgument S) := do
  return { name := "", selector := ← expr, inputExpressions := ← list exprs,
           tableExpressions := ← exprs }

/-- A lookup argument after chunking. -/
def chunked : Read (LogupChunkedArgument S) := do
  return { name := "", selector := ← expr, inputExpressionChunks := ← list (list exprs),
           tableExpressions := ← exprs }

/-- A trash argument. -/
def trash : Read (TrashArgument S) := do
  return { name := "", selector := ← expr, constraintExpressions := ← exprs }

/-- The parts of a constraint system that the verifier's functions read. The others stay empty. -/
def cs : Read (ConstraintSystem S) := do
  return { ConstraintSystem.default (F := S) with
    numFixedColumns := ← nat
    selectorFlags := ← list do return { isSimple := ← bool, colIdx := ← opt }
    adviceColumnPhase := ← list phase
    gates := ← list do
      return { name := "", constraintNames := #[],
               queriedSelectors := ← list do return { index := ← nat, isSimple := ← bool }
               polys := ← exprs, queriedCells := #[] }
    adviceQueries := ← list do
      return ({ index := ← nat, columnType := .advice { phase := ← phase } }, ← rot)
    numAdviceQueries := ← list nat
    instanceQueries := ← list do return ({ index := ← nat, columnType := .«instance» }, ← rot)
    fixedQueries := ← list do return ({ index := ← nat, columnType := .fixed }, ← rot)
    permutation := { columns := ← list do
      let t ← any
      return { index := ← nat, columnType := t } }
    lookups := ← list batched
    trashcans := ← list trash
    minimumDegree := ← opt }

/-- The parts of a domain that the verifier's functions read: `omega`, its inverse, and `1/n`. -/
def domain : Read (EvaluationDomain S) := do
  return { n := 0, k := 0, extendedK := 0, omega := ← fe, omegaInv := ← fe, extendedOmega := 0,
           extendedOmegaInv := 0, gCoset := 0, gCosetInv := 0, quotientPolyDegree := 0,
           ifftDivisor := 0, extendedIfftDivisor := 0, tEvaluations := #[],
           barycentricWeight := ← fe }

/-- The evaluations of the sets of the permutation argument. -/
def sets : Read (Array (Permutation.SetEvaluated S)) := list do
  let (a, b) := (← fe, ← fe)
  match ← tok with
  | "-" => return ⟨a, b, none⟩
  | "s" => return ⟨a, b, some (← fe)⟩
  | _ => failure

/-- The evaluations of one lookup argument. -/
def lookupEvals : Read (Logup.Evals S) := do return ⟨← fe, ← fes, ← fe, ← fe⟩

/-- A label of a commitment. -/
def label : Read CommitmentLabel := do
  match ← tok with
  | "n" => return .noLabel
  | "a" => return .advice (← nat)
  | "i" => return .instance_ (← nat)
  | "f" => return .fixed (← nat)
  | "p" => return .permutation (← nat)
  | "c" => return .custom (← tok)
  | _ => failure

/-- A query. A commitment is a number that stands for the point. For one commitment (`o`) the line has
the place in memory too, because Rust compares such commitments by address. -/
def query : Read (VerifierQuery S Nat) := do
  let (point, lab, eval) := (← fe, ← label, ← fe)
  match ← tok with
  | "o" => return .new point lab (.anon (← nat)) (← nat) eval
  | "l" => return ⟨point, lab, .linear (← list nat) (← fes) (← list label), eval⟩
  | _ => failure

end Read

/-! ## Writing the result -/

namespace Out

/-- A number in hexadecimal. -/
def nat (n : Nat) : List String := [String.ofList (Nat.toDigits 16 n)]

/-- An integer. -/
def int (i : Int) : List String :=
  [(if i < 0 then "-" else "") ++ String.ofList (Nat.toDigits 16 i.natAbs)]

/-- A field element. -/
def fe (x : S) : List String := nat x.val

/-- A truth value as `0` or `1`. -/
def bool (b : Bool) : List String := nat b.toNat

/-- A list: its length, then its items. -/
def list {α : Type} (item : α → List String) (l : Array α) : List String :=
  nat l.size ++ l.toList.flatMap item

/-- A list of field elements. -/
def fes : Array S → List String := list fe

/-- `-` or a number. -/
def opt : Option Nat → List String
  | none => ["-"]
  | some n => nat n

/-- An expression, as `Read.expr` reads it. -/
def expr : Expression S → List String
  | .constant c => "C" :: fe c
  | .selector s => "S" :: nat s.index ++ bool s.isSimple
  | .fixed q => "F" :: opt q.index ++ nat q.columnIndex ++ int q.rotation.int
  | .advice q => "A" :: opt q.index ++ nat q.columnIndex ++ int q.rotation.int ++ nat q.phase.val
  | .«instance» q => "I" :: opt q.index ++ nat q.columnIndex ++ int q.rotation.int
  | .challenge c => "H" :: nat c.index ++ nat c.phase.val
  | .negated a => "N" :: expr a
  | .sum a b => "P" :: expr a ++ expr b
  | .product a b => "M" :: expr a ++ expr b
  | .scaled a c => "X" :: expr a ++ fe c

/-- A label of a commitment. -/
def label : CommitmentLabel → List String
  | .noLabel => ["n"]
  | .advice i => "a" :: nat i
  | .instance_ i => "i" :: nat i
  | .fixed i => "f" :: nat i
  | .permutation i => "p" :: nat i
  | .custom s => ["c", s]

/-- The end of a run: the values, an error, or a panic with its place. -/
def result {α : Type} (value : α → List String) : Except Fault α → List String
  | .ok a => "ok" :: value a
  | .error (.error _) => ["err"]
  | .error (.panic site) => ["panic", site]

end Out

/-! ## The runs -/

/-- The closures of the verifier's `evaluate`, with the evaluations in the order of the files. -/
def evalWith (e : Expression S) (fixed advice inst challenges : Array S) : Except Fault S :=
  Expression.evaluate (Expression.verifierCallbacks advice fixed inst challenges) e

/-- For each name: read the input, run the port, and write its result. -/
def runs : List (String × Read (List String)) := [
  ("lagrange_interpolate", do
    let (points, evals) := (← .fes, ← .fes)
    return Out.result Out.fes (lagrangeInterpolate points evals)),
  ("compute_inner_product", do
    let (a, b) := (← .fes, ← .fes)
    return Out.result Out.fe (computeInnerProduct a b)),
  ("evals_inner_product", do
    let (evals, scalars) := (← .list .fes, ← .fes)
    return Out.result Out.fes (evalsInnerProduct evals scalars.toList)),
  ("inner_product", do
    let (a, b) := (← .fes, ← .fes)
    return Out.result Out.fe (innerProduct a b.toList)),
  ("eval_polynomial", do
    let (threads, poly, x) := (← .nat, ← .fes, ← .fe)
    return Out.result Out.fe (evalPolynomial threads poly x)),
  ("truncated_powers", do
    let (base, n) := (← .fe, ← .nat)
    -- 255 is `F::NUM_BITS`
    return "ok" :: Out.fes (powers base n).toArray ++ Out.fes (truncatedPowers 255 base n).toArray ++
      Out.fe (truncate 255 base)),
  ("batch_invert", do
    let (inverses, all) := batchInvert (← .fes)
    return "ok" :: Out.fes inverses ++ Out.fe all),
  ("rotate_omega", do
    let (d, value, rotation) := (← .domain, ← .fe, ← .rot)
    return "ok" :: Out.fe (d.rotateOmega value rotation)),
  ("l_i_range", do
    let (d, x, xn, rotations) := (← .domain, ← .fe, ← .fe, ← .list .int)
    return "ok" :: Out.fes (d.lIRange x xn rotations.toList)),
  ("expression", do
    let (e, fixed, advice, inst, challenges) := (← .expr, ← .fes, ← .fes, ← .fes, ← .fes)
    return Out.nat e.degree ++ Out.bool e.containsSimpleSelector ++
      Out.result Out.fe (evalWith e fixed advice inst challenges)),
  ("lookup_chunks", do
    let (l, degree) := (← .batched, ← .nat)
    return Out.result Out.nat (l.nbParallelLookupsPerChunk degree) ++
      Out.result Out.nat (l.degreeBatchedArgument degree) ++
      Out.result Out.nat (l.numChunks degree) ++
      Out.result (fun c => Out.nat c.numChunks ++
        Out.list (Out.list (Out.list Out.expr)) c.inputExpressionChunks ++
        Out.expr c.selector ++ Out.list Out.expr c.tableExpressions) (l.chunkByDegree degree)),
  ("constraint_system", do
    let cs ← .cs
    return Out.nat cs.permutation.requiredDegree ++
      Out.list (fun t => Out.nat t.requiredDegree) cs.trashcans ++
      Out.nat cs.numSimpleSelectors ++
      Out.list (fun i => Out.bool (cs.hasSimpleSelectorCol i)) (Array.range 8) ++
      Out.list (fun p => Out.nat p.val) cs.phases.toArray ++
      Out.result Out.nat cs.degree ++ Out.result Out.nat cs.blindingFactors),
  ("query_index", do
    let (cs, t, i, rotation) := (← .cs, ← .any, ← .nat, ← .rot)
    return Out.result Out.nat (cs.getAnyQueryIndex { index := i, columnType := t } rotation)),
  ("permutation_expressions", do
    let (cs, degree, sets, common) := (← .cs, ← .nat, ← .sets, ← .fes)
    let (advice, fixed, inst) := (← .fes, ← .fes, ← .fes)
    let #[l0, lLast, lBlind, beta, gamma, x] ← .fes | failure
    return Out.result Out.fes (Permutation.expressions cs degree sets ⟨common⟩ advice fixed inst
      l0 lLast lBlind beta gamma x frDelta)),
  ("lookup_expressions", do
    let (argument, evals) := (← .chunked, ← .lookupEvals)
    let #[l0, lLast, lBlind, theta, beta] ← .fes | failure
    let (advice, fixed, inst, challenges) := (← .fes, ← .fes, ← .fes, ← .fes)
    return Out.result Out.fes (Logup.expressions evals l0 lLast lBlind theta beta argument advice
      fixed inst challenges)),
  ("trash_expressions", do
    let (argument, eval, challenge) := (← .trash, ← .fe, ← .fe)
    let (advice, fixed, inst, challenges) := (← .fes, ← .fes, ← .fes, ← .fes)
    return Out.result Out.fes (Trash.expressions ⟨eval⟩ argument challenge advice fixed inst
      challenges)),
  ("partially_evaluate_identities", do
    let (cs, csDegree, domain) := (← .cs, ← .nat, ← .domain)
    let (fixed, inst, advice) := (← .fes, ← .list .fes, ← .list .fes)
    let (sets, lookups) := (← .list .sets, ← .list (.list .lookupEvals))
    let trash ← .list (.list (Trash.Eval.mk <$> .fe))
    let common ← .fes
    let #[x, xn, beta, gamma, theta, trashChallenge, _] ← .fes | failure
    let challenges ← .fes
    let vk : VerifyingKey S Nat := { domain, fixedCommitments := #[], permutation := ⟨#[]⟩, cs,
                                     csDegree, transcriptRepr := 0 }
    return Out.result (Out.list fun e => Out.opt e.1 ++ Out.fe e.2)
      (partiallyEvaluateIdentities frDelta vk fixed inst advice sets lookups trash ⟨common⟩
        x xn beta gamma theta trashChallenge challenges)),
  ("compute_linearization_commitment", do
    let (fixedCommitments, limbs) := (← .list .nat, ← .list .nat)
    let identities ← .list do return (← .opt, ← .fe)
    let #[x, y, xn, splitting] ← .fes | failure
    let d ← fun ts => ((Read.domain ["0", "0", "0"]).map fun d => (d.1, ts))
    let vk : VerifyingKey S Nat := { domain := d, fixedCommitments, permutation := ⟨#[]⟩,
                                     cs := .default, csDegree := 3, transcriptRepr := 0 }
    return Out.result (fun q => Out.fe q.point ++ Out.label q.commitmentLabel ++
        (match q.commitment with
          | .linear points scalars labels =>
              Out.list Out.nat points ++ Out.fes scalars ++ Out.list Out.label labels
          | .onePiece .. => ["not", "linear"]) ++ Out.fe q.eval)
      (computeLinearizationCommitment identities vk x y xn splitting limbs)),
  ("construct_intermediate_sets", do
    let queries ← .list .query
    return Out.result (fun (cs, points) =>
        Out.list (fun c => Out.label c.commitmentLabel ++
          (match c.commitment with
            | .onePiece (.anon i) _ => "o" :: Out.nat i
            | .onePiece .. => ["another", "slot"]
            | .linear points scalars _ => "l" :: Out.list Out.nat points ++ Out.fes scalars) ++
          Out.nat c.setIndex ++ Out.list Out.nat c.pointIndices ++ Out.fes c.evals) cs ++
        Out.list Out.fes points)
      (constructIntermediateSets CommitmentReference.beq queries))]

/-! ## The comparison -/

/-- Whether the port's result is Rust's. A `?` of Rust's is a panic whose place is not in the crate. -/
def agree : List String → List String → Bool
  | [], [] => true
  | port :: ps, rust :: rs => (port == rust || rust == "?") && agree ps rs
  | _, _ => false

/-- What became of a line. -/
inductive Verdict where
  /-- The results are the same: a value (`ok`), or an error or a panic. -/
  | same (ok : Bool)
  /-- They differ: the port's result. -/
  | differ (port : List String)
  /-- The line is not as expected. -/
  | unreadable
  deriving Inhabited

/-- Run the port on the input of one line, and compare. -/
def judge (line : String) : String × Verdict :=
  match line.splitOn " => " with
  | [left, right] =>
      let name := (left.splitOn " ").headD ""
      let port := do
        let run ← runs.lookup name
        let (out, []) ← run ((left.splitOn " ").drop 1) | none
        return out
      match port with
      | none => (name, .unreadable)
      | some out =>
          let rust := right.splitOn " "
          (name, if agree out rust then .same (!rust.any (["err", "panic"].contains ·))
                 else .differ out)
  | _ => (line, .unreadable)

/-- The lines of the file in parts of 200, each part on its own thread. -/
def judgeAll (lines : Array String) : Array (String × String × Verdict) :=
  let parts := (List.range ((lines.size + 199) / 200)).map fun i =>
    let part := lines.extract (200 * i) (200 * (i + 1))
    Task.spawn fun _ => part.map fun l => (l, judge l)
  parts.toArray.flatMap Task.get

/-- `midfall-function-runs [--wrong | --list] <file>`. Lines that start with `#` are comments. -/
def main (args : List String) : IO UInt32 := do
  let (wrong, file) ← match args with
    | ["--wrong", f] => pure (true, f)
    | ["--list", f] | [f] => pure (false, f)
    | _ => do IO.eprintln "usage: midfall-function-runs [--wrong | --list] <file>"; return 2
  let text ← IO.FS.readFile file
  let lines := (text.splitOn "\n").toArray.filter fun l => !l.isEmpty && !l.startsWith "#"
  let results := judgeAll lines
  if args.head? == some "--list" then
    for (line, _, v) in results do if v matches .differ _ then IO.println line
    return 0
  let mut bad := 0
  for (name, _) in runs do
    let mine := results.filter (·.2.1 == name)
    let count (p : Verdict → Bool) := (mine.filter (p ·.2.2)).size
    let same := count fun | .same _ => true | _ => false
    let ok := count fun | .same true => true | _ => false
    let differ := count fun | .differ _ => true | _ => false
    -- a function without runs, or without an accepted run, would be a test of nothing
    let fine := if wrong then differ == mine.size
      else ok > 0 && same == mine.size
    -- not every function has a planted error
    if wrong && mine.isEmpty then continue
    unless fine do bad := bad + 1
    let text := if wrong then s!"{differ} of {mine.size} wrong results are noticed"
      else s!"{mine.size} runs, {same - ok} of them end in an error or panic; {differ} differ"
    IO.println s!"{if fine then "ok  " else "FAIL"} {name}: {text}"
    unless wrong do
      for (line, _, v) in mine.filter (fun x => x.2.2 matches .differ _) |>.toList.take 3 do
        if let .differ out := v then
          IO.println s!"  line: {line}\n  port: {" ".intercalate out}"
  let unreadable := results.filter fun x => x.2.2 matches .unreadable
  unless unreadable.isEmpty do
    bad := bad + 1
    IO.println s!"FAIL {unreadable.size} lines are unreadable, the first: {unreadable[0]!.1}"
  return if bad == 0 && lines.size > 0 then 0 else 1

end Midfall.FunctionRuns

/-- See `Midfall.FunctionRuns.main`. -/
def main (args : List String) : IO UInt32 := Midfall.FunctionRuns.main args
