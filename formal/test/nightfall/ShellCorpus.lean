import Harness
import Corpus

/-!
# ShellCorpus: the shell and the key contract of other circuits

## Purpose
Runs the builders of `Midfall.Gen.Shell` and `Midfall.Gen.KeyContract` on the inputs of every output
of the Rust generator stored in `corpus/pin-outputs`, and compares the text with that output, byte
for byte: the verifier up to the comment that opens its main assembly block, its last lines, and the
whole key contract. The same builders print the deployed contract (`ShellPieces`), so this shows
that they depend on the circuit's data and not on the Nightfall circuit. The two small assembly
blocks are also checked in each circuit's memory map.

The executable is `midfall-shell-corpus`; its argument is the corpus directory.

**Where the data comes from.** From the generator's inputs, stored as JSON beside the output: the
circuit (`cs.json`, `vk.json`), the counts of evaluations, the generation options, the quotient
program's sizes, the certificate hash. The words of the key are read from the key contract, and the
hash the verifier pins is computed from them. Three numbers are results of the opening's plan and
of the quotient compiler, which are not run here; they are read from the MAIN block of the output
(`literalBefore`, `literalAfter`): the proof's length (for the number of point sets), the length of
the last multi-scalar multiplication, and the base of the interpreter's stack.

## Main definitions
* `Inputs`, `Inputs.read`: the files of one output.
* `layoutOf`, `keyOf`, `pinsOf`: the records.
* `runCase`: the comparisons and the check of one output. `main`: the run over the directory.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
Two sizes are set to 0 because no file has them: the interpreter's stack and the longest table of
evaluation addresses. An output whose text depended on one would differ; none does.

## References
`corpus/pin-outputs/MANIFEST.md`; `test/nightfall/README.md`; SPEC §9.
-/
set_option autoImplicit false

namespace Midfall.ShellCorpus
open Midfall.Ir Midfall.Gen

/-! ### Reading one output -/

/-- The files of one output, parsed. -/
structure Inputs where
  /-- The generation options (`generator_config.json`). -/
  config : JValue
  /-- The constraint system (`cs.json`). -/
  cs : JValue
  /-- The verifying key's description (`vk.json`). -/
  vk : JValue
  /-- The number of evaluations of each kind (`proof_evaluation_counts.json`). -/
  counts : JValue
  /-- The quotient program's constants and length (`quotient_constants.json`). -/
  program : JValue
  /-- The certificate (`quotient_certificate.json`). -/
  cert : JValue
  /-- The verifier's text. -/
  verifier : String
  /-- The key contract's text; none when the key is embedded in the verifier. -/
  key : Option String

/-- Read the output in `root/name`. An output that only changes a generation option has no copy of
    the circuit's files: they are those of the circuit, whose name is before `--`. -/
def Inputs.read (root : System.FilePath) (name : String) : IO Inputs := do
  let base := (name.splitOn "--").headD name
  let json := fun (f : String) => do
    let own := root / name / f
    let path := if ← own.pathExists then own else root / base / f
    IO.ofExcept (jParse (← IO.FS.readFile path))
  let keyPath := root / name / "Halo2VerifyingKey.sol"
  let key ← if ← keyPath.pathExists then some <$> IO.FS.readFile keyPath else pure none
  return { config := ← json "generator_config.json", cs := ← json "cs.json"
           vk := ← json "vk.json", counts := ← json "proof_evaluation_counts.json"
           program := ← json "quotient_constants.json", cert := ← json "quotient_certificate.json"
           verifier := ← IO.FS.readFile (root / name / "Halo2Verifier.sol"), key }

/-- A number written `0x…` in lowercase. -/
def hexNat (s : String) : Except String Nat := do
  let ds := (s.toList.drop 2)
  unless s.startsWith "0x" && !ds.isEmpty do throw s!"{repr s} is not a hexadecimal number"
  ds.foldlM (init := 0) fun n c =>
    if c.isDigit then return 16 * n + (c.toNat - '0'.toNat)
    else if 'a' ≤ c ∧ c ≤ 'f' then return 16 * n + (c.toNat - 'a'.toNat + 10)
    else throw s!"{repr s} is not a hexadecimal number"

/-- A character of a number written `0x…` in lowercase. -/
def isLit (c : Char) : Bool := c.isDigit || c == 'x' || ('a' ≤ c && c ≤ 'f')

/-- The number written just before the first `after` in the text, `0x` and its digits. -/
def literalBefore (text after : String) : Except String Nat := do
  match text.splitOn after with
  | pre :: _ :: _ =>
      hexNat (String.ofList (pre.toList.reverse.takeWhile isLit).reverse)
  | _ => throw s!"the main block has no {repr after}"

/-- The number written just after the first `before` in the text; none if `before` does not
    occur. -/
def literalAfter (text before : String) : Except String (Option Nat) :=
  match text.splitOn before with
  | _ :: rest :: _ => do
      return some (← hexNat (String.ofList (rest.toList.takeWhile isLit)))
  | _ => return none

/-! ### The records -/

/-- The number of terms of the accumulator's multiplication (`acc_msm_terms`, `plan.rs:391-401`):
    none without an accumulator; else one, and one for each public input after the accumulator,
    whose words are 8, or 12 with its two scalars (`api.rs:88-91`, `:148-155`, `:198-213`). -/
def accTerms (config : JValue) : Except String Nat := do
  let acc ← jObject config "accumulator"
  if acc.isNull then return 0
  let words := if (← jString acc "kind") = "PointPair" then 8 else 12
  return (← jNat config "num_instances") - ((← jNat acc "offset") + words) + 1

/-- **The circuit's sizes**, from the inputs and three literals of the main block. -/
def layoutOf (I : Inputs) : Except String LayoutPlan := do
  let phases ← (← jArray I.vk "advice_column_phase").toList.mapM fun p => p.getNat?
  let count := fun (k : String) => jNat I.counts k
  let evals ← ["advice", "committed_instance", "dummy", "fixed", "lookup_accumulator",
    "lookup_helper", "lookup_multiplicity", "permutation_common", "permutation_product",
    "trash"].mapM count
  let singleH ← jBool (← jObject I.config "features") "outer-single-h-commitment"
  let quotients ← jNat I.vk "quotient_poly_degree"
  let consts := (← jArray I.program "constants_be_hex").size
  let commitments :=
    (← jArray I.vk "fixed_commitments_compressed_hex").size +
    (← jArray I.vk "permutation_commitments_compressed_hex").size
  let p : LayoutPlan :=
    { mode := .pin
      userAdvices := (List.range (phases.foldl max 0 + 1)).map fun i => phases.count i
      userChallenges := ← jNat I.vk "num_challenges"
      lookupHelpers := ← (← jArray I.cs "lookups").toList.mapM (jNat · "num_chunks_at_cs_degree")
      numPermutationZs := ← count "permutation_sets"
      numTrashcans := ← jNat I.vk "num_trashcans"
      numQuotients := if singleH then 1 else quotients
      numSimpleSelectors := ← jNat I.cs "num_simple_selectors"
      numEvals := evals.sum
      numPointSets := 0
      numInstances := ← jNat I.config "num_instances"
      rotationLast := (← jNat I.cs "blinding_factors") + 1
      payloadWords := vkHeaderWords + consts + ((← jNat I.program "program_len") + 31) / 32 +
        4 * commitments
      quotientStateWords := 0
      quotientStackWords := 0
      qEvalSourceWords := 0
      qComTraceTerms := 0
      finalMsmTerms := 0
      accMsmTerms := ← accTerms I.config }
  let proofLen ← literalBefore I.verifier ", calldataload(PROOF_LEN_CPTR)"
  let p := { p with numPointSets := (proofLen - p.proofLen) / 32 }
  let final ← literalBefore I.verifier ", FINAL_COM_MPTR, 0x80)"
  let stack ← literalAfter I.verifier "let q_sp := "
  return { p with
    finalMsmTerms := final / msmPairBytes
    quotientStateWords := match stack with
      | some a => (a - p.quotientTmp) / 32
      | none => 0 }

/-- **The key's record**: the words from the key contract, the sections' sizes from the inputs. -/
def keyOf (I : Inputs) (text : String) (p : LayoutPlan) : Except String KeyPlan := do
  let pay ← payloadOf text (32 * p.payloadWords)
  let word := fun (i : Nat) =>
    (pay.extract (32 * i) (32 * i + 32)).foldl (fun n b => 256 * n + b.toNat) 0
  KeyPlan.of "Halo2VerifyingKey" ((List.range p.payloadWords).map word).toArray
    (← jArray I.program "constants_be_hex").size (((← jNat I.program "program_len") + 31) / 32)
    (← jArray I.vk "fixed_commitments_compressed_hex").size
    (← jArray I.vk "permutation_commitments_compressed_hex").size

/-- **What the contract is linked to**: the key's hash is computed from the key's record; the
    quotient evaluator's length and hash are generation options. -/
def pinsOf (I : Inputs) (key : Option KeyPlan) : Except String Pins := do
  let quotient ← jObject (← jObject I.config "render") "quotient"
  let external ← match quotient.getStr? with
    | .ok _ => pure none        -- `"Inline"`
    | .error _ => do
        pure (some (← jNat quotient "runtime_len", ← hexNat (← jString quotient "codehash")))
  return {
    vkCodehash := key.map fun k => (keccak256 (ByteArray.mk k.runtime.toArray)).toNat
    certHash := ← hexNat (← jString I.cert "certificate_hash")
    quotient := external }

/-! ### The comparisons -/

/-- The first line that differs, or none. -/
def firstDiff (mine file : List String) : Option String :=
  (List.range (max mine.length file.length)).findSome? fun i =>
    if mine[i]? = file[i]? then none
    else some s!"DIFFER at line {i + 1}: printed {repr mine[i]?}, file {repr file[i]?}"

/-- Whether the check accepts a small block in a circuit's memory map, from no variable in scope and
    no generated word meaningful. The two regions are those the probe uses, below the key's payload
    and after the selector buckets, with the sizes the other parts give them. -/
def checks (p : LayoutPlan) (code : List PCode) : Bool :=
  let table : List (RegionName × Region) :=
    [(.out, ⟨p.low, (p.vkMptr - p.low) / 32⟩),
     (.inv, ⟨p.selectorAccMptr, (p.traceMptr - p.selectorAccMptr) / 32⟩)]
  if h : table.all (fun r => decide (r.2.base + 32 * r.2.words < 2 ^ 32)) = true then
    let start : SState :=
      { ns := [], K := [], D := DSet.all.kill p.low p.traceMptr, clean := true, flags := [] }
    match checkL ⟨Layout.ofRegions table none h, []⟩ none start 0 (toACodeL code) with
    | .ok R => R.nx.any (·.clean)
    | .error _ => false
  else false

/-- **One output**: the verdict and its report. -/
def runCase (I : Inputs) : Except String (Bool × String) := do
  let p ← layoutOf I
  let key ← I.key.mapM (keyOf I · p)
  let render ← jObject I.config "render"
  let P : ShellPlan :=
    { name := "Halo2Verifier", layout := p, pins := ← pinsOf I key
      trace := ← jBool render "trace", gasCheckpoints := ← jBool render "gas_checkpoints" }
  unless P.ok do throw "a value of the record does not fit its hole"
  let mine := solLines (shellLines P [])
  let head := (solLines (shellHead P)).length + 1 + (linesL 12 (mainIntro p.low)).length
  let file := I.verifier.splitOn "\n"
  let tail := mine.length - head
  let shell := firstDiff mine (file.take head ++ file.drop (file.length - tail))
  let keyDiff := match I.key, key with
    | some text, some k => firstDiff (solLines (keyLines k)) (text.splitOn "\n")
    | _, _ => none
  let small := checks p (abiGuardPC p.numInstanceCptr) && checks p (probePC p.probe 0)
  let say := fun (d : Option String) (n : Nat) => d.getD s!"EQUAL ({n} lines)"
  return (shell.isNone && keyDiff.isNone && small,
    s!"shell {say shell (head + tail)}; key \
      {match I.key with | some t => say keyDiff (t.splitOn "\n").length | none => "embedded"}; \
      guard and probe {if small then "accepted" else "REJECTED"}")

end Midfall.ShellCorpus

open Midfall.ShellCorpus in
/-- Compare every output in the directory given as the argument: exit code 0 when all are equal, 1
    otherwise, 2 for a wrong call. -/
def main (args : List String) : IO UInt32 := do
  let [root] := args
    | IO.eprintln "usage: midfall-shell-corpus <corpus/pin-outputs>"; return 2
  let entries := (← System.FilePath.readDir root).map (·.fileName) |>.qsort (· < ·)
  let mut good := true
  let mut n := 0
  let mut done : List String := []
  for name in entries do
    unless ← ((root : System.FilePath) / name / "Halo2Verifier.sol").pathExists do continue
    n := n + 1
    done := name :: done
    match runCase (← Inputs.read root name) with
    | .ok (ok, s) => IO.println s!"{name}: {s}"; good := good && ok
    | .error e => IO.println s!"{name}: FAILED: {e}"; good := false
  -- every folder of the list is compared here, those outside version 1 too
  if (← Midfall.Corpus.missing root [] done fun _ => true) ≠ 0 then good := false
  IO.println s!"{n} outputs: {if good && n > 0 then "OK" else "FAIL"}"
  return if good && n > 0 then 0 else 1
