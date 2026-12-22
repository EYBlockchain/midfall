import Midfall
import DeployedProgram

/-!
# Harness: comparing printed pieces with the deployed contract, and checking them

## Purpose
What every part of the test `midfall-nightfall` shares: the two deployed files as read, a printed
piece with the lines it must equal, a run of the check on a segment, the memory layout of the
deployed contract, and the state a segment starts from. Each part of the contract has its own file
(`ShellPieces`, `AccumulatorPieces`, …) that gives pieces and check runs; `NightfallMain` runs them
all. No deployed text is stored here.

## Main definitions
* `Deployed`: the verifier's text, the key's text, the payload, the verifier's lines.
* `Piece`, `Piece.run`: a printed text, the file and lines it must equal, and the comparison.
* `CheckRun`, `CheckRun.run`: code, its helpers and its start state, and the check's verdict.
* `nightfallMap`, `nightfallLayout`: the deployed memory map in the regions of
  `Midfall.Ir.Blocks.Regions`, with the deployed payload as the read-only region.
* `segStart`: the start state of a segment checked alone.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
A segment checked alone starts from a state it does not justify: the persistent words (`data`, `vk`)
count as meaningful, the scratch does not. The check of the whole block from the entry state, in
`AssemblyPieces`, shows that every word read was written.

## References
SPEC §6, §9 ("Text"); PLAN §3 decisions 53 and 62; `test/nightfall/README.md`.
-/
set_option autoImplicit false

namespace Midfall.Nightfall
open Midfall.Ir Midfall.Gen Midfall.QvmTest
open YulSemantics.EVM (U256)

/-! ### The deployed files -/

/-- The deployed contracts, as read when the test runs. -/
structure Deployed where
  /-- The verifier's text. -/
  src : String
  /-- The key contract's text. -/
  key : String
  /-- The verifier's lines; line `n` of the file is entry `n - 1`. -/
  srcLines : Array String
  /-- The key contract's lines. -/
  keyLines : Array String
  /-- The payload in the key contract. -/
  pay : Array UInt8

/-- The two texts, split and with the payload read. -/
def Deployed.of (key src : String) : Except String Deployed := do
  return { src, key, srcLines := (src.splitOn "\n").toArray, keyLines := (key.splitOn "\n").toArray,
           pay := ← payloadOf key payloadLen }

/-- Lines `a … b` of the verifier (1-based, inclusive), joined by newlines. For the parts that read
    generated code from the text (identities, trash steps), not to compare with itself. -/
def Deployed.slice (d : Deployed) (a b : Nat) : String :=
  "\n".intercalate (d.srcLines.extract (a - 1) b).toList

/-- Word `i` of the payload. -/
def Deployed.word (d : Deployed) (i : Nat) : Nat :=
  (d.pay.extract (32 * i) (32 * i + 32)).foldl (fun n b => 256 * n + b.toNat) 0

/-! ### Comparing text -/

/-- A printed text and the lines it must equal. -/
structure Piece where
  /-- What it is, for the report. -/
  tag : String
  /-- The first line. -/
  first : Nat
  /-- The last line. -/
  last : Nat
  /-- The printed text, without a final newline. -/
  text : String
  /-- The lines are the key contract's, not the verifier's. -/
  ofKey : Bool := false

/-- A piece of the main block or of a helper: trees printed at indentation `ind`. -/
def piece (tag : String) (a b ind : Nat) (cs : List Cst) : Piece := ⟨tag, a, b, printL ind cs, false⟩

/-- **Compare a piece with the file**; the report names the first line that differs. -/
def Piece.run (d : Deployed) (p : Piece) : Bool × String :=
  let file := ((if p.ofKey then d.keyLines else d.srcLines).extract (p.first - 1) p.last).toList
  let mine := p.text.splitOn "\n"
  let n := p.last + 1 - p.first
  let where' := s!"{p.tag}, {if p.ofKey then "key " else ""}lines {p.first}-{p.last}"
  match (List.range (max mine.length n)).find? fun i => mine[i]? ≠ file[i]? with
  | none => (true, s!"{where'}: EQUAL ({n} lines)")
  | some i => (false, s!"{where'}: DIFFER at line {p.first + i}:\n    printed {repr mine[i]?}\n    \
      file    {repr file[i]?}")

/-! ### Checking code -/

/-- A run of the check on a part of the main block. -/
structure CheckRun where
  /-- What it is, for the report. -/
  tag : String
  /-- The helpers the code calls (`PFn.sig` of each). -/
  fns : Fns
  /-- The state the part starts from. -/
  start : SState
  /-- The number of the first precompile call. -/
  site : Nat := 0
  /-- The code, as printed. -/
  code : List PCode := []
  /-- The code the check reads: `code` without its decorations. -/
  acode : List ACode := toACodeL code
  /-- The fixed tables the code stages, by region name. -/
  tabs : List (RegionName × List Nat) := []
  /-- What the check must say: `false` for a control that must be rejected. -/
  accept : Bool := true

/-- **The deployed memory map**; V l.n is line n of the verifier. -/
def nightfallMap : MainMap where
  low := 0x80                          -- `TRANSCRIPT_MPTR`
  frame := 0x2600                      -- the literal in `scalar_inv` (V l.321)
  vk := vkMptr
  dataBase := challengeMptr
  sel := selMptr
  nsel := selBytes / 32
  numer := numerMptr
  spow := spowMptr
  npow := powBound
  stack := stackMptr
  top := stackEnd

/-- The table of regions, computed once. -/
def nightfallTable : List (RegionName × Region) := nightfallMap.table

/-- **The layout of the deployed contract**, with the deployed payload as the read-only region.
    `tabs` are the fixed tables of the part checked (`Midfall.Ir.Layout.tabs`): those the opening
    stages, each a list of addresses, all at the first word after the selector buckets
    (`Midfall.Ir.evalTab`). -/
def nightfallLayout (d : Deployed) (tabs : List (RegionName × List Nat) := []) : Layout :=
  Layout.ofRegions nightfallTable (some ⟨"vk", "vk", d.pay⟩) (by decide) tabs

/-- **The start state of a part checked alone.** `names` are the names in scope besides `r`,
    `success`, `vk` and `shell_selector` (innermost first), `known` the values known besides `r`'s.
    The payload and the words of `data` are meaningful; no scratch word is. -/
def segStart (names : List String := []) (known : List (String × Nat) := []) : SState :=
  { ns := names ++ ["success", "r", "vk", "shell_selector"]
    K := known.map (fun p => (p.1, BitVec.ofNat 256 p.2)) ++ [("r", BitVec.ofNat 256 frMod)]
    D := (DSet.all.kill nightfallMap.low nightfallMap.vk).kill nightfallMap.sel nightfallMap.top
    clean := true
    flags := [] }

/-- **Run the check**, and count the precompile calls. -/
def CheckRun.run (d : Deployed) (c : CheckRun) : Bool × String :=
  let code := c.acode
  let verdict := checkL ⟨nightfallLayout d c.tabs, c.fns⟩ none c.start 0 code
  let sites := sitesL code c.site
  let ok := (match verdict with | .ok _ => true | .error _ => false) && sites.isSome
  let what := match verdict with
    | .error e => s!"REJECTED: {(repr e).pretty.take 400}"
    | .ok R => match R.nx with
        | none => "accepted, never ends normally"
        | some S => s!"accepted, ends {if S.clean then "clean" else "with an untested failure"}, \
            names {S.ns.length}, flags {S.flags}"
  let calls := match sites with
    | some n => s!"calls {c.site} to {n}"
    | none => "WRONG CALL NUMBERS"
  (ok == c.accept, s!"{c.tag}: {what}; {calls}{if c.accept then "" else " (a control: must be \
    rejected)"}")

end Midfall.Nightfall
