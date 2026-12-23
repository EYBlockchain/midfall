import Midfall.Gen.Print
import Midfall.Gen.ToCst
import Midfall.Ir.Helpers
import Midfall.Ir.Blocks.Transcript
import Midfall.Ir.Blocks.Opening
import Midfall.Ir.Blocks.Final
import TranscriptSegment
import KeyAndDispatch

/-!
# NightfallText: byte identity of printed pieces with the deployed Nightfall verifier

## Purpose
The executable `midfall-text-test`. It prints sixty pieces with the one printer
(`Midfall.Gen.Print`) and compares each, byte for byte, with a range of lines of the deployed
`Halo2VerifierFee12345B8.sol`, read at run time from the path given as the only argument: the
thirteen below, the twenty-seven of the key section and the quotient interpreter
(`KeyAndDispatch.lean`), and the twenty of the transcript segment
(`TranscriptSegment.lean`: the whole segment, lines 899–1232,
printed from the Nightfall plan record, and each of its builders). It then checks the record's
derived addresses against the deployed constants and runs the segment in the vendored Yul
interpreter for two records. Byte identity is tested, never proved (SPEC §9, "Text"). The expected
text is never embedded here.

## Main definitions
* The irregularities (test 2): `wsRegion` (a line of spaces), `gluedRegion` with `qPow5PF` (a
  comment glued to a closing brace), `tallLoopPC` (the `tall` loop layout).
* `batchInvert` (test 3): `batch_invert`, a helper written as a tree directly.
* `helpersRegion` (test 4): every helper from `scalar_inv` to `squeeze_to`, as one list.
* `slice`, `firstDiff`, `compare`, `main`: the comparison and the report.
* Tests 6–8 (the transcript segment, the record's facts, the runs) are defined in
  `TranscriptSegment.lean`; tests 9 and 10 (the key section, the interpreter) in
  `KeyAndDispatch.lean`.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
None. Exit code 0 when every piece is equal, every record fact holds and both runs pass, 1
otherwise, 2 when the file is missing or no argument is given.

## References
SPEC §9 ("Text"); PLAN §3 decision 42; `docs/contract-improvements.md` D4.
-/
set_option autoImplicit false

namespace Midfall.TextTest
open YulSemantics YulSemantics.EVM Midfall.Ir Midfall.Gen

/-! ### Tree shorthands -/

/-- A variable. -/
abbrev xv (x : String) : CExpr := .var x
/-- A literal in the templates' `hex` format. -/
abbrev xh (k : Nat) : CExpr := .lit k .hexEven
/-- A decimal literal. -/
abbrev xd (k : Nat) : CExpr := .lit k .dec
/-- A built-in call. -/
abbrev xb (o : EVM.Op) (as : List CExpr) : CExpr := .builtin o as
/-- `mulmod(a, b, r)`. -/
abbrev xmm (a b : CExpr) : CExpr := xb .mulmod [a, b, xv "r"]
/-- `let x := e`. -/
abbrev sLet (x : String) (e : CExpr) : Cst := .letDecl [x] (some e)
/-- `x := e`. -/
abbrev sSet (x : String) (e : CExpr) : Cst := .assign [x] e
/-- An expression statement. -/
abbrev sDo (e : CExpr) : Cst := .expr e
/-- A comment line. -/
abbrev sC (s : String) : Cst := .trivia (.comment s)
/-- A blank line. -/
abbrev sB : Cst := .trivia .blank

/-! ### Test 2: the irregularities -/

/-- 2a. Lines 1585–1607: a line of 16 spaces among comments. -/
def wsRegion : List Cst :=
  [sLet "q_top" (xd 0), sC "q_has_top = 0 means the VM stack is empty.",
   sLet "q_has_top" (xd 0), sB,
   sC "q_program opcode summary:",
   sC "  0x01/0x09 push const       0x02/0x05 push memory",
   sC "  0x03/0x04 push token ptr   0x06 add, 0x07 mul, 0x08 neg",
   sC "  0x0a fold main identity    0x0b fold selector identity",
   sC "  0x0c..0x11 add/mul const or memory into top",
   sC "  0x12..0x16 fused add-mul runs",
   sC "  0x17/0x18 reserved",
   sC "  0x19 native permutation    0x1b native heavy identity",
   sC "  0x1c LIN7                 0x1d BILIN7_ROW",
   sC "  0x1e BILIN7_PAIRWISE      0x1f native lookup",
   sC "  0x20 POW5                 0x21 MODARITH7",
   sC "  0x22 AFFINE_SUM", sC "",
   sC "The default IVC verifier uses one physical encoding for the",
   sC "logical VM: compact byte-oriented opcodes with variable-width",
   sC "operands, dynamic runs, and limb-aware cases.",
   .trivia (.spaces 16),
   sC "Byte-oriented encoding: opcodes are one byte followed by",
   sC "variable-width operand bytes."]

/-- 2b. `q_pow5`, whose closing brace carries the next partial's first comment. -/
def qPow5PF : PFn where
  pre := [.blank, .shifted 4 "Optional quotient helper functions. Each one is rendered only",
    c' "when the Rust lowering pass recognized the corresponding",
    c' "expression shape in this generated verifier. They are pure Fr",
    c' "helpers and share the same FR_MODULUS as the surrounding",
    c' "numerator block.",
    c' "VK-specialized identity helper for Poseidon S-box terms.", c' "",
    c' "Rust source shape:",
    c' "  circuits/src/hash/poseidon/poseidon_chip.rs::sbox",
    c' "  full_round_gate / partial_round_gate",
    c' "  circuits/src/hash/poseidon/round_skips.rs::RoundId", c' "",
    c' "The Rust verifier only sees this as an Expression tree from",
    c' "`vk.cs.gates`; the generator emits q_pow5 after recognizing five",
    c' "equal multiplicative factors. It is a codegen shortcut for x^5,",
    c' "not a separate verifier rule."]
  name := "q_pow5"
  params := ["x"]
  rets := ["z"]
  body := [.letE "q_r" (pn "FR_MODULUS" frMod),
           .letE "x2" (pmulmod (pv "x") (pv "x") (pv "q_r")),
           .assign "z" (pmulmod (pv "x") (pmulmod (pv "x2") (pv "x2") (pv "q_r")) (pv "q_r"))]

/-- 2b. Lines 1313–1340. -/
def gluedRegion : List Cst :=
  toCstL [.ifNZ (.op1 .iszero (pv "success")) [.revert0] true] ++
  postLast 12 bar qPow5PF.toCst ++
  [sC "Batched identity numerator / linearization target.", sC "",
   sC "This block does not evaluate the quotient polynomial h(x), and",
   sC "the proof does not provide an h(x) scalar to trust. Instead it:", sC ""]

/-- 2c. Lines 1289–1297: the `tall` loop, as code (19 instances; the Lagrange values read at
    `lag[j]`, a region name invented for the test). -/
def tallLoopPC : PCode :=
  .forN 19 [.letE "instance_cptr" (pn "INSTANCE_CPTR" 0x1ee4),
            .letE "instance_cptr_end" (padd (pv "instance_cptr") (ph 0x0260))]
    (.op2 .lt (pv "instance_cptr") (pv "instance_cptr_end"))
    (fun _ => [.assign "instance_cptr" (padd (pv "instance_cptr") (ph 0x20)),
               .assign "l_i_cptr" (padd (pv "l_i_cptr") (ph 0x20))])
    (fun j => [.assign "instance_eval" (.op3 .addmod (pv "instance_eval")
      (pmulmod (.load (pv "l_i_cptr") (.ex "lag") j) (.cd (pv "instance_cptr")) (pv "r"))
      (pv "r"))])
    .tall

/-! ### Test 3: `batch_invert`, a tree written directly -/

/-- The modexp frame stores at base `b` (lines 467–472 and 499–504), then the flag call. -/
def modexpFrame (b x : String) : List Cst :=
  [sDo (xb .mstore [xb .add [xv b, xh 0x00], xh 0x20]),
   sDo (xb .mstore [xb .add [xv b, xh 0x20], xh 0x20]),
   sDo (xb .mstore [xb .add [xv b, xh 0x40], xh 0x20]),
   sDo (xb .mstore [xb .add [xv b, xh 0x60], xv x]),
   sDo (xb .mstore [xb .add [xv b, xh 0x80], xb .sub [xv "r", xd 2]]),
   sDo (xb .mstore [xb .add [xv b, xh 0xa0], xv "r"]),
   sSet "ret" (xb .staticcall [xb .gas [], xh 0x05, xv b, xh 0xc0, xv b, xh 0x20]),
   sSet "ret" (xb .and [xv "ret", xb .eq [xb .returndatasize [], xh 0x20]])]

/-- `ret := 0` then `leave`, in an `if` on several lines. -/
def failIf (c : CExpr) : Cst := .cond c [sSet "ret" (xd 0), .leave] false

/-- Lines 434–525: `batch_invert` with its comments. -/
def batchInvert : List Cst :=
  [sC "Invert a contiguous run of Fr words in-place using Montgomery's",
   sC "batch inversion trick:", sC "  1. write prefix products to scratch;",
   sC "  2. invert the total product once with modexp;",
   sC "  3. walk backward to recover each individual inverse.", sC "",
   sC "The function returns a boolean instead of reverting so callers",
   sC "can combine it with other `success` plumbing until a section",
   sC "boundary decides whether to fail closed.",
   .funDef "batch_invert" ["success", "mptr_start", "mptr_end", "scratch_mptr", "r"] ["ret"] (
    [sSet "ret" (xv "success"),
     .cond (xb .iszero [xv "ret"]) [.leave] true,
     sC "Memory ranges must be forward and word-aligned by",
     sC "construction; a reversed range is always a codegen error.",
     failIf (xb .lt [xv "mptr_end", xv "mptr_start"]), sB,
     sLet "count_bytes" (xb .sub [xv "mptr_end", xv "mptr_start"]),
     sC "Empty batch is valid and leaves memory untouched.",
     .cond (xb .iszero [xv "count_bytes"]) [.leave] true, sB,
     sC "Fast path for a single denominator: avoid prefix scratch and",
     sC "just run one modexp inverse in place.",
     .cond (xb .eq [xv "count_bytes", xh 0x20])
       ([sLet "x" (xb .mload [xv "mptr_start"]), failIf (xb .iszero [xv "x"]), sB,
         sLet "single_scratch" (xv "scratch_mptr")] ++ modexpFrame "single_scratch" "x" ++
        [.cond (xv "ret") [sDo (xb .mstore [xv "mptr_start", xb .mload [xv "single_scratch"]])]
           true, .leave]) false, sB,
     sC "Forward pass: scratch stores prefix products up to, but not",
     sC "including, the final element. `gp` becomes the total product.",
     sLet "gp_mptr" (xv "scratch_mptr"),
     sLet "gp" (xb .mload [xv "mptr_start"]),
     sLet "mptr" (xb .add [xv "mptr_start", xh 0x20]),
     .forLoop [] (xb .lt [xv "mptr", xb .sub [xv "mptr_end", xh 0x20]]) []
       [sSet "gp" (xmm (xv "gp") (xb .mload [xv "mptr"])),
        sDo (xb .mstore [xv "gp_mptr", xv "gp"]),
        sSet "mptr" (xb .add [xv "mptr", xh 0x20]),
        sSet "gp_mptr" (xb .add [xv "gp_mptr", xh 0x20])] .line,
     sSet "gp" (xmm (xv "gp") (xb .mload [xv "mptr"])),
     sC "A zero total product means at least one denominator was",
     sC "zero, so no batch inverse exists.",
     failIf (xb .iszero [xv "gp"]), sB,
     sC "Invert the total product once."] ++ modexpFrame "gp_mptr" "gp" ++
    [sLet "all_inv" (xb .mload [xv "gp_mptr"]), sB,
     sC "Backward pass: derive each inverse from the inverted total",
     sC "product and the saved prefix products.",
     sLet "first_mptr" (xv "mptr_start"),
     sLet "second_mptr" (xb .add [xv "first_mptr", xh 0x20]),
     sSet "gp_mptr" (xb .sub [xv "gp_mptr", xh 0x20]),
     .forLoop [] (xb .lt [xv "second_mptr", xv "mptr"]) []
       [sLet "inv" (xmm (xv "all_inv") (xb .mload [xv "gp_mptr"])),
        sSet "all_inv" (xmm (xv "all_inv") (xb .mload [xv "mptr"])),
        sDo (xb .mstore [xv "mptr", xv "inv"]),
        sSet "mptr" (xb .sub [xv "mptr", xh 0x20]),
        sSet "gp_mptr" (xb .sub [xv "gp_mptr", xh 0x20])] .line,
     sLet "inv_first" (xmm (xv "all_inv") (xb .mload [xv "second_mptr"])),
     sLet "inv_second" (xmm (xv "all_inv") (xb .mload [xv "first_mptr"])),
     sDo (xb .mstore [xv "first_mptr", xv "inv_first"]),
     sDo (xb .mstore [xv "second_mptr", xv "inv_second"])])]

/-! ### Test 4: the helpers of lines 313–426 -/

/-- Lines 313–426 as one list of trees: `scalar_inv` with the banner, `transcript_init`,
    `common_word`, `common_uncompressed_g1`, a blank line, `squeeze_to`, a blank line. -/
def helpersRegion : List Cst :=
  (scalarInvPF 0x2600 0).toCst ++ (transcriptInitPF 0x80).toCst ++ (commonWordPF 0).toCst ++
    (g1PF 0).toCst ++ [.trivia .blank] ++ (squeezePF 0x80 7 .ch 0).toCst ++ [.trivia .blank]

/-! ### The comparison -/

/-- Lines `a … b` (1-based, inclusive) of `txt`, joined by newlines. -/
def slice (txt : String) (a b : Nat) : String :=
  "\n".intercalate (((txt.splitOn "\n").drop (a - 1)).take (b - a + 1))

/-- The first position where `x` and `y` differ, with up to 20 more characters of each. -/
def firstDiff (x y : String) : Option (Nat × String × String) :=
  let rec go (i : Nat) : List Char → List Char → Option (Nat × String × String)
    | [], [] => none
    | a :: as, b :: bs => if a = b then go (i + 1) as bs
        else some (i, String.ofList (a :: as.take 20), String.ofList (b :: bs.take 20))
    | as, bs => some (i, String.ofList (as.take 20), String.ofList (bs.take 20))
  go 0 x.toList y.toList

/-- Compare the printed text `mine` with lines `a … b` of `txt`; print one line; `true` when
    equal. -/
def compare (txt tag : String) (a b : Nat) (mine : String) : IO Bool := do
  let exp := slice txt a b
  match firstDiff mine exp with
  | none =>
      IO.println s!"{tag} lines {a}-{b}: EQUAL ({exp.length} chars)"
      pure true
  | some (i, m, e) =>
      IO.println s!"{tag} lines {a}-{b}: DIFFER at char {i}: printed {repr m}, file {repr e}"
      pure false

/-- The comparisons: tag, first and last line, printed text; the thirteen of tests 1–5, then the
    twenty of the transcript segment (test 6), then the twenty-seven of tests 9 and 10.
    Tests 5a–5d print the call sites, the glue and the return block with the deployed constants
    (`X4_MPTR = 0x6ac0`,
    `TRANSCRIPT_MPTR = RETURN_MPTR = 0x80`); the annotations (word counts, slot indices, the
    call site's number) are not printed and are set to 0. -/
def comparisons : List (String × Nat × Nat × String) :=
  [("1a advice loop", 992, 1004, printL 12 (advLoopPC 1 15 25 0).toCst),
   ("1b squeeze_to", 414, 425, printL 12 (squeezePF 0x80 7 .ch 0).toCst),
   ("1c x4 and v", 3197, 3213, printL 20 (toCstL (x4BlockPC 5 true 0x6e60))),
   ("1d scalar_inv", 313, 338, printL 12 (scalarInvPF 0x2600 0).toCst),
   ("2a spaces line", 1585, 1607, printL 16 wsRegion),
   ("2b glued comment", 1313, 1340, printL 12 gluedRegion),
   ("2c tall for", 1289, 1297, printL 16 tallLoopPC.toCst),
   ("3 batch_invert", 434, 525, printL 12 batchInvert),
   ("4 helpers 313-426", 313, 426, printL 12 helpersRegion),
   ("5a squeeze call x4", 1210, 1210, printL 12 (sqCallPC (pn "X4_MPTR" 0x6ac0) 0x80 0 0).toCst),
   ("5b scalar_inv call", 3181, 3181, printL 20 (siCallPC "dx0_inv" "dx0" 0).toCst),
   ("5c let x4", 3193, 3193, printL 20 (x4GluePC 0x6ac0 0).toCst),
   ("5d return", 3489, 3492, printL 12 (toCstL (finalPC 0x80)))] ++ segmentComparisons ++
  keyAndDispatchComparisons

end Midfall.TextTest

open Midfall.TextTest in
/-- Run the comparisons against the file named by the only argument, then the record facts and
    the two runs. Exit code 0 when all pass, 1 otherwise, 2 when the argument or the file is
    missing. -/
def main (args : List String) : IO UInt32 := do
  let [path] := args
    | IO.eprintln "usage: midfall-text-test <path to Halo2VerifierFee12345B8.sol>"; pure 2
  unless ← System.FilePath.pathExists path do
    IO.eprintln s!"midfall-text-test: file not found: {path}"
    return 2
  let txt ← IO.FS.readFile path
  let mut bad := 0
  for (tag, a, b, mine) in comparisons do
    unless ← compare txt tag a b mine do bad := bad + 1
  IO.println s!"{comparisons.length} comparisons, {bad} differ"
  let mut badF := 0
  for (tag, d, e) in planFacts do
    let ok := d == e
    unless ok do badF := badF + 1
    IO.println s!"7 record {tag}: derived {d}, deployed {e}: {if ok then "EQUAL" else "DIFFER"}"
  let r1 ← runChecks "8a run, Nightfall record" nightfallPlan
  let r2 ← runChecks "8b run, small record" smallPlan
  let fine := bad = 0 && badF = 0 && r1 && r2
  IO.println s!"record facts: {planFacts.length - badF}/{planFacts.length}; runs: \
    {if r1 && r2 then "OK" else "FAIL"}"
  pure (if fine then 0 else 1)
