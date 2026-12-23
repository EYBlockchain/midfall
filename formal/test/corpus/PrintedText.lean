import AssemblyPieces
import Corpus
import Midfall.Gen.Printable

/-!
# PrintedText: the trusted reader, run on printed and deployed contracts

## Purpose
Runs the reader of `Midfall.Spec.Text` on contracts that the Rust generator printed, and shows that
it reads what is there and refuses what it should.
1. **Recorded outputs** (`corpus/pin-outputs`): every verifier of the version that the reader knows
   is read; every other version is refused. For those read, the first assembly block is the argument
   guard; and the key contract's payload has the length and the Keccak-256 hash that the VERIFIER's
   text declares, two numbers the reader of the key does not see.
2. **The deployed Nightfall contracts**: the tokens of the two assembly blocks are those of the Lean
   trees the theorems speak of (`nightfallMain`), the generator's test `textOk` accepts the
   contracts, and the key contract gives the payload.
3. **Controls** on the Nightfall texts: changes that mean nothing to solc leave the tokens as they
   are; every other change gives other tokens or a refusal.
4. **Controls** on trees: for each way in which the printer can write a text that does not say what
   its tree says, a tree whose text is read as something else, and that the generator's test
   (`cstsOk` in `Midfall.Gen.Printable`) refuses.

    lake build midfall-printed-text
    .lake/build/bin/midfall-printed-text corpus/pin-outputs [<key contract .sol> <verifier .sol>]
    .lake/build/bin/midfall-printed-text --tokens <dir> corpus/pin-outputs [<key> <verifier>]

The second form writes to `dir` every text that the reader accepts, changed texts included, each
with the tokens read (`writeTokens`). `tools/solctokens.py` compares them with solc's own reading.

## Main definitions
* `corpusCase`, `nightfallCase`: parts 1 and 2.
* `Control`, `verifierControls`, `keyControls`: part 3. `treeControls`: part 4.
* `writeTokens`: the files for `tools/solctokens.py`.
* `main`: the run. Exit code 0 when everything is as it should be, 1 otherwise, 2 for a wrong call.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
None. The deployed files are read in place and not stored here.

## References
PLAN §3 decisions 59 and 75; `docs/SKELETON.md` §10; `corpus/pin-outputs/MANIFEST.md`.
-/
set_option autoImplicit false

namespace Midfall.PrintedText
open Midfall.Ir Midfall.Gen Midfall.Spec.Text Midfall.Nightfall

/-- The tokens of the argument guard for the address `n` of the number of public inputs. -/
def guardToks (n : Nat) : List Tok := tokensOf (toAstL (toCstL (abiGuardPC n)))

/-- The hash of a key contract's code. -/
def codeHash (payload : List UInt8) : Nat :=
  (keccak256 (ByteArray.mk (0xfe :: payload).toArray)).toNat

/-- Whether the output in `dir` is of the version the reader knows, from the generation options:
    a separate key, the quotient computed in place, no logs. -/
def isKnownVersion (config : JValue) : Except String Bool := do
  let render ← jObject config "render"
  return (← jString render "vk") = "Separate" && (render.getObjVal? "quotient" >>= (·.getStr?)).isOk
    && !(← jBool render "trace") && !(← jBool render "gas_checkpoints")

/-- **One recorded output**: the verdict and its report. `known`: the reader must read it. -/
def corpusCase (known : Bool) (verifier : String) (key : Option String) : Bool × String :=
  match readVerifier verifier with
  | none => (!known, if known then "NOT READ" else "refused, another version")
  | some fr =>
    if !known then (false, "READ, but another version") else
    let const := fun (x : String) => fr.consts.lookup x
    let guard' := (const "NUM_INSTANCE_CPTR").any fun n => fr.head = guardToks n
    match key.bind readKey with
    | none => (false, "the key contract is NOT READ")
    | some pay =>
        let len := const "EXPECTED_VK_PAYLOAD_LENGTH" = some pay.length
        let hash := const "EXPECTED_VK_CODEHASH_WORD" = some (codeHash pay)
        (guard' && len && hash, s!"{fr.consts.length} constants, {fr.main.length} tokens, \
          payload of {pay.length} bytes; guard {if guard' then "equal" else "DIFFERS"}, length \
          {if len then "equal" else "DIFFERS"}, hash {if hash then "equal" else "DIFFERS"}")

/-- The first place where two token lists differ. -/
def firstDiff (a b : List Tok) : String :=
  match (List.range (max a.length b.length)).find? fun i => a[i]? ≠ b[i]? with
  | none => s!"equal ({a.length} tokens)"
  | some i => s!"DIFFER at token {i}: text {repr (a.drop (i - 3) |>.take 8)}, tree \
      {repr (b.drop (i - 3) |>.take 8)}"

/-- **The deployed contracts** against the trees and the payload of the theorems. -/
def nightfallCase (d : Deployed) : Except String (Bool × List String) := do
  let P ← nightfallMain d
  let lines := shellLines (shellPlan d) (partsCst P.parts)
  let head := guardToks (shellPlan d).layout.numInstanceCptr
  let main := tokensOf (toAstL (partsCst P.parts))
  let some fr := readVerifier d.src | throw "the verifier is not read"
  let some pay := readKey d.key | throw "the key contract is not read"
  let ok := textOk (shellPlan d) (partsCst P.parts) (← shellKey d)
  let consts := fr.consts = constTable lines
  let payload := pay = d.pay.toList
  return (ok && consts && payload && fr.head = head && fr.main = main,
    [s!"the generator's test: {if ok then "passed" else "FAILED"}",
     s!"constants: {if consts then s!"equal ({fr.consts.length})" else "DIFFER"}",
     s!"first assembly block: {firstDiff fr.head head}", s!"main block: {firstDiff fr.main main}",
     s!"payload: {if payload then s!"equal ({pay.length} bytes)" else "DIFFERS"}"])

/-- What a change to a text must do. -/
inductive Effect
  /-- The reader reads the same: the change means nothing to solc. -/
  | same
  /-- The reader reads something else. -/
  | other
  /-- The reader refuses the text. -/
  | refused
  deriving DecidableEq, Repr

/-- A change: the first occurrence of `old` in the text, after the first occurrence of `after`,
    becomes `new`. -/
structure Control where
  /-- What it is. -/
  tag : String
  /-- Where to start looking. -/
  after : String := ""
  /-- The text replaced. -/
  old : String
  /-- The text put there. -/
  new : String
  /-- What it must do. -/
  effect : Effect

/-- Put `new` for the first `old` after `after`; none if there is none. -/
def Control.apply (c : Control) (text : String) : Option String := do
  let (pre, rest) ← if c.after.isEmpty then some ("", text) else
    match text.splitOn c.after with
    | p :: r :: rs => some (p ++ c.after, c.after.intercalate (r :: rs))
    | _ => none
  match rest.splitOn c.old with
  | p :: r :: rs => some (pre ++ p ++ c.new ++ c.old.intercalate (r :: rs))
  | _ => none

/-- The verdict on a control for a reader `read`. -/
def Control.run {α : Type} [DecidableEq α] (read : String → Option α) (text : String)
    (c : Control) : Bool × String :=
  match c.apply text with
  | none => (false, s!"{c.tag}: the text to change is NOT THERE")
  | some t =>
      let e := match read t, read text with
        | none, _ => Effect.refused
        | some a, some b => if a = b then .same else .other
        | some _, none => .other
      (e == c.effect, s!"{c.tag}: {repr e}{if e == c.effect then "" else ", WRONG"}")

/-- The line that opens the main block's helpers: inside the second assembly block. -/
def inMain : String := "// Helpers: modexp, transcript, EIP-2537 calls"

/-- **The controls on the verifier.** -/
def verifierControls : List Control :=
  let first := "let p := 0x2600"
  let decl := "    uint256 internal constant FR_MODULUS "
  [-- changes without meaning
   ⟨"a comment changed", inMain, "Inverse of a Fr scalar", "Nothing", .same⟩,
   ⟨"spaces and a comment between two tokens", inMain, first, "let   p // x\n  := 0x2600", .same⟩,
   ⟨"a number in another format", inMain, first, "let p := 9728", .same⟩,
   ⟨"a constant's value in another format", "", "EXPECTED_VK_LENGTH = 17057",
     "EXPECTED_VK_LENGTH = 0x42a1", .same⟩,
   ⟨"the layout guard before the probe", "", "            let scratch := 0x80",
     "            if gt(mload(0x40), 0x80) { revert(0, 0) }\n            let scratch := 0x80",
     .same⟩,
   ⟨"a constant's name for its value", inMain, "mstore(RETURN_MPTR, 1)", "mstore(0x80, 1)", .same⟩,
   -- the assembly
   ⟨"a number changed", inMain, first, "let p := 0x2601", .other⟩,
   ⟨"a name changed", inMain, first, "let q := 0x2600", .other⟩,
   ⟨"a built-in changed", inMain, "iszero(x)", "not(x)", .other⟩,
   ⟨"a space inside a name", inMain, "scalar_inv", "scalar inv", .other⟩,
   ⟨"a statement in a comment", inMain, first, "// let p := 0x2600", .other⟩,
   ⟨"a statement at the end of a comment line", inMain, "calls this only", "\n pop(0)//", .other⟩,
   ⟨"the first block's guard changed", "", "eq(calldataload(0x04), 0x40)",
     "eq(calldataload(0x04), 0x60)", .other⟩,
   ⟨"a string literal", inMain, first, "let p := \"a\"", .refused⟩,
   ⟨"a hexadecimal literal", inMain, first, "let p := hex\"26\"", .refused⟩,
   ⟨"a block comment", inMain, first, "/* */ let p := 0x2600", .refused⟩,
   ⟨"a carriage return in a comment, code behind it", inMain, "calls this only", "\r pop(0)",
     .refused⟩,
   ⟨"a line separator in a comment, code behind it", inMain, "calls this only", "\u2028 pop(0)",
     .refused⟩,
   ⟨"a tab", inMain, first, "let\tp := 0x2600", .refused⟩,
   ⟨"a letter after a number", inMain, first, "let p := 0x2600g", .refused⟩,
   ⟨"a decimal number with a leading zero", inMain, first, "let p := 09728", .refused⟩,
   ⟨"a number without digits", inMain, first, "let p := 0x", .refused⟩,
   ⟨"a colon alone", inMain, first, "let p : = 0x2600", .refused⟩,
   ⟨"a dot in a name", inMain, first, "let p := vk.slot", .refused⟩,
   ⟨"a brace too many", inMain, first, "let p := 0x2600 }", .refused⟩,
   ⟨"a brace missing", inMain, "scalar_inv(x) -> inv {", "scalar_inv(x) -> inv", .refused⟩,
   -- the constants
   ⟨"a constant's value changed", "", "RETURN_MPTR = 0x80", "RETURN_MPTR = 0xa0", .other⟩,
   ⟨"a constant defined twice", "", decl, "    uint256 internal constant FR_MODULUS = 1;\n" ++ decl,
     .refused⟩,
   ⟨"a constant with the name of a variable", "", decl,
     "    uint256 internal constant vk = 1;\n" ++ decl, .refused⟩,
   -- `leave` is no keyword of Solidity: solc allows the constant and ignores it in the block
   ⟨"a constant with the name of a word of Yul's", "", decl,
     "    uint256 internal constant leave = 0;\n" ++ decl, .refused⟩,
   ⟨"a constant that is an expression", "", "RETURN_MPTR = 0x80;", "RETURN_MPTR = 0x40 + 0x40;",
     .refused⟩,
   ⟨"a constant that is another constant", "", "RETURN_MPTR = 0x80;",
     "RETURN_MPTR = TRANSCRIPT_MPTR;", .refused⟩,
   ⟨"a constant with a unit", "", "RETURN_MPTR = 0x80;", "RETURN_MPTR = 128 wei;", .refused⟩,
   ⟨"a public constant", "", decl, "    uint256 public constant FR_MODULUS ", .refused⟩,
   -- the text around the blocks
   ⟨"the compiler version changed", "", "^0.8.24", "^0.8.30", .refused⟩,
   ⟨"a base contract", "", "contract Halo2VerifierFee12345B8 {",
     "contract Halo2VerifierFee12345B8 is Base {", .refused⟩,
   ⟨"another function", "", "    function verifyProof(",
     "    function f() external {}\n    function verifyProof(", .refused⟩,
   ⟨"a line of the constructor removed", "constructor(address",
     "        AUTHORIZED_VK = authorizedVk;", "", .refused⟩,
   ⟨"the mutability changed", "", ") external view returns", ") external returns", .refused⟩,
   ⟨"a block no longer marked", "address vk = AUTHORIZED_VK;", "assembly (\"memory-safe\") {",
     "assembly {", .refused⟩,
   ⟨"a statement between the blocks", "", "        address vk = AUTHORIZED_VK;",
     "        address vk = AUTHORIZED_VK; vk = address(0);", .refused⟩,
   ⟨"the key's address from elsewhere", "", "address vk = AUTHORIZED_VK;",
     "address vk = msg.sender;", .refused⟩,
   ⟨"a second contract", "RETURN_MPTR, 0x20)\n        }\n    }", "\n}", "\n}\ncontract C {}",
     .refused⟩,
   ⟨"the layout guard for another address", "", "            let scratch := 0x80",
     "            if gt(mload(0x40), 0x1000) { revert(0, 0) }\n            let scratch := 0x80",
     .refused⟩,
   -- below 0x80 are solc's own words: the constructor would deploy other code (register H7)
   ⟨"the probe's first scratch area at 0", "", "            let scratch := 0x80",
     "            let scratch := 0x00", .refused⟩,
   ⟨"the probe's second scratch area at 0x40", "", "            let msm_scratch :=",
     "            let msm_scratch := 0x40 //", .refused⟩,
   ⟨"a return in the probe", "", "            let msm_scratch :=",
     "            return(0, 0)\n            let msm_scratch :=", .refused⟩,
   ⟨"a precompile's address changed in the probe", "", "staticcall(gas(), 0x0b,",
     "staticcall(gas(), 0x0c,", .refused⟩]

/-- **The controls on the key contract.** -/
def keyControls : List Control :=
  [⟨"key: a comment changed", "", "// vk_digest", "// other", .same⟩,
   ⟨"key: a word changed", "", "0x0ef49337bc8032a9", "0x0ef49337bc8032aa", .other⟩,
   ⟨"key: a line removed", "", "mstore(add(payload, 0x0040)", "// ", .refused⟩,
   ⟨"key: an offset changed", "", "add(payload, 0x0040)", "add(payload, 0x0060)", .refused⟩,
   ⟨"key: the returned length changed", "", "return(runtime, 0x42a1)", "return(runtime, 0x42a0)",
     .refused⟩,
   ⟨"key: the first byte changed", "", "mstore8(runtime, 0xfe)", "mstore8(runtime, 0x00)",
     .refused⟩,
   ⟨"key: a statement more", "", "            return(runtime",
     "            mstore(payload, 0)\n            return(runtime", .refused⟩,
   ⟨"key: a word of more than 256 bits", "", "0x0ef49337bc8032a9", "0x10ef49337bc8032a9", .refused⟩,
   ⟨"key: the block marked by a comment", "", "        assembly {",
     "        /// @solidity memory-safe-assembly\n        assembly {", .refused⟩]

/-- What is read in a verifier, as data that can be compared. -/
def readTokens (text : String) : Option (List Tok × List Tok) :=
  (readVerifier text).map fun fr => (fr.head, fr.main)

/-- **The controls on trees**, printed with the one constant `A = 1`. -/
def treeControls : List (String × List Cst) :=
  let num := fun (n : Nat) => CExpr.lit n .dec
  let set := fun (x : String) => Cst.assign [x] (num 1)
  let note := Cst.trivia (.comment "a note")
  [("a comment in an `if` on one line", [.cond (num 1) [note, set "x"] true]),
   ("a comment at the end of a statement in an `if` on one line",
     [.cond (num 1) [.post 1 "a note" (set "x"), set "y"] true]),
   ("a comment at the end of the post block of a loop",
     [.forLoop [] (num 1) [set "x", note] [set "y"] .tall]),
   ("a line break in a comment", [.trivia (.comment "a note\nx := 1")]),
   ("a carriage return in a comment", [.trivia (.comment "a note\rx := 1")]),
   ("the tag of solc in a comment", [.trivia (.comment "/ @solidity memory-safe-assembly")]),
   ("a variable with the name of a keyword", [set "let"]),
   ("a variable with the name of a built-in", [set "add"]),
   ("a variable with the name of a constant", [set "A"]),
   ("a variable whose name is two words", [set "x y"]),
   ("a constant's name for another value", [.assign ["x"] (.lit 2 (.name "A"))]),
   ("a name that is no constant's", [.assign ["x"] (.lit 1 (.name "B"))]),
   ("the number 0 without a digit", [.assign ["x"] (.lit 0 (.hexPad 0))]),
   ("a `let` without a name", [.letDecl [] (some (num 1))]),
   ("an assignment without a name", [.assign [] (num 1)])]

/-- The verdict on a tree: the generator's test, and whether its printed text reads back as it. -/
def readsBack (body : List Cst) : Bool × Bool :=
  let T := asmTable [("A", 1)]
  (cstsOk T true body,
    readBody T 0 (codeLines (printL 12 body ++ "\n        }")) = some (tokensOf (toAstL body), []))

/-- A token as a line: its kind and its text. -/
def tokLine : Tok → String
  | .ident s => "i " ++ s
  | .num n => s!"n {n}"
  | .punct c => s!"p {c}"

/-- The constructor's probe of a verifier that the reader accepts, as it reads it. `readVerifier` checks
    this block (`isProbe`) and does not return it, so it is read again here, with the reader's own
    functions: the block after the two lines before which the reader starts it. None if it is not
    found, or is not a probe. -/
def readProbe (text : String) (consts : List (String × Nat)) : Option (List Tok) := do
  let start := "    function require_eip2537_precompiles() private view {".toList
  let ls := (codeLines text).dropWhile (· != start)
  let (ts, _) ← readBody (asmTable consts) 0 (ls.drop 2)
  if isProbe ts then some ts else none

/-- The assembly blocks that the reader found in a text, as lists of tokens, in the order of the text:
    the constructor's probe and the two blocks of `verifyProof` for a verifier, the constructor's for a
    key contract. None: refused. -/
def readBlocks (text : String) : Option (List (List Tok)) :=
  match readVerifier text with
  | some fr => some [(readProbe text fr.consts).getD [], fr.head, fr.main]
  | none => (readKey text).map fun pay =>
      [tokensOf (keyConstructor ((List.range (pay.length / 32)).map fun i =>
        ((pay.drop (32 * i)).take 32).foldl (fun n b => 256 * n + b.toNat) 0))]

/-- Write every text that the reader accepts to `dir` (`<n>.sol`), and beside it the tokens it read
    (`<n>.tok`: one token a line, `--` between two blocks). The texts: the recorded outputs, the two
    files `key` and `verifier`, and what the controls make of these two. -/
def writeTokens (dir : System.FilePath) (texts : List String) : IO Nat := do
  IO.FS.createDirAll dir
  let mut n := 0
  for t in texts do
    let some bs := readBlocks t | continue
    IO.FS.writeFile (dir / s!"{n}.sol") t
    IO.FS.writeFile (dir / s!"{n}.tok")
      ("\n--\n".intercalate (bs.map fun b => "\n".intercalate (b.map tokLine)))
    n := n + 1
  return n

end Midfall.PrintedText

open Midfall.PrintedText Midfall.Nightfall in
/-- See the module docstring. -/
def main (args : List String) : IO UInt32 := do
  if let "--tokens" :: dir :: root :: files := args then
    let outs := (← (System.FilePath.mk root).walkDir).filter (·.extension == some "sol")
    let mut texts := (← outs.mapM (IO.FS.readFile ·)).toList
    if let [k, v] := files then
      let key ← IO.FS.readFile k
      let src ← IO.FS.readFile v
      texts := texts ++ [key, src] ++ verifierControls.filterMap (·.apply src) ++
        keyControls.filterMap (·.apply key)
    IO.println s!"{← writeTokens dir texts} texts read, of {texts.length}"
    return 0
  let (root, files) ← match args with
    | [r] => pure (r, none)
    | [r, k, v] => pure (r, some (k, v))
    | _ => IO.eprintln "usage: midfall-printed-text <pin-outputs> [<key .sol> <verifier .sol>]"
           return 2
  let mut good := true
  let mut n := 0
  let mut done : List String := []
  -- the recorded outputs; those under `defects` have no file of options and are of the usual
  -- version
  let outputs ← (System.FilePath.mk root).walkDir
  for path in outputs.qsort (·.toString < ·.toString) do
    unless path.fileName == some "Halo2Verifier.sol" do continue
    let some dir := path.parent | continue
    let known ← if ← (dir / "generator_config.json").pathExists then
        IO.ofExcept (Midfall.jParse (← IO.FS.readFile (dir / "generator_config.json")) >>=
          isKnownVersion)
      else pure true
    let keyPath := dir / "Halo2VerifyingKey.sol"
    let key ← if ← keyPath.pathExists then some <$> IO.FS.readFile keyPath else pure none
    let (ok, s) := corpusCase known (← IO.FS.readFile path) key
    IO.println s!"{dir.fileName.getD ""}: {s}"
    good := good && ok
    n := n + 1
    done := dir.fileName.getD "" :: done
  -- every folder of the list is read here, those outside version 1 too (they must be refused)
  if (← Midfall.Corpus.missing root [] done fun _ => true) ≠ 0 then good := false
  IO.println s!"{n} recorded outputs"
  if let some (k, v) := files then
    let key ← IO.FS.readFile k
    let src ← IO.FS.readFile v
    match Deployed.of key src >>= nightfallCase with
    | .error e => IO.println s!"Nightfall: FAILED: {e}"; good := false
    | .ok (ok, ss) => for s in ss do IO.println s!"Nightfall: {s}"
                      good := good && ok
    for (ok, s) in verifierControls.map (·.run readTokens src) ++
        keyControls.map (·.run Midfall.Spec.Text.readKey key) do
      IO.println s!"control: {s}"
      good := good && ok
  for (tag, body) in treeControls do
    let (test, text) := readsBack body
    IO.println s!"tree: {tag}: test {if test then "PASSED" else "refused"}, \
      text {if text then "READS BACK" else "says something else"}"
    good := good && !test && !text
  IO.println (if good && n > 0 then "OK" else "FAIL")
  return if good && n > 0 then 0 else 1
