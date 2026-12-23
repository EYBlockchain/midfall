import Midfall.Spec.Shell

/-!
# Midfall.Spec.Text: what the printed contracts say, read back from their text

## Purpose
Every other statement is about the trees `A.main` and `A.headGuard` and the bytes `A.payload`. What
is compiled and deployed is two texts, `A.verifierSol` and `A.vkSol`. This file has the small
**reader** that ties them together. The statement `Statements.PrintedText` says that the two texts,
read back, are the trees and the bytes the theorems speak of (`Printed`). Layer: the statements
(SPEC §3). It imports neither the printer nor any proof.

**Trusted: a reviewer must believe this file.** The claim to believe is: *when `readVerifier` or
`readKey` succeeds, solc sees in the text what the result says, or refuses the text.* The reader has
no parser. It compares the tokens of a text with the tokens a tree is written with.

## How the reader follows solc
* **Lines and comments.** A text is a list of lines. The reader drops comments (`//` to the end of
  the line) and lines with nothing else, and nothing more (`codeLines`). Two things could make solc
  read a comment, and a comment with either is not dropped, so that the text is refused:
  * solc ends a comment not only at a newline but at seven characters (`isLineEnd`): code could
    stand behind a carriage return and be invisible here;
  * the documentation tag `@solidity` (`/// @solidity memory-safe-assembly`) changes how the
    assembly block after it is compiled.
* **Tokens** (`lex`). In an assembly block solc knows names, numbers, string literals, `hex"…"`,
  and the signs `( ) { } , := ->` (also `:`, for types, and `.` inside names). The reader knows
  names, decimal and `0x…` numbers and those signs; the others are refused, as is any other
  character.
  * Names and numbers are maximal runs of letters, digits, `_` and `$`. solc splits a text in the
    same places. A run that starts with a digit must be a number to its end: `12a`, `0x`, `007` and
    `1e5` are refused, the first three by solc too.
  * A number is its value: `0x20`, `0x0020` and `32` are one token.
  * **Keywords are not special here**: `let` and `if` are names like the others. On the other side,
    a tree in which a variable or a function has the name of a keyword or of a built-in gets a token
    that no text has (`nameTok`), so the two uses of a word are never confused.
* **Constants.** In an assembly block solc replaces the name of a Solidity constant by its value,
  and `true` and `false` are the numbers 1 and 0. The reader does the same while it reads the block
  (the argument `T` of `lex`). It takes only declarations
  `uint256 internal constant NAME = number;`, no name twice, no name of a variable of
  `verifyProof`: there solc means the variable (`namesInScope`), and no word of Yul's: solc allows a
  constant `leave`, which is no keyword of Solidity, and still reads `leave` in a block as the
  statement.
* **The Solidity around the blocks** is compared character by character with the text written out in
  `readVerifier` and `readKey`; the holes are the contract's name, the constants, and, in the
  constructor's probe, three numbers (two are addresses, from `0x80` on) and whether the layout
  guard stands before it. The end of a
  block is the line `        }` at which every brace opened in the block is closed.
* **Layout.** Between two tokens, spaces and line ends mean nothing to solc. The tabs it also allows
  are refused.

## Main definitions
* `Tok`: a token. `lex`: the tokens of a line. `readNum`: the value of a number.
* `codeLines`: a text's lines without comments. `readBody`: an assembly block's tokens.
* `tokensOf`: the tokens a Yul block is written with.
* `Frame`, `readVerifier`: what is read in `Halo2Verifier.sol`.
* `readKey`: the payload that `Halo2VerifyingKey.sol` deploys.
* `Printed`: the two texts of an output say what the theorems speak of.

## Main statements
None (definitions only). `Printed` holds of every output of `Midfall.gen`: `gen_printedText` in
`Midfall.Proofs.Text.Stage`.

## Proof strategy
Not applicable (definitions only).

## Assumptions
None in Lean; the claim to believe is under Purpose. Beside it stands what was trusted before: that
solc compiles the Solidity around the blocks to `Shell.runtime` (SPEC §12), and the two blocks to
the Yul they contain.

**Not covered.** The text of a refused contract may still compile. Text that solc refuses may be
accepted: then there is no contract. The kinds known, found by giving 846 texts to this reader and
to solc 0.8.30 and 0.8.35 (the list need not be complete):
* a number above 256 bits;
* two variables of one name;
* a constant of 39 to 41 hexadecimal digits, which Solidity takes for an address;
* a contract whose name is a reserved word or the name of a local variable (`address`, `success`,
  `scratch`, `x`; for the key contract `payload`, `runtime`);
* a constant named `require`, `this`, `super` or `type`.

The generator prints none of them. In those 846 texts none was accepted here and compiled by solc
to other code than the reader says. The statement says nothing on the values of the constants
beyond their use in the two blocks: with a wrong `EXPECTED_VK_LENGTH` the constructor reverts, and
there is no contract either.

That two different trees never have the same tokens is proved, for tokens that come from a text
(`tokensOf_inj` in `Midfall/Proofs/Text/Unique.lean`): nobody has to believe it.

## References
PLAN §3 decisions 59 and 75; `docs/SKELETON.md` §10; SPEC §9, "Text to tree". The Yul grammar is in
the Solidity documentation, "Yul", "Specification of Yul"; line ends and tokens are those of
`liblangutil/Scanner.cpp` in solc's sources.
-/

set_option autoImplicit false

namespace Midfall.Spec.Text

open YulSemantics YulSemantics.EVM

/-! ### Tokens -/

/-- **A token.** `punct` is a sign: `( ) { } ,`, `:` for `:=` and `>` for `->`; and `=` and `;`,
    which occur in the declaration of a constant. `punct '?'` is no sign: `tokensOf` puts it where a
    tree has something that no text read here can say. -/
inductive Tok
  /-- A name or a keyword. -/
  | ident (s : String)
  /-- A number, by its value. -/
  | num (n : Nat)
  /-- A sign. -/
  | punct (c : Char)
  deriving DecidableEq, Repr

open Tok (ident punct)

/-- The characters of names and numbers. -/
def isWordChar (c : Char) : Bool := c.isAlphanum || c == '_' || c == '$'

/-- The value of a list of digits in base `b`, at most 16; `n` is the value of the digits before. -/
def readDigits (b n : Nat) : List Char → Option Nat
  | [] => some n
  | c :: cs =>
      let d := if c.isDigit then c.toNat - '0'.toNat
        else if 'a' ≤ c ∧ c ≤ 'f' then c.toNat - 'a'.toNat + 10 else b
      if d < b then readDigits b (b * n + d) cs else none

/-- **The value of a number**: `0x` and hexadecimal digits, or decimal digits, of which the first is
    not 0 unless it is the only one. -/
def readNum : List Char → Option Nat
  | ['0'] => some 0
  | '0' :: 'x' :: c :: cs => readDigits 16 0 (c :: cs)
  | '0' :: _ => none
  | cs => readDigits 10 0 cs

/-- **The token of a word**, a run of word characters: a number if it starts with a digit; else a
    name, replaced by its value when the table `T` has one. No token for the empty word. -/
def wordTok (T : List (String × Nat)) : List Char → Option (List Tok)
  | [] => some []
  | c :: cs =>
      if c.isDigit then (readNum (c :: cs)).map fun n => [.num n]
      else match T.lookup (String.ofList (c :: cs)) with
        | some n => some [.num n]
        | none => some [.ident (String.ofList (c :: cs))]

/-- **The tokens of a line** without comments; `none` when it has anything else than words, spaces
    and signs. `w` is the word begun before the line's first character: empty at the start, longer
    at each word character, and a token at the first character that is none. -/
def lex (T : List (String × Nat)) (w : List Char) : List Char → Option (List Tok)
  | [] => wordTok T w
  | ':' :: '=' :: cs => do return (← wordTok T w) ++ punct ':' :: (← lex T [] cs)
  | '-' :: '>' :: cs => do return (← wordTok T w) ++ punct '>' :: (← lex T [] cs)
  | c :: cs =>
      if isWordChar c then lex T (w ++ [c]) cs
      else if c = ' ' then do return (← wordTok T w) ++ (← lex T [] cs)
      else if c ∈ ['(', ')', '{', '}', ',', '=', ';'] then do
        return (← wordTok T w) ++ punct c :: (← lex T [] cs)
      else none

/-! ### The tokens of a tree -/

/-- The words with a meaning of their own in Yul's grammar. -/
def keywords : List String :=
  ["let", "function", "if", "switch", "case", "default", "for", "break", "continue", "leave"]

/-- The word `x` cannot be the name of a variable or of a function. -/
def isReserved (x : String) : Bool := keywords.contains x || (EVM.parse x).isSome

/-- The token of a variable's or function's name in a tree; no text has a reserved one. -/
def nameTok (x : String) : Tok := if isReserved x then punct '?' else ident x

/-- Lists of tokens, with commas between them. -/
def commas (ts : List (List Tok)) : List Tok := List.intercalate [punct ','] ts

/-- Names with commas between them. -/
def names (xs : List String) : List Tok := commas (xs.map fun x => [nameTok x])

/-- The names a `let` or an assignment gives a value to: there must be one. -/
def targets (xs : List String) : List Tok := if xs.isEmpty then [punct '?'] else names xs

/-- Tokens between braces. -/
def braces (ts : List Tok) : List Tok := punct '{' :: ts ++ [punct '}']

mutual
/-- The tokens of an expression. The generator writes no literal but numbers. -/
def exprToks : Expr EVM.Op → List Tok
  | .lit (.number n) => [.num n]
  | .lit _ => [punct '?']
  | .var x => [nameTok x]
  | .builtin o as => ident (EVM.opName o) :: punct '(' :: commas (argToks as) ++ [punct ')']
  | .call f as => nameTok f :: punct '(' :: commas (argToks as) ++ [punct ')']
/-- The tokens of each of a list of arguments. -/
def argToks : List (Expr EVM.Op) → List (List Tok)
  | [] => []
  | e :: es => exprToks e :: argToks es
end

mutual
/-- The tokens of a statement, as Yul's grammar writes it. -/
def stmtToks : Stmt EVM.Op → List Tok
  | .block b => braces (tokensOf b)
  | .funDef f ps rs b => ident "function" :: nameTok f :: punct '(' :: names ps ++
      punct ')' :: (if rs.isEmpty then [] else punct '>' :: names rs) ++ braces (tokensOf b)
  | .letDecl xs none => ident "let" :: targets xs
  | .letDecl xs (some e) => ident "let" :: targets xs ++ punct ':' :: exprToks e
  | .assign xs e => targets xs ++ punct ':' :: exprToks e
  | .cond c b => ident "if" :: exprToks c ++ braces (tokensOf b)
  | .switch c cs d => ident "switch" :: exprToks c ++ caseToks cs ++ defaultToks d
  | .forLoop i c p b =>
      ident "for" :: braces (tokensOf i) ++ exprToks c ++ braces (tokensOf p) ++ braces (tokensOf b)
  | .exprStmt e => exprToks e
  | .break => [ident "break"]
  | .continue => [ident "continue"]
  | .leave => [ident "leave"]
/-- **The tokens of a block's statements**, without the braces around the block. -/
def tokensOf : Block EVM.Op → List Tok
  | [] => []
  | s :: ss => stmtToks s ++ tokensOf ss
/-- The tokens of a `switch`'s cases. -/
def caseToks : List (Literal × Block EVM.Op) → List Tok
  | [] => []
  | (l, b) :: cs => ident "case" :: exprToks (.lit l) ++ braces (tokensOf b) ++ caseToks cs
/-- The tokens of a `switch`'s default. -/
def defaultToks : Option (Block EVM.Op) → List Tok
  | none => []
  | some b => ident "default" :: braces (tokensOf b)
end

/-! ### Lines, comments, assembly blocks -/

/-- The characters at which solc ends a comment: newline, vertical tab, form feed, carriage return,
    next line, line separator, paragraph separator. -/
def isLineEnd (c : Char) : Bool :=
  [0x0a, 0x0b, 0x0c, 0x0d, 0x85, 0x2028, 0x2029].contains c.toNat

/-- A comment that solc skips to the end of the line, and that tells it nothing. -/
def isInert (cs : List Char) : Bool := !cs.any isLineEnd && !decide ("@solidity".toList <:+: cs)

/-- A line without its comment: up to the first `//`. A comment that is not inert stays; nothing
    below accepts a `/`. -/
def dropComment : List Char → List Char
  | '/' :: '/' :: cs => if isInert cs then [] else '/' :: '/' :: cs
  | c :: cs => c :: dropComment cs
  | [] => []

/-- **The lines of a text that say something**: without comments, and without the lines on which
    only spaces are left. -/
def codeLines (text : String) : List (List Char) :=
  ((text.toList.splitOn '\n').map dropComment).filter fun l => !l.all (· == ' ')

/-- The number of open braces after some tokens, `d` before them. `none` if they close one more than
    there are. -/
def depth : Nat → List Tok → Option Nat
  | d, [] => some d
  | d, .punct '{' :: ts => depth (d + 1) ts
  | 0, .punct '}' :: _ => none
  | d + 1, .punct '}' :: ts => depth d ts
  | d, _ :: ts => depth d ts

/-- **An assembly block**, from the line after its opening one: its tokens, and the lines after the
    one that closes it. `d` braces are open inside the block. -/
def readBody (T : List (String × Nat)) (d : Nat) :
    List (List Char) → Option (List Tok × List (List Char))
  | [] => none
  | l :: ls =>
      if d = 0 ∧ l = "        }".toList then some ([], ls)
      else do
        let ts ← lex T [] l
        let (us, rest) ← readBody T (← depth d ts) ls
        return (ts ++ us, rest)

/-! ### The verifier -/

/-- The lines `want` must come next: the lines after them. -/
def expect : List String → List (List Char) → Option (List (List Char))
  | [], ls => some ls
  | w :: want, l :: ls => if l = w.toList then expect want ls else none
  | _ :: _, [] => none

/-- The start of both files: the compiler version, then `contract NAME {`, for any name. -/
def expectHeader (ls : List (List Char)) : Option (List (List Char)) := do
  let l :: ls ← expect ["pragma solidity ^0.8.24;"] ls | none
  match lex [] [] l with
  | some [.ident "contract", .ident _, .punct '{'] => some ls
  | _ => none

/-- The declarations `uint256 internal constant NAME = number;` that come next, with their values;
    and the lines after them. -/
def readConsts : List (List Char) → List (String × Nat) × List (List Char)
  | [] => ([], [])
  | l :: ls => match lex [] [] l with
    | some [.ident "uint256", .ident "internal", .ident "constant", .ident x, .punct '=', .num n,
        .punct ';'] => let (cs, rest) := readConsts ls; ((x, n) :: cs, rest)
    | _ => ([], l :: ls)

/-- **The constructor's probe**, for three numbers: the addresses `s` and `m` of its two scratch
    areas and the length `n` of the longest input. It stores, copies and compares a word, and calls
    three precompiles on points at infinity. Then it reverts, or the constructor goes on. No other
    theorem speaks of it.

    What a reviewer must believe is that a constructor that goes on deploys what it would deploy
    without the probe. The probe declares names of its own and changes memory, nothing else, and
    memory only from `s` and from `m` on. That is harmless only where solc keeps nothing:
    * below `0x80` are solc's own words, among them the free-memory pointer at `0x40`. The reader
      asks for `0x80 ≤ s` and `0x80 ≤ m` (`isProbe`). Without this test it accepted a probe at 0,
      and the contract deployed was another one (register H7);
    * from `0x80` to the free-memory pointer solc may keep variables. In the layout `raised` the
      guard before the probe reverts if they reach `s` (`probeGuard`); in the layout `pin` nothing
      in the contract tests it (register F14).
    An address so high that an area would wrap around to low memory is no danger: the first write
    there costs more gas than there is. -/
def probe (s m n : Nat) : Block EVM.Op :=
  let num (n : Nat) : Expr EVM.Op := .lit (.number n)
  let zero (at' : String) (n : Nat) : Block EVM.Op :=
    [.forLoop (yul% { let off := 0 }) (.builtin .lt [.var "off", num n])
      (yul% { off := add(off, 0x20) })
      [.exprStmt (.builtin .mstore [.builtin .add [.var at', .var "off"], num 0])]]
  let infinity := yul% {
    if iszero(eq(returndatasize(), 0x80)) { revert(0, 0) }
    if or(or(mload(scratch), mload(add(scratch, 0x20))),
          or(mload(add(scratch, 0x40)), mload(add(scratch, 0x60)))) { revert(0, 0) }
  }
  [.letDecl ["scratch"] (some (num s))] ++ (yul% {
    mstore(scratch, 0x1234)
    mcopy(add(scratch, 0x20), scratch, 0x20)
    if iszero(eq(mload(add(scratch, 0x20)), 0x1234)) { revert(0, 0) }
  }) ++ zero "scratch" 0x300 ++ (yul% {
    if iszero(staticcall(gas(), 0x0b, scratch, 0x100, scratch, 0x80)) { revert(0, 0) }
  }) ++ infinity ++ [.letDecl ["msm_scratch"] (some (num m))] ++ zero "msm_scratch" n ++
  [.cond (.builtin .iszero [.builtin .staticcall [.builtin .gas [], num 0x0c, .var "msm_scratch",
      num n, .var "scratch", num 0x80]]) (yul% { revert(0, 0) })] ++ infinity ++ (yul% {
    if iszero(staticcall(gas(), 0x0f, scratch, 0x300, scratch, 0x20)) { revert(0, 0) }
    if iszero(eq(returndatasize(), 0x20)) { revert(0, 0) }
    if iszero(eq(mload(scratch), 1)) { revert(0, 0) }
  })

/-- The numbers written after `:=`, in order. -/
def assigned : List Tok → List Nat
  | .punct ':' :: .num n :: ts => n :: assigned ts
  | _ :: ts => assigned ts
  | [] => []

/-- The layout guard, with which the probe starts in the layout `raised`: revert when solc's
    free-memory pointer is above the scratch area `s`. It too reverts or does nothing. -/
def probeGuard (s : Nat) : Block EVM.Op :=
  [.cond (.builtin .gt [.builtin .mload [.lit (.number 0x40)], .lit (.number s)])
    (yul% { revert(0, 0) })]

/-- The tokens are the probe's, with or without the layout guard, for some three numbers: the first
    and the third number assigned in them, and any of their numbers. The first two, the addresses of
    the scratch areas, are at least `0x80`: the words below are solc's (`probe` says why). -/
def isProbe (ts : List Tok) : Bool :=
  match assigned ts with
  | [s, _, m, _] => decide (0x80 ≤ s ∧ 0x80 ≤ m) && ts.any fun
    | .num n => ts == tokensOf (probe s m n) || ts == tokensOf (probeGuard s ++ probe s m n)
    | _ => false
  | _ => false

/-- What words stand for in an assembly block of a contract with the constants `consts`: `true` and
    `false` are numbers in Yul. -/
def asmTable (consts : List (String × Nat)) : List (String × Nat) :=
  ("true", 1) :: ("false", 0) :: consts

/-- The names that a word of an assembly block of `verifyProof` can mean, besides those declared in
    the block: the function's own variables and the constants. They must differ: solc takes the
    variable where the reader would take the constant. -/
def namesInScope (consts : List (String × Nat)) : List String :=
  "proof" :: "instances" :: "vk" :: consts.map (·.1)

/-- What is read in the verifier's text. -/
structure Frame where
  /-- The Solidity constants, name and value, in order of declaration. -/
  consts : List (String × Nat)
  /-- The tokens of the first assembly block of `verifyProof`, constants replaced by values. -/
  head : List Tok
  /-- The tokens of the second. -/
  main : List Tok

/-- **Read the verifier's text**, `Halo2Verifier.sol`: the contract written out below, comments left
    out, whose parts between the fixed lines are read. This is the version whose key is a contract
    of its own, whose quotient is computed in place and which writes no logs, the one that
    `Shell.runtime` models; the generator's other versions are refused. -/
def readVerifier (text : String) : Option Frame := do
  let ls ← expectHeader (codeLines text)
  let ls ← expect ["    address public immutable AUTHORIZED_VK;"] ls
  let (cs, ls) := readConsts ls
  let ls ← expect ["    bytes32 internal constant EXPECTED_VK_CODEHASH = \
    bytes32(EXPECTED_VK_CODEHASH_WORD);"] ls
  let (cs', ls) := readConsts ls
  let consts := cs ++ cs'
  guard ((namesInScope consts).Nodup ∧ consts.all fun c => !isReserved c.1)
  let T := asmTable consts
  let ls ← expect
    ["    function require_eip2537_precompiles() private view {",
     "        assembly (\"memory-safe\") {"] ls
  let (probe, ls) ← readBody T 0 ls
  guard (isProbe probe)
  let ls ← expect
    ["    }",
     "    constructor(address authorizedVk) {",
     "        require_eip2537_precompiles();",
     "        require(",
     "            authorizedVk.code.length == EXPECTED_VK_LENGTH",
     "                && authorizedVk.codehash == EXPECTED_VK_CODEHASH,",
     "            \"invalid vk\"",
     "        );",
     "        AUTHORIZED_VK = authorizedVk;",
     "    }",
     "    function verifyProof(",
     "        bytes calldata proof,",
     "        uint256[] calldata instances",
     "    ) external view returns (bool) {",
     "        assembly (\"memory-safe\") {"] ls
  let (head, ls) ← readBody T 0 ls
  let ls ← expect
    ["        address vk = AUTHORIZED_VK;",
     "        assembly (\"memory-safe\") {"] ls
  let (main, ls) ← readBody T 0 ls
  let [] ← expect ["    }", "}"] ls | none
  return { consts, head, main }

/-! ### The key contract -/

/-- **The constructor of a key contract** whose payload is the words `ws`: at `runtime`, the byte
    `0xfe`; after it, the words, each at its place; and all of it returned, as the code of the
    deployed contract. -/
def keyConstructor (ws : List Nat) : Block EVM.Op :=
  (yul% {
    let runtime := 0x80
    let payload := add(runtime, 1)
    mstore8(runtime, 0xfe)
  }) ++
  ws.mapIdx (fun i w => .exprStmt (.builtin .mstore
    [.builtin .add [.var "payload", .lit (.number (32 * i))], .lit (.number w)])) ++
  [.exprStmt (.builtin .ret [.var "runtime", .lit (.number (1 + 32 * ws.length))])]

/-- The numbers `w` in `…, o), w)`: the words a key contract stores. -/
def storedWords : List Tok → List Nat
  | .num _ :: .punct ')' :: .punct ',' :: .num w :: ts => w :: storedWords ts
  | _ :: ts => storedWords ts
  | [] => []

/-- **Read the key contract's text**, `Halo2VerifyingKey.sol`: the payload, which is the code of the
    deployed contract without its first byte `0xfe`. The words are looked for in the constructor's
    tokens, and these are compared with those of the constructor for the words found. -/
def readKey (text : String) : Option (List UInt8) := do
  let ls ← expectHeader (codeLines text)
  let ls ← expect ["    constructor() {", "        assembly {"] ls
  let (ts, ls) ← readBody (asmTable []) 0 ls
  let [] ← expect ["    }", "}"] ls | none
  let ws := storedWords ts
  guard (ts = tokensOf (keyConstructor ws) ∧ ws.all (· < 2 ^ 256))
  -- each word is 32 bytes, the most significant first
  return ws.flatMap fun w => (List.range 32).map fun i => UInt8.ofNat (w / 256 ^ (31 - i))

/-! ### What a printed output says -/

/-- **The two texts say what the theorems speak of.** The verifier's text is the contract written
    out in `readVerifier`, and the tokens of its two assembly blocks, constants replaced by their
    values, are those of `A.headGuard` and of `A.main`; the key contract's text deploys `0xfe` and
    `A.payload`. -/
def Printed (A : Artifacts) : Prop :=
  (∃ fr, readVerifier A.verifierSol = some fr ∧
    fr.head = tokensOf A.headGuard ∧ fr.main = tokensOf A.main) ∧
  readKey A.vkSol = some A.payload

end Midfall.Spec.Text
