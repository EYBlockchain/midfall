import Midfall.Ir.Blocks.Quotient.Layout
import Midfall.Ir.Sem

/-!
# NativeBody: the generated native bodies of a deployed verifier, as annotated code

## Purpose
The bodies of the interpreter's native arms (`native_permutation`, `native_lookup`,
`native_identity`) are generated Yul, which the interpreter's theorems take as a parameter. This
file reads them from the text of a deployed verifier when the test runs, and annotates them for
the check: the slot of every memory access, the number of iterations of every loop. No deployed
text is stored in this directory.

## Main definitions
* `tokens`, `stmt`, `block`: a parser for the Yul these bodies use, into the vendored syntax tree.
* `annE`, `annS`: the annotator: from the known values of the variables, code (`PCode`).
* `nativeBodies`: the bodies of the three arms in a verifier's text.

## Main statements
None (a test). Two run-time facts make the result worth checking: the annotated code erases to
the parsed syntax tree (`QvmDeployed.lean` compares them), and the check does not trust an
annotation.

## Proof strategy
Not applicable.

## Assumptions
The parser is trusted to read the text as Solidity does. It accepts: `let`, assignment, `mstore`,
`revert`, `if`, `for`, `switch`, blocks; the operators of `opOf`; decimal and hexadecimal numbers;
the file's `uint256 internal constant` names. Anything else is an error.

## References
Template `QuotientNumeratorBlock.yul` lines 1068–1070, 1093–1095, 1120–1122 (where the bodies are
printed); SPEC §7.1.
-/
set_option autoImplicit false

namespace Midfall.QvmTest
open YulSemantics
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm

/-! ### Reading Yul -/

/-- A hexadecimal digit. -/
def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- A decimal or `0x` number: all of `s`. -/
def number (s : String) : Option Nat :=
  match s.toList with
  | '0' :: 'x' :: d :: ds => (d :: ds).foldlM (fun n c => return 16 * n + (← hexDigit c)) 0
  | _ => s.toNat?

/-- The tokens of a text: comments dropped, `( ) { } ,` and `;` tokens of their own. -/
def tokens (s : String) : List String :=
  let code := (s.splitOn "\n").map fun l => (l.splitOn "//").headD ""
  let spaced := ("\n".intercalate code).toList.flatMap fun c =>
    if c ∈ ['(', ')', '{', '}', ',', ';'] then [' ', c, ' '] else [c]
  ((String.ofList spaced).split Char.isWhitespace).toStringList.filter (· ≠ "")

/-- The `constant` declarations of a contract: name and value. -/
def constants : List String → List (String × Nat)
  | "constant" :: x :: "=" :: v :: rest =>
      match number v with
      | some n => (x, n) :: constants rest
      | none => constants rest
  | _ :: rest => constants rest
  | [] => []

/-- The operators the bodies may use. -/
def opOf (s : String) : Option EVM.Op :=
  [("mload", EVM.Op.mload), ("iszero", .iszero), ("add", .add), ("sub", .sub), ("mul", .mul),
   ("lt", .lt), ("gt", .gt), ("eq", .eq), ("and", .and), ("or", .or), ("shl", .shl), ("shr", .shr),
   ("byte", .byte), ("addmod", .addmod), ("mulmod", .mulmod), ("mstore", .mstore),
   ("revert", .revert)].lookup s

/-- The parser's monad: the constants, the tokens left, an error. -/
abbrev P := ReaderT (List (String × Nat)) (StateT (List String) (Except String))

/-- The next token, consumed. -/
def next : P String := do
  match ← get with
  | t :: ts => set ts; return t
  | [] => throw "unexpected end of text"

/-- The next token, not consumed. -/
def peek : P String := return (← get).headD ""

/-- Consumes the token `t`. -/
def expect (t : String) : P Unit := do
  let u ← next
  unless u = t do throw s!"expected `{t}`, found `{u}` before {(← get).take 8}"

mutual
/-- An expression: a call of an operator, a number, a constant's name, a variable. -/
partial def expr : P (Expr EVM.Op) := do
  let t ← next
  if (← peek) = "(" then
    let some op := opOf t | throw s!"operator `{t}` is not in the subset"
    expect "("
    let as ← args
    return .builtin op as
  match number t, (← read).lookup t with
  | some n, _ | none, some n => return .lit (.number n)
  | none, none => return .var t
/-- The arguments of a call, up to and including the closing parenthesis. -/
partial def args : P (List (Expr EVM.Op)) := do
  let e ← expr
  match ← next with
  | "," => return e :: (← args)
  | ")" => return [e]
  | t => throw s!"expected `,` or `)`, found `{t}`"
end

mutual
/-- A statement. -/
partial def stmt : P (Stmt EVM.Op) := do
  match ← peek with
  | "{" => return .block (← block)
  | "let" => do
      let _ ← next; let x ← next; expect ":="
      return .letDecl [x] (some (← expr))
  | "if" => do let _ ← next; return .cond (← expr) (← block)
  | "for" => do let _ ← next; return .forLoop (← block) (← expr) (← block) (← block)
  | "switch" => do let _ ← next; let e ← expr; cases e []
  | "mstore" | "revert" => return .exprStmt (← expr)
  | x => do let _ ← next; expect ":="; return .assign [x] (← expr)
/-- A block, braces included. -/
partial def block : P (List (Stmt EVM.Op)) := do expect "{"; stmts
/-- Statements up to and including the closing brace. -/
partial def stmts : P (List (Stmt EVM.Op)) := do
  if (← peek) = "}" then let _ ← next; return []
  let s ← stmt
  return s :: (← stmts)
/-- The cases of a switch, then its default. -/
partial def cases (e : Expr EVM.Op) (cs : List (Literal × List (Stmt EVM.Op))) :
    P (Stmt EVM.Op) := do
  match ← next with
  | "case" => do
      let t ← next
      let some k := number t | throw s!"case `{t}`: not a number"
      let b ← block
      cases e (cs ++ [(.number k, b)])
  | "default" => return .switch e cs (some (← block))
  | t => throw s!"expected `case` or `default`, found `{t}`"
end

/-- The tokens after the first occurrence of `case k {`, from the brace. -/
def afterCase (k : String) : List String → List String
  | "case" :: x :: rest => if x = k then rest else afterCase k rest
  | _ :: rest => afterCase k rest
  | [] => []

/-- The body of an outer case of the deployed interpreter. -/
def armOf (consts : List (String × Nat)) (ts : List String) (k : String) :
    Except String (List (Stmt EVM.Op)) := do
  return (← (block.run consts).run (afterCase k ts)).1

/-- **The native bodies** of a verifier's text: of `0x19` and `0x1f`, what follows the three
    assignments of the reset; of `0x1b`, the cases of the switch that ends the arm. -/
def nativeBodies (src : String) : Except String (List (NK × List (Stmt EVM.Op))) := do
  let ts := tokens src
  let consts := constants ts
  let perm ← armOf consts ts "0x19"
  let lookup ← armOf consts ts "0x1f"
  let ident ← armOf consts ts "0x1b"
  let cases ← match ident.getLast? with
    | some (.switch _ cs _) => pure cs
    | _ => .error "case 0x1b does not end in a switch"
  return [(.perm, perm.drop 3), (.lookup, lookup.drop 3)] ++
    cases.map fun c => (.ident (match c.1 with | .number k => k | _ => 0), c.2)

/-! ### Annotating -/

/-- What the annotator knows: the names in scope and the known values. -/
structure Env where
  /-- The names in scope, innermost first. -/
  ns : List String
  /-- The known values. -/
  K : List (String × U256)

/-- The slot at byte address `a`: the first of the interpreter's regions that has a word there. -/
def slotAt (L : Layout) (a : Nat) : Option (RegionName × Nat) :=
  ([.vk, .data, .sel, .numer, .spow, .stack] : List RegionName).findSome? fun r =>
    let R := L.region r
    if R.base ≤ a ∧ a < R.base + 32 * R.words ∧ (a - R.base) % 32 = 0 then
      some (r, (a - R.base) / 32)
    else none

/-- The slot an address expression points to. -/
def slotOf (L : Layout) (S : Env) (a : PExpr) : Except String (RegionName × Nat) :=
  match a.toAExpr.stat S.K with
  | none => .error s!"address not known: {repr a.toAExpr}"
  | some v => match slotAt L v.toNat with
    | some x => .ok x
    | none => .error s!"address {v.toNat} is no slot of the layout"

/-- The binary operators of the subset. -/
def binOf : EVM.Op → Option Op2
  | .add => some .add | .sub => some .sub | .mul => some .mul | .lt => some .lt | .gt => some .gt
  | .eq => some .eq | .and => some .and | .or => some .or | .shl => some .shl | .shr => some .shr
  | .byte => some .byte | _ => none

/-- **An expression, annotated**: every `mload` gets the slot at its address. -/
def annE (L : Layout) (S : Env) : Expr EVM.Op → Except String PExpr
  | .lit (.number n) => .ok (.lit n .hexMin)
  | .var x => .ok (.var x)
  | .builtin .mload [a] => do
      let a ← annE L S a
      let (r, i) ← slotOf L S a
      return .load a r i
  | .builtin .iszero [a] => return .op1 .iszero (← annE L S a)
  | .builtin .addmod [a, b, n] => return .op3 .addmod (← annE L S a) (← annE L S b) (← annE L S n)
  | .builtin .mulmod [a, b, n] => return .op3 .mulmod (← annE L S a) (← annE L S b) (← annE L S n)
  | .builtin o [a, b] => match binOf o with
      | some o => return .op2 o (← annE L S a) (← annE L S b)
      | none => .error "operator outside the subset"
  | _ => .error "expression outside the subset"

/-- The names and values left when a block opened at `S` ends in `T`. -/
def leaveTo (S T : Env) : Env := ⟨S.ns, T.K.filter fun p => p.1 ∈ S.ns⟩

mutual
/-- **A statement, annotated**, and what is known after it. A loop is run on the known values: its
    condition must be known before every iteration, and each iteration is annotated. -/
partial def annS (L : Layout) (S : Env) : Stmt EVM.Op → Except String (PCode × Env)
  | .letDecl [x] (some e) => do
      let e ← annE L S e
      return (.letE x e, ⟨x :: S.ns, kset S.K x (e.toAExpr.stat S.K)⟩)
  | .assign [x] e => do
      let e ← annE L S e
      return (.assign x e, { S with K := kset S.K x (e.toAExpr.stat S.K) })
  | .exprStmt (.builtin .mstore [a, e]) => do
      let a ← annE L S a
      let (r, i) ← slotOf L S a
      return (.store a r i (← annE L S e), S)
  | .exprStmt (.builtin .revert _) => return (.revert0, S)
  | .block b => do
      let (b, T) ← annL L S b
      return (.block b, leaveTo S T)
  | .cond c b => do
      let c ← annE L S c
      let (b, T) ← annL L S b
      let T := leaveTo S T
      let K := match c.toAExpr.stat S.K with
        | some v => if v = 0 then S.K else T.K
        | none => S.K.filter fun p => look T.K p.1 = some p.2
      return (.ifNZ c b true, { S with K := K })
  | .forLoop init c post body => do
      let (init, S1) ← annL L S init
      let c ← annE L S1 c
      let rec go (T : Env) (bs ps : Array (List PCode)) :
          Except String (Array (List PCode) × Array (List PCode) × Env) := do
        match c.toAExpr.stat T.K with
        | none => .error "loop condition not known"
        | some v =>
          if v = 0 then return (bs, ps, T)
          let (b, Tb) ← annL L T body
          let (p, Tp) ← annL L (leaveTo S1 Tb) post
          go (leaveTo S1 Tp) (bs.push b) (ps.push p)
      let (bs, ps, T) ← go S1 #[] #[]
      if bs.isEmpty then .error "a loop that never runs"
      return (.forN bs.size init c (fun i => ps.getD i []) (fun i => bs.getD i []) .line,
        leaveTo S T)
  | _ => .error "statement outside the subset"
/-- Statements, annotated in order. -/
partial def annL (L : Layout) (S : Env) : List (Stmt EVM.Op) → Except String (List PCode × Env)
  | [] => .ok ([], S)
  | s :: ss => do
      let (c, S) ← annS L S s
      let (cs, S) ← annL L S ss
      return (c :: cs, S)
end

end Midfall.QvmTest
