import Midfall.Ir.Cst

/-!
# Midfall.Gen.Print: the one printer

## Purpose
Prints a decorated Yul tree (`Midfall.Ir.Cst`) as the text of the contract, line by line: the one
printer of the project (PLAN §5.1, rule 1; SPEC §9, "Text"). It reads the decorations (number
formats, trivia lines, trailing comments, `if` and `for` layouts) and nothing else, so two trees
that differ only in decorations erase to the same Yul. Layer 3 (`Gen`) of SPEC §5.3: it runs, it
is tested against the deployed file (`test/text`). That a small reader finds the tree's Yul in the
text again is proved for every tree that passes the generator's test `textOk`
(`Midfall/Proofs/Text/`, `gen_printedText`); that solc reads a text as that reader does is trusted
(SPEC §9, "Text to tree"; §12.1).

## Main definitions
* `NumFmt.show`: a literal in its format.
* `CExpr.show`, `showL`: an expression on one line (loop conditions).
* `CExpr.lines`, `argLines`: an expression with the line breaks its `brk` marks ask for.
* `Trivia.line`: a trivia line at an indentation.
* `Cst.lines`, `linesL`: **the printer**, the lines of a statement at an indentation.
* `printL`: the text of a statement list (lines joined by newlines, no final newline).
* Helpers: `hexDigits`, `app`, `sp`, `cmt`, `glue`, `cat`, `callLines`, `unindent`, `inlineBlk`,
  `tallPost`.

## Main statements
None here; see `Midfall/Proofs/Text/`.

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §9 ("Text", "Text to tree"); PLAN §3 decision 42; `docs/contract-improvements.md` D4 (what
the bytes depend on). Rust: the Askama templates under `proofs/solidity-verifier/templates` and
the `hex` filter at `src/lowering/render/models.rs:907-916`.
-/
set_option autoImplicit false

namespace Midfall.Gen
open YulSemantics YulSemantics.EVM Midfall.Ir

/-- The lowercase hexadecimal digits of `n`, without leading zeros (`""` for 0). -/
def hexDigits (n : Nat) : String :=
  if n = 0 then "" else String.ofList (Nat.toDigits 16 n)

/-- Print the literal `c` in the format `f`. -/
def _root_.Midfall.Ir.NumFmt.show (c : Nat) : NumFmt → String
  | .dec => toString c
  | .hexEven =>
      let d := hexDigits c
      "0x" ++ (if d.isEmpty then "00" else if d.length % 2 = 1 then "0" ++ d else d)
  | .hexMin => let d := hexDigits c; "0x" ++ (if d.isEmpty then "0" else d)
  | .hexPad k =>
      let d := hexDigits c
      "0x" ++ String.ofList (List.replicate (k - d.length) '0') ++ d
  | .name s => s
  | .pad k f => String.ofList (List.replicate k ' ') ++ f.show c

/-- `f(a, b, …)`. -/
def app (f : String) (as : List String) : String := f ++ "(" ++ ", ".intercalate as ++ ")"

mutual
/-- Print an expression, on one line (`brk` and `note` ignored). -/
def _root_.Midfall.Ir.CExpr.show : CExpr → String
  | .lit c f => f.show c
  | .var x => x
  | .builtin o as => app (EVM.opName o) (showL as)
  | .call f as => app f (showL as)
  | .brk e => e.show
  | .pad k e => String.ofList (List.replicate k ' ') ++ e.show
  | .note _ e => e.show
/-- Print a list of expressions, one string each. -/
def showL : List CExpr → List String
  | [] => []
  | e :: es => e.show :: showL es
end

/-- `k` spaces. -/
def sp (k : Nat) : String := String.ofList (List.replicate k ' ')

/-- `//`, then a space and `s` unless `s` is empty. -/
def cmt (s : String) : String := if s.isEmpty then "//" else "// " ++ s

/-- A trivia line at indentation `ind`. A `spaces k` line ignores `ind` (see `Trivia.spaces`). -/
def _root_.Midfall.Ir.Trivia.line (ind : Nat) : Trivia → String
  | .comment s => sp ind ++ cmt s
  | .blank => ""
  | .shifted k s => sp (ind + k) ++ cmt s
  | .spaces k => sp k

/-- Append `s` to the last line (a single line `s` if there is none). -/
def glue : List String → String → List String
  | [], s => [s]
  | [l], s => [l ++ s]
  | l :: ls, s => l :: glue ls s

/-- Lines `p` then lines `q`, the first line of `q` continuing the last line of `p`. -/
def cat (p : List String) : List String → List String
  | [] => p
  | l :: ls => glue p l ++ ls

/-- The call `f(a, …)`, its arguments given as lines. On one line but for the arguments' own line
    breaks; or, when `tall`, `f(`, then each argument at `ind + 4`, then `)` at `ind`. -/
def callLines (ind : Nat) (tall : Bool) (f : String) (as : List (List String)) : List String :=
  if tall && !as.isEmpty then
    -- every argument but the last is followed by a comma
    let rec tallArgs : List (List String) → List String
      | [] => []
      | [a] => cat [sp (ind + 4)] a
      | a :: as => glue (cat [sp (ind + 4)] a) "," ++ tallArgs as
    [f ++ "("] ++ tallArgs as ++ [sp ind ++ ")"]
  else
    let rec flatArgs : List (List String) → List String
      | [] => []
      | [a] => a
      | a :: as => cat (glue a ", ") (flatArgs as)
    glue (cat [f ++ "("] (flatArgs as)) ")"

mutual
/-- Print an expression that starts on a line of indentation `ind`: its lines, the first without
    indentation. One line, unless a call is marked `brk`; `tall` says that this one is. -/
def _root_.Midfall.Ir.CExpr.lines (ind : Nat) (tall : Bool) : CExpr → List String
  | .lit c f => [f.show c]
  | .var x => [x]
  | .builtin o as => callLines ind tall (EVM.opName o) (argLines (if tall then ind + 4 else ind) as)
  | .call f as => callLines ind tall f (argLines (if tall then ind + 4 else ind) as)
  | .brk e => e.lines ind true
  | .pad k e => cat [sp k] (e.lines ind false)
  | .note [] e => e.lines ind false
  | .note (t :: ts) e =>
      cmt t :: ts.map (sp ind ++ cmt ·) ++ cat [sp ind] (e.lines ind false)
/-- `lines` of each of a list of arguments. -/
def argLines (ind : Nat) : List CExpr → List (List String)
  | [] => []
  | e :: es => e.lines ind false :: argLines ind es
end

/-- Drop the leading spaces of a line. -/
def unindent (l : String) : String := String.ofList (l.toList.dropWhile (· = ' '))

/-- A block on one line: `{ s1 s2 }`; when empty, `{}`, or `{ }` when `wide`. -/
def inlineBlk (wide : Bool) (ls : List String) : String :=
  if ls.isEmpty then (if wide then "{ }" else "{}")
  else "{ " ++ " ".intercalate (ls.map unindent) ++ " }"

/-- The post block of a `tall` loop at indentation `ind`: `{ p1` at `ind + 4`, further lines at
    `ind + 6`, and ` } {` after the last; `{} {` when empty (see `ForLayout.tall`). -/
def tallPost (ind : Nat) : List String → List String
  | [] => [sp (ind + 4) ++ "{} {"]
  | l :: ls => glue ((sp (ind + 4) ++ "{ " ++ unindent l) :: ls.map (sp (ind + 6) ++ unindent ·))
      " } {"

mutual
/-- **The printer**: the lines of a statement at indentation `ind`. Nested blocks are indented
    by four more; one-line blocks (a flat `if`, the init and post blocks of the one-line `for`
    layouts) print their statements without indentation, separated by spaces. -/
def _root_.Midfall.Ir.Cst.lines (ind : Nat) : Cst → List String
  | .letDecl xs e => cat [sp ind ++ "let " ++ ", ".intercalate xs]
      (match e with | some e => cat [" := "] (e.lines ind false) | none => [])
  | .assign xs e => cat [sp ind ++ ", ".intercalate xs ++ " := "] (e.lines ind false)
  | .expr e => cat [sp ind] (e.lines ind false)
  | .block b => [sp ind ++ "{"] ++ linesL (ind + 4) b ++ [sp ind ++ "}"]
  | .cond c b fl =>
      let hd := cat [sp ind ++ "if "] (c.lines ind false)
      if fl then glue hd (" " ++ inlineBlk false (linesL 0 b))
      else glue hd " {" ++ linesL (ind + 4) b ++ [sp ind ++ "}"]
  | .forLoop i c p b lay =>
      let tail := linesL (ind + 4) b ++ [sp ind ++ "}"]
      match lay with
      | .line => [sp ind ++ "for " ++ inlineBlk false (linesL 0 i) ++ " " ++ c.show ++ " " ++
          inlineBlk false (linesL 0 p) ++ " {"] ++ tail
      | .lineSp => [sp ind ++ "for " ++ inlineBlk true (linesL 0 i) ++ " " ++ c.show ++ " " ++
          inlineBlk true (linesL 0 p) ++ " {"] ++ tail
      | .broken => [sp ind ++ "for " ++ inlineBlk false (linesL 0 i), sp (ind + 4) ++ c.show,
          sp (ind + 4) ++ inlineBlk false (linesL 0 p) ++ " {"] ++ tail
      | .tall => [sp ind ++ "for {"] ++ linesL (ind + 8) i ++
          [sp (ind + 4) ++ "}", sp (ind + 4) ++ c.show] ++ tallPost ind (linesL 0 p) ++ tail
      | .flat => [sp ind ++ "for " ++ inlineBlk false (linesL 0 i) ++ " " ++ c.show ++ " " ++
          inlineBlk false (linesL 0 p) ++ " " ++ inlineBlk false (linesL 0 b)]
  | .funDef f ps rs b =>
      [sp ind ++ "function " ++ app f ps ++
        (if rs.isEmpty then "" else " -> " ++ ", ".intercalate rs) ++ " {"] ++
      linesL (ind + 4) b ++ [sp ind ++ "}"]
  | .switch e n key arm fmt =>
      -- the case `hd` (`case 0x05` or `default`), written as `f` says, with the statements `b`;
      -- `flat` are their lines without indentation
      let oneCase := fun (f : CaseFmt) (hd : String) (b flat : List String) =>
        f.pre.map (·.line ind) ++
        (if f.flat then [sp ind ++ hd ++ " " ++ inlineBlk false flat]
         else [sp ind ++ hd ++ " {"] ++ b ++ [sp ind ++ "}"])
      cat [sp ind ++ "switch "] (e.lines ind false) ++
      ((List.range n).flatMap fun j => oneCase (fmt j) ("case " ++ (fmt j).key.show (key j))
        (linesL (ind + 4) (arm j)) (linesL 0 (arm j))) ++
      oneCase (fmt n) "default" (linesL (ind + 4) (arm n)) (linesL 0 (arm n))
  | .leave => [sp ind ++ "leave"]
  | .trivia t => [t.line ind]
  | .post g s c => glue (c.lines ind) (sp g ++ "// " ++ s)
  | .flush c => (c.lines ind).map fun l => if l.isEmpty then l else sp ind ++ unindent l
/-- The lines of a statement list at indentation `ind`, one statement after the other. -/
def linesL (ind : Nat) : List Cst → List String
  | [] => []
  | c :: cs => c.lines ind ++ linesL ind cs
end

/-- The text of a statement list at indentation `ind`: its lines joined by newlines, with no
    newline after the last. -/
def printL (ind : Nat) (cs : List Cst) : String := "\n".intercalate (linesL ind cs)

end Midfall.Gen
