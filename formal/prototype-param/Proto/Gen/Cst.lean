import Proto.Blocks.ReadEvals

/-!
# Proto.Gen.Cst: a printer that keeps the template's comments and layout

## Purpose
SPEC §9/§11 printer question: can the generator emit text that looks like the template (comments,
indentation, hex literals) while the proofs speak about the plain AST? A tiny concrete syntax
tree (`CStmt`) carries comments; `toAst` erases them; `print` renders text. Done for one block,
the §5.6 evaluation loop.

## Main definitions
* `CStmt`: statements with leading comment lines, blocks, and `for` loops.
* `hexLit`: the Rust `hex` filter (even-width lower-case hex).
* `pExpr`, `pSimple`, `CStmt.print`: the printer.
* `CStmt.toAst`: erase the comments.
* `readEvalsCst`: the loop with the template's comments. `expectedText`: the template text.

## Main statements
* `readEvalsCst_toAst`: erasing the comments gives exactly `readEvalsCode`, for every layout,
  region and `n` (by `rfl`), so the block lemma applies to the printed code's AST.
* `readEvalsCst_print`: for one concrete layout and `n = 82`, the printed text equals the
  template text character for character.

## Proof strategy
`rfl` for the erasure; `decide` (kernel string comparison) for the text.

## Assumptions
None. Not proved: that parsing the printed text gives back the AST (no parser here).

## References
Template `proofs/solidity-verifier/templates/partials/verifier/TranscriptProofParser.yul`
lines 310–332 at the pin; Rust `hex` filter `src/lowering/render/models.rs` lines 909–916.
Differences from the template text: (1) the `common_word` absorb (lines 323–325) and the
`{%- if self.trace %}` lines are left out, as in `readEvalsCode`; (2) the template writes the
named constant `REVERSED_EVALS_MPTR`, the printer writes its value `0x0200`; (3) literals below
10 are printed in decimal (`revert(0, 0)`), others with `hex` — a rule chosen to match this
template, not taken from the Rust code.
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM

/-- Concrete syntax: statements with the comment lines that precede them. -/
inductive CStmt
  /-- A simple statement printed on one line, after comment lines `pre`. -/
  | stmt (s : Stmt Op) (pre : List String)
  /-- A block `{ … }`. -/
  | blk (body : List CStmt) (pre : List String)
  /-- A `for` loop, printed in the template's four-line layout. -/
  | forS (init : List CStmt) (c : Expr Op) (post : List CStmt) (body : List CStmt)
      (pre : List String)

/-- One lower-case hex digit. -/
def hexDigit (d : Nat) : Char :=
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- Hex digits of `n`, most significant first (fuel-bounded so the kernel can evaluate it). -/
def hexDigitsF : Nat → Nat → List Char
  | 0, n => [hexDigit (n % 16)]
  | fuel + 1, n => if n < 16 then [hexDigit n] else hexDigitsF fuel (n / 16) ++ [hexDigit (n % 16)]

/-- Hex digits of a number below `16^65`. -/
def hexDigits (n : Nat) : List Char := hexDigitsF 64 n

/-- The Rust `hex` filter: `0x`, then an even number of lower-case hex digits. -/
def hexLit (n : Nat) : String :=
  let ds := hexDigits n
  "0x" ++ String.ofList (if ds.length % 2 = 1 then '0' :: ds else ds)

/-- A number literal: decimal below 10, `hexLit` otherwise. -/
def litStr (n : Nat) : String := if n < 10 then toString n else hexLit n

mutual
/-- Print an expression: `op(arg, arg)`. -/
def pExpr : Expr Op → String
  | .lit (.number n) => litStr n
  | .lit _ => "?"
  | .var x => x
  | .builtin op args => opName op ++ "(" ++ pArgs args ++ ")"
  | .call f args => f ++ "(" ++ pArgs args ++ ")"
/-- Print an argument list, comma-separated. -/
def pArgs : List (Expr Op) → String
  | [] => ""
  | [e] => pExpr e
  | e :: es => pExpr e ++ ", " ++ pArgs es
end

/-- `k` spaces. -/
def indent (k : Nat) : String := String.ofList (List.replicate k ' ')

/-- Comment lines `// …` at the indentation. -/
def pComments (ind : Nat) (cs : List String) : String :=
  String.join (cs.map fun c => indent ind ++ "//" ++ (if c = "" then "" else " " ++ c) ++ "\n")

/-- One-line form of a simple statement. -/
def pSimple : Stmt Op → String
  | .letDecl [x] (some e) => "let " ++ x ++ " := " ++ pExpr e
  | .assign [x] e => x ++ " := " ++ pExpr e
  | .exprStmt e => pExpr e
  | .cond c [s] => "if " ++ pExpr c ++ " { " ++ pSimple1 s ++ " }"
  | _ => "?"
where
  /-- The single statement inside a one-line `if`. -/
  pSimple1 : Stmt Op → String
  | .exprStmt e => pExpr e
  | _ => "?"

mutual
/-- Print a statement at indentation `ind`. -/
def CStmt.print (ind : Nat) : CStmt → String
  | .stmt s pre => pComments ind pre ++ indent ind ++ pSimple s ++ "\n"
  | .blk body pre => pComments ind pre ++ indent ind ++ "{\n" ++ CStmt.printList (ind + 4) body
      ++ indent ind ++ "}\n"
  | .forS init c post body pre =>
      pComments ind pre ++ indent ind ++ "for { " ++ CStmt.printInline init ++ " }\n"
      ++ indent (ind + 4) ++ pExpr c ++ "\n"
      ++ indent (ind + 4) ++ "{" ++ CStmt.printInline post ++ "} {\n"
      ++ CStmt.printList (ind + 4) body ++ indent ind ++ "}\n"
/-- Print statements one after another. -/
def CStmt.printList (ind : Nat) : List CStmt → String
  | [] => ""
  | s :: ss => CStmt.print ind s ++ CStmt.printList ind ss
/-- Print a `for` loop's `init`/`post` on one line (at most one statement). -/
def CStmt.printInline : List CStmt → String
  | [] => ""
  | [.stmt s _] => pSimple s
  | _ => "?"
end

mutual
/-- Erase comments and layout. -/
def CStmt.toAst : CStmt → Stmt Op
  | .stmt s _ => s
  | .blk body _ => .block (CStmt.toAstList body)
  | .forS init c post body _ => .forLoop (CStmt.toAstList init) c (CStmt.toAstList post)
      (CStmt.toAstList body)
/-- Erase comments and layout from a list. -/
def CStmt.toAstList : List CStmt → List (Stmt Op)
  | [] => []
  | s :: ss => CStmt.toAst s :: CStmt.toAstList ss
end

/-- The evaluation loop of `TranscriptProofParser.yul`, with its comments (the `common_word`
    absorb and its comment are left out, as in `readEvalsCode`). -/
def readEvalsCst (L : Layout) (reg : RegionName) (n : Nat) : CStmt :=
  .blk [
    .stmt (.letDecl ["eval_buf"] (some (.lit (.number (L.addr reg 0))))) [],
    .forS [.stmt (.letDecl ["end"] (some (.builtin .add [.var "proof_cptr", .lit (.number (32 * n))]))) []]
      (.builtin .lt [.var "proof_cptr", .var "end"])
      []
      [ .stmt (.letDecl ["eval"] (some (.builtin .calldataload [.var "proof_cptr"]))) [],
        .stmt (.cond (.builtin .iszero [.builtin .lt [.var "eval", .var "r"]])
          [.exprStmt (.builtin .revert [.lit (.number 0), .lit (.number 0)])])
          ["Proof evaluation scalars must be canonical Fr elements",
           "before they are absorbed or made available to quotient",
           "reconstruction."],
        .stmt (.exprStmt (.builtin .mstore [.var "eval_buf", .var "eval"]))
          ["Spill for quotient numerator and PCS codegen."],
        .stmt (.assign ["eval_buf"] (.builtin .add [.var "eval_buf", .lit (.number 32)])) [],
        .stmt (.assign ["proof_cptr"] (.builtin .add [.var "proof_cptr", .lit (.number 32)])) [] ]
      []] []

/-- **Erasure.** Erasing comments gives exactly the code `readEvals_holds` is about, for every
    layout, region and `n`. *Does not say:* anything about the printed text. -/
theorem readEvalsCst_toAst (L : Layout) (reg : RegionName) (n : Nat) :
    [(readEvalsCst L reg n).toAst] = readEvalsCode L reg n := rfl

/-- A layout with every region at `0x200` (the value used in the text comparison). -/
def printLayout : Layout where
  region := fun _ => ⟨0x200, 82⟩
  bounded := fun _ => by decide

/-- The template text (TranscriptProofParser.yul lines 310-331 rendered with
    REVERSED_EVALS_MPTR = 0x0200 and 82 evaluations), minus the `common_word` absorb. -/
def expectedText : String :=
"            {
                let eval_buf := 0x0200
                for { let end := add(proof_cptr, 0x0a40) }
                    lt(proof_cptr, end)
                    {} {
                    let eval := calldataload(proof_cptr)
                    // Proof evaluation scalars must be canonical Fr elements
                    // before they are absorbed or made available to quotient
                    // reconstruction.
                    if iszero(lt(eval, r)) { revert(0, 0) }
                    // Spill for quotient numerator and PCS codegen.
                    mstore(eval_buf, eval)
                    eval_buf := add(eval_buf, 0x20)
                    proof_cptr := add(proof_cptr, 0x20)
                }
            }
"

/-- **Printed text equals the template text** for `n = 82` at `0x200`. One instance, not all `n`:
    a general statement would need a lemma per printing function. -/
theorem readEvalsCst_print :
    (readEvalsCst printLayout "evals" 82).print 12 = expectedText := by
  set_option maxRecDepth 100000 in decide

end Proto
