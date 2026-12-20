import Midfall.Compiler.Shell

/-!
Lossless tokens for the pinned emitted subset. A numeric token
retains every digit, including hex case and zero padding. Its
validated value is used only to check agreement with the parser
projection. Neither spelling nor operator adjacency is inferred
from printed or optimized syntax.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Parity

open Midfall Midfall.Generator Midfall.Lowering
open YulSemantics (Expr Stmt Block Literal)
open YulSemantics.EVM
open Midfall.CheckedGenerator.Source (Body Header Verifier)


inductive Kind where
  | name
  | keyword
  | decimal (value : Nat)
  | hex (value : Nat)
  | version
  | quoted
  | symbol
  | annotation
  deriving Repr, DecidableEq

structure Token where
  spelling : String
  kind : Kind
  deriving Repr, DecidableEq

def keywords : List String :=
  ["pragma","solidity","contract","error","address","public","immutable","uint256",
    "internal","constant","bytes32","function","private","view","assembly",
    "constructor","bytes","calldata","external","returns","bool","let","if","for",
    "switch","case","default","break","continue","leave","true","false"]

def name (s : String) : Token := ⟨s,if keywords.contains s then .keyword else .name⟩
def symbol (s : String) : Token := ⟨s,.symbol⟩
def quoted (s : String) : Token := ⟨s,.quoted⟩
def version : Token := ⟨"0.8.30",.version⟩

def numeric (cs : List Char) : Option Token := do
  let raw := String.ofList cs
  if raw == version.spelling then return version
  let n ← Source.numeral cs
  return ⟨raw,if cs.take 2 == ['0','x'] then .hex n else .decimal n⟩

def flush (w : List Char) (ts : List Token) : Option (List Token) := do
  match w.reverse with
  | [] => return ts
  | c::cs =>
    if c.isDigit then return (← numeric (c::cs)) :: ts
    else return name (String.ofList (c::cs)) :: ts

/-- Discard ordinary comments. Retain SPDX and annotation-bearing
comments as separate tokens, including their introducer. A legacy
memory-safety directive cannot be inserted as an ignored comment. -/
def finishLine (w : List Char) (ts : List Token) : List Token :=
  let text := String.ofList w.reverse
  if text.contains '@' || text.contains "SPDX" then
    ⟨"//" ++ text.trimAsciiEnd.toString,.annotation⟩ :: ts
  else ts

/-- YulParse expects two punctuation tokens for the two Yul compounds,
and converts numbers to decimal. This projection is never used for
comparing spellings. -/
def Token.project (t : Token) : List String :=
  match t.kind with
  | .annotation => []
  | .decimal n | .hex n => [toString n]
  | .version => ["0",".","8",".","30"]
  | .symbol =>
    if t.spelling == ":=" then [":","="]
    else if t.spelling == "->" then ["-",">"]
    else [t.spelling]
  | _ => [t.spelling]

def spellings (ts : List Token) := ts.map Token.spelling
def project (ts : List Token) := ts.flatMap Token.project

theorem numeric_spelling {w : List Char} {t : Token} (h : numeric w = some t) :
    t.spelling = String.ofList w := by
  unfold numeric at h
  dsimp only at h
  split at h
  · rename_i he
    cases h
    exact (eq_of_beq he).symm
  · obtain ⟨_,_,he⟩ := Option.bind_eq_some_iff.mp h
    cases he
    rfl

theorem numeric_distinct {a b : List Char} {x y : Token} (ha : numeric a = some x)
    (hb : numeric b = some y) (hne : a ≠ b) : x ≠ y := by
  intro he
  have h := (numeric_spelling ha).symm.trans ((congrArg Token.spelling he).trans
    (numeric_spelling hb))
  exact hne (by simpa using congrArg String.toList h)

theorem line_annotation {w : List Char} (h : (String.ofList w.reverse).contains '@' = true)
    (ts : List Token) : (finishLine w ts).length = ts.length + 1 := by
  simp [finishLine,h]

#assert_axioms numeric_distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms line_annotation [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Parity
