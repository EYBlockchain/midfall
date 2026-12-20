import Midfall.Compiler.Source

/-!
Kernel evaluation of the Solidity subset lexer and the Yul parser.
Lean's string iterators use opaque recursion. Replace them extensionally
with the corresponding list operations while retaining the exact generated
recursive bodies for both parsers.
-/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Backend.Text
open Midfall Midfall.Generator Midfall.Lowering

/-- Replace the slice iterator by the corresponding list iteration. -/
def digits (xs : List Char) : Bool := Id.run do
  let mut lastWasDigit := false
  for c in xs do
    if c = '_' then
      if !lastWasDigit then return false
      lastWasDigit := false
    else if c.isDigit then lastWasDigit := true
    else return false
  return lastWasDigit

def value (xs : List Char) : Nat :=
  xs.foldl (fun n c => if c = '_' then n else n * 10 + (c.toNat - '0'.toNat)) 0

theorem digits_eq (s : String) : s.toSlice.isNat = digits s.toList := by
  unfold String.Slice.isNat digits
  simp only [String.Slice.forIn_eq_forIn_toList,String.copy_toSlice]

def decimal (s : String) : Option Nat :=
  if digits s.toList then some (value s.toList) else none

def number (s : String) : Nat :=
  if digits s.toList then value s.toList else 0

theorem decimal_eq : String.toNat? = decimal := by
  funext s
  unfold String.toNat? String.Slice.toNat? decimal value
  rw [digits_eq,String.Slice.foldl_eq_foldl_toList,String.copy_toSlice]

theorem number_eq : String.toNat! = number := by
  funext s
  unfold String.toNat! String.Slice.toNat! number value
  rw [digits_eq,String.Slice.foldl_eq_foldl_toList,String.copy_toSlice]
  rfl

def numTok (t : String) : Bool := !t.isEmpty && t.toList.all Char.isDigit

def identTok (t : String) : Bool :=
  !t.isEmpty && !(t.front.isDigit) &&
    t.toList.all (fun c => c.isAlphanum || c == '_' || c == '$' || c == '.') &&
    !(["let", "if", "for", "switch", "case", "default", "function", "break", "continue", "leave",
      "true", "false"].contains t)

theorem num_eq : YulParse.isNumTok = numTok := by
  funext t
  unfold YulParse.isNumTok numTok
  rw [String.all_bool_eq]

theorem ident_eq : YulParse.isIdentTok = identTok := by
  funext t
  unfold YulParse.isIdentTok identTok
  rw [String.all_bool_eq]

#assert_axioms decimal_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms number_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms num_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms ident_eq [propext, Classical.choice, Quot.sound] native []


/-- Specify optimized evaluators by their defining expressions. The
private evaluator code is instantiated by closing a definitional
equality after rewriting the iterator and decimal operations. -/
noncomputable def scanned :
    {f : List Char → Bool → List Char → List String → Option (List String) // Source.scan = f} :=
  ⟨_,by
    delta Source.scan Source.scan._unary Source.flush Source.numeral Source.readNumber
    rw [decimal_eq]⟩

noncomputable def tokenizer (s : String) : Option (List String) := scanned.val s.toList false [] []

theorem tokenizer_eq : Source.tokens = tokenizer := by
  funext s
  rw [Source.tokens,scanned.property]
  rfl

noncomputable def parser :
    {f : List String → Option (YulSemantics.Block YulSemantics.EVM.Op) // YulParse.parseTokens = f} :=
  ⟨_,by
    delta YulParse.parseTokens YulParse.parseBlock
      YulParse.parseStmts._f YulParse.parseStmt._f YulParse.parseBlock._f YulParse.parseCases._f
      YulParse.identList YulParse.identList._f YulParse.parseExpr
      YulParse.parseExpr._f YulParse.parseArgs._f YulParse.litOf
    rw [num_eq,ident_eq,number_eq]⟩

noncomputable def block (s : String) := (tokenizer s).bind parser.val

theorem block_eq : Source.block = block := by
  funext s
  rw [Source.block,tokenizer_eq,parser.property]
  rfl

#assert_axioms block_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Text
