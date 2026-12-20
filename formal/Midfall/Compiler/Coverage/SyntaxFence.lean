import Midfall.Compiler.Coverage.SyntaxWords

/-! Verified lexical fragments at the splice points of generated Yul. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note words)
open YulSemantics.EVM
open Midfall.LoweringV3 (cAddr)
open Midfall.LoweringV2 (Model constTableOf)



def projected (xs : Chars) : Toks := words ((scan xs false [] []).getD [])

theorem closed {xs : Chars} (h : pieceCheck xs (projected xs) = true) :
    Piece xs (projected xs) := literal h

def enclosed (xs : Chars) := Delimiter xs ∧ pieceCheck xs (projected xs) = true
instance (xs : Chars) : Decidable (enclosed xs) := by unfold enclosed; infer_instance

variable {xs ys : Chars} {ts : Toks} {n : Nat}

theorem Delimiter.append (h : Delimiter xs) (ys : Chars) : Delimiter (xs ++ ys) := by
  obtain ⟨c,t,rfl,h⟩ := h
  exact ⟨c,t++ys,rfl,h⟩

theorem numeral_hex (h : n < 2^256) : Numeral (Text.hex n) n := by
  rw [←Text.hex_eq]; exact hex h

theorem numeral_decimal (h : n < 2^256) : Numeral (Nat.toDigits 10 n) n := by
  rw [←Text.decimal_chars]; exact decimal h

structure Fenced (xs : Chars) (ts : Toks) : Prop where
  toPiece : Piece xs ts
  delimiter : Delimiter xs

theorem fence (h : enclosed xs) : Fenced xs (projected xs) := ⟨closed h.2,h.1⟩

variable {ws : Toks}

theorem Fenced.more (h : Fenced xs ts) (p : Piece ys ws) :
    Fenced (xs ++ ys) (ts ++ ws) :=
  ⟨h.toPiece.append p,h.delimiter.append _⟩

theorem Fenced.number (h : Fenced xs ts) (p : Numeral ys n) :
    Piece (ys ++ xs) (toString n :: ts) := p.emit h.delimiter h.toPiece

theorem Fenced.hex (h : Fenced xs ts) (p : n < 2^256) :
    Piece (Text.hex n ++ xs) (toString n :: ts) := h.number (numeral_hex p)

theorem Fenced.dec (h : Fenced xs ts) (p : n < 2^256) :
    Piece (Nat.toDigits 10 n ++ xs) (toString n :: ts) := h.number (numeral_decimal p)

def paddedWord (n : Nat) : Chars := (hexPaddedFilter 64 n).toList

theorem padded_chars (n : Nat) : (hexPaddedFilter 64 n).toList = paddedWord n := rfl

theorem Fenced.padded64 (h : Fenced xs ts) (p : n < 2^256) :
    Piece (paddedWord n ++ xs) (toString n :: ts) := h.number (padded p (by decide) (by decide))

#assert_axioms Fenced.padded64 [propext, Classical.choice, Quot.sound] native []
#assert_axioms fence [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fenced.hex [propext, Classical.choice, Quot.sound] native []
#assert_axioms Fenced.dec [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
