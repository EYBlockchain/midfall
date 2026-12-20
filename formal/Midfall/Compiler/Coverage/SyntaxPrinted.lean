import Midfall.Compiler.Coverage.SyntaxIndent

/-! Combinators for pretty-printed token streams at arbitrary external indentation. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Print

open Midfall Midfall.Generator
open Scope Scope.Grammar Backend
open Source (Body Table Toks)
open Backend.Lex (Chars)
open YulSemantics (Stmt Literal ppExpr ppExprs ppStmts ppStmt ppLiteral ppCases pad)
open YulSemantics.EVM

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

variable {d i : Nat} {cs ds : Chars} {s t x : String} {ts us ws : Toks}
  {e : E} {es : List E} {b : Body} {l : Literal} {xs : Names}


def Full (s : String) (ts : Toks) := ∀ d, Piece (display d s) ts

def Lead (s : String) (ts : Toks) := ∀ d, Fenced (display d s) ts

def Pending (s : String) (ts : Toks) :=
  ∀ (d : Nat) {ds : Chars} {us : Toks}, Fenced ds us → Piece (display d s ++ ds) (ts ++ us)

theorem Full.append (a : Full s ts) (b : Full t us) : Full (s ++ t) (ts ++ us) := by
  intro d
  rw [display_append]
  exact (a d).append (b d)

theorem Full.pending (a : Full s ts) : Pending s ts :=
  fun d _ _ h => (a d).append h.toPiece

theorem Full.prefix (a : Full s ts) (b : Pending t us) : Pending (s ++ t) (ts ++ us) := by
  intro d ds ws h
  rw [display_append,List.append_assoc,List.append_assoc]
  exact (a d).append (b d h)

theorem Lead.full (a : Lead s ts) : Full s ts := fun d => (a d).toPiece

theorem Lead.append (a : Lead s ts) (b : Full t us) : Lead (s ++ t) (ts ++ us) := by
  intro d
  rw [display_append]
  exact (a d).more (b d)

theorem Pending.close (a : Pending s ts) (b : Lead t us) : Full (s ++ t) (ts ++ us) := by
  intro d
  rw [display_append]
  exact a d (b d)

theorem Pending.then_ (a : Pending s ts) (b : Lead t us) : Pending (s ++ t) (ts ++ us) :=
  (a.close b).pending

theorem Pending.first (a : Pending s ts) (h : ∀ d, Delimiter (display d s))
    (b : Lead t us) : Lead (s ++ t) (ts ++ us) := by
  intro d
  refine ⟨a.close b d,?_⟩
  rw [display_append]
  exact (h d).append _

theorem empty : Full "" [] := fun _ => Piece.empty

theorem newline : Lead "\n" [] := by
  intro d
  rw [display_lf]
  exact ⟨leading _,⟨_,_,rfl,by decide⟩⟩

theorem padding (i : Nat) : Full (pad i) [] := by
  intro d
  rw [display_pad]
  exact Piece.replicate _

theorem fixed (hn : '\n' ∉ s.toList) (h : pieceCheck s.toList ts = true) : Full s ts := by
  intro d
  rw [display_clean hn]
  exact Syntax.literal h

theorem gap (hn : '\n' ∉ s.toList) (hd : Delimiter s.toList)
    (h : pieceCheck s.toList ts = true) : Lead s ts := by
  intro d
  rw [display_clean hn]
  exact ⟨Syntax.literal h,hd⟩

theorem word (hx : Scope.Grammar.Word x) : Pending x [x] := by
  intro d ds us h
  have hn : '\n' ∉ x.toList := fun hi =>
    (by decide : ¬ ('\n'.isAlphanum = true ∨ '\n' = '_')) (hx.2.2 _ hi).2
  rw [display_clean hn]
  exact identifier hx h.delimiter h.toPiece

theorem numeral {n : Nat} (h : n < 2^256) : Pending (toString n) [toString n] := by
  intro d ds us b
  have hn : '\n' ∉ (toString n).toList := fun hi =>
    (by decide : ¬WordChar '\n') ((decimal h).digits _ hi)
  rw [display_clean hn]
  exact (decimal h).emit b.delimiter b.toPiece

theorem literal_word (h : LiteralOK l) : Pending (ppLiteral l) [Grammar.literal l] := by
  cases l with
  | number n => exact numeral h
  | bool b => cases b <;> apply word <;> decide +kernel
  | string s => cases h

#assert_axioms Full.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Full.prefix [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pending.close [propext, Classical.choice, Quot.sound] native []
#assert_axioms word [propext, Classical.choice, Quot.sound] native []
#assert_axioms literal_word [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Print
