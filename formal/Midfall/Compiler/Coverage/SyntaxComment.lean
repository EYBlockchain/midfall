import Midfall.Compiler.Coverage.SyntaxWords

/-! Dynamic key labels and numeric comments form ordinary line comments.
No such substitution can hide a newline, directive or SPDX annotation. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax

open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Scope Scope.Grammar Backend
open Source (Toks Table Header Body Verifier)
open YulSemantics.EVM

open Backend.Lex (Chars)
open Backend.Lex.Local (Glyph flush scan note)

def Comment (cs : Chars) : Prop :=
  ∀ c ∈ cs, Parity.commentChar c = true ∧ c ≠ '\n' ∧ c ≠ '@' ∧ c ≠ 'X'

instance (cs : Chars) : Decidable (Comment cs) := by unfold Comment; infer_instance

variable {cs ds : Chars}

theorem Comment.append (a : Comment cs) (b : Comment ds) : Comment (cs ++ ds) :=
  fun c h => (List.mem_append.mp h).elim (a c) (b c)

theorem Comment.decimal (n : Nat) : Comment (toString n).toList := by
  rw [Text.decimal_chars]
  let p := fun c => decide (Parity.commentChar c = true ∧ c ≠ '\n' ∧ c ≠ '@' ∧ c ≠ 'X')
  have e (d : Nat) (hd : d < 10) : p d.digitChar = true := by
    interval_cases d <;> decide
  exact fun _ h => of_decide_eq_true (ConstText.toDigits_chars (by decide) p e n _ h)

private theorem note_skip (h : Comment cs) (acc : List Glyph) : note cs.reverse acc = acc := by
  have ha : '@' ∉ cs := fun m => (h _ m).2.2.1 rfl
  have hs : Lex.contains cs ['S','P','D','X'] ≠ true := by
    intro he
    rw [Lex.contains,List.isInfixOf_internal_iff_isInfix] at he
    obtain ⟨xs,ys,e⟩ := he
    apply (h 'X' ?_).2.2.2 rfl
    rw [← e]
    simp
  simp only [note,List.reverse_reverse,ha,decide_false,Bool.false_or,ite_eq_right hs]

private theorem note_word (h : Comment cs) (w rest : Chars) (out : List Glyph) :
    scan (cs ++ rest) true w out = scan rest true (cs.reverse ++ w) out := by
  induction cs generalizing w with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨hc,hn,_⟩ := h c List.mem_cons_self
    rw [List.cons_append,scan.eq_3,ite_eq_right (mt eq_of_beq hn),ite_eq_left hc,
      List.reverse_cons,List.append_assoc]
    exact ih (fun _ hm => h _ (List.mem_cons_of_mem _ hm)) _

theorem Comment.line (h : Comment cs) : Piece (['/','/'] ++ (cs ++ ['\n'])) [] := by
  refine ⟨[],⟨?_,by simp⟩,rfl⟩
  intro rest acc
  rw [List.append_assoc,List.append_assoc,List.cons_append,List.cons_append,List.nil_append,
    scan.eq_4,show flush [] acc = some acc from rfl]
  simp only [Option.bind_eq_bind,Option.bind_some,note_word h,List.append_nil,List.cons_append,
    List.nil_append,scan.eq_3,beq_self_eq_true,ite_true,note_skip h]
  rfl

#assert_axioms Comment.decimal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Comment.line [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
