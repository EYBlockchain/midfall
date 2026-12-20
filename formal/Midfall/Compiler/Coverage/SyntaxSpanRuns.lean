import Midfall.Compiler.Backend.Constants
import Midfall.Compiler.Coverage.SyntaxWeave

/-! A checked lexical derivation with one trailing newline, including
the case of a trailing line comment. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax

open Backend
open Source (Toks)
variable {s t : String} {ts : Toks}

theorem Span.extend (h : Shifted (Text.extend s ['\n']) ts) : Span s ts := h
theorem Span.blank (h : Span s []) (k : Span t []) : Span (s ++ t) [] := h.append k

theorem Span.conditional {b : Prop} [Decidable b] (h : Span s []) :
    Span (if b then s else "") [] := by
  split
  · exact h
  · exact Span.empty

macro "span_runs" : tactic => `(tactic|
  (apply Span.extend
   try simp only [Backend.Text.extend_append]
   simp only [Backend.Text.extend,Backend.Text.hex_eq,Backend.Text.decimal_chars,
     Backend.Text.literalChars]
   refine Shifted.of_piece (by kernel_rfl) ?_
   lexical_runs))

#assert_axioms Span.blank [propext, Classical.choice, Quot.sound] native []
#assert_axioms Span.conditional [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
