import Midfall.Compiler.Coverage.SyntaxParserBounds
import Midfall.Compiler.Coverage.SyntaxParserFamilies
import Midfall.Compiler.Coverage.SyntaxParserStart
import Midfall.Compiler.Coverage.SyntaxParserFinish

/-! Lex every transcript interpolation in the precise order used by the frozen renderer. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Parser
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Backend
open Backend.Lex (Chars)
open Source (Toks Body)
open Scope.Grammar (body)
open GenAst
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
variable {ctx : PartialCtx} {pv : PlanView} {z : Flow.Site}
open Flow (headRaw endRaw squeezeRaw visitRaw optionalRaw rowRaw lookRaw fieldRaw cutRaw)
variable {n a k : Nat}

theorem written (h : Image z ctx) (u : Fits z) :
    Piece (renderTranscriptProofParser ctx).toList (body z.raw) := by
  let a := z.s.adv * 128
  have ha := first (ctx := ctx) (h.instances ▸ u.instances) u.advice
  have hb := count_words (ctx := ctx) a (by rw [h.layout,h.lookups];rfl)
    (by rw [h.lookups]; exact u.multiplicities)
  have hc := permutation_words (ctx := ctx) a (by rw [h.layout,h.perm];rfl)
    (by rw [h.perm]; exact u.perm)
  have hd := grouped_read (ctx := ctx) a (by rw [h.layout]; exact u.rows)
  have he := trash_words (ctx := ctx) a (by rw [h.layout,h.trash];rfl)
    (by rw [h.trash]; exact u.trash)
  have hf := finish (ctx := ctx) a (by rw [h.layout];rfl)
    (by rw [h.layout];rfl) (by rw [h.layout];rfl) u.quotient u.evals u.qevals
  have all := (((((ha.append hb).append (beta ctx a)).append hc).append hd).append he).append hf
  rw [surface.property ctx _ h.profile,split_text,z.raw_eq]
  simp only [String.toList_append,Flow.Site.beginRaw,Flow.Site.secondRaw,Flow.Site.lastRaw,
    Envelope.body_append,h.instances,h.layout,h.lookups,h.perm,h.grouped,h.trash,
    List.append_assoc] at all ⊢
  exact all

#assert_axioms written [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Parser
