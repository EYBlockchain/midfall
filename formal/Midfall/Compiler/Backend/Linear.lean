import Midfall.Compiler.Backend.Templates
import Midfall.Compiler.Backend.DirectEvaluation

/-!
Both quotient paths end with the same linearization template in this
profile. Preserve the complete text emitted by each numerator.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Text

open Midfall Midfall.Generator


open Midfall.LoweringV2

set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

def trailing (ctx : PartialCtx) : String :=
  renderQuotientAndLinearization {releaseCtx ctx with quotientDirect := none} "" ""

def numText (ctx : PartialCtx) (helpers block : String) : String :=
  match ctx.quotientDirect with
  | some d => Direct.indent d.block
  | none => helpers ++ block

theorem joined {ctx : PartialCtx} (h : Simple ctx) (helpers block : String) :
    renderQuotientAndLinearization ctx helpers block = numText ctx helpers block ++ trailing ctx := by
  simp only [trailing,renderQuotientAndLinearization,releaseCtx,h.ext,h.probe,h.gas,h.trace,
    Bool.false_eq_true,ite_false,String.append_assoc,String.empty_append]
  unfold numText
  cases ctx.quotientDirect <;> rfl

def trailingChars (ctx : PartialCtx) : {cs : Chars // (trailing ctx).toList = cs} :=
  ⟨_,by
    delta trailing renderQuotientAndLinearization releaseCtx
    simp only [Bool.false_eq_true,ite_false,String.toList_append,literalChars]
    rfl⟩

#assert_axioms joined [propext, Classical.choice, Quot.sound] native []
#assert_axioms trailingChars [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Text
