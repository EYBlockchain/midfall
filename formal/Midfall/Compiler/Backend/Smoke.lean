import Midfall.Compiler.Backend.Constants

/-!
The precompile smoke check rendered as character lists.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Text

open Midfall Midfall.Generator


open Midfall.LoweringV2

set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

def smokeChars (ctx : PartialCtx) : {cs : Chars // (renderPrecompileSmoke ctx).toList = cs} :=
  ⟨_,by
    rewrite [extend_empty]
    delta renderPrecompileSmoke
    simp only [extend_append]
    simp only [extend,hex_eq,pad_eq,literalChars]
    rfl⟩

#assert_axioms smokeChars [propext, Classical.choice, Quot.sound] native []
end Midfall.CheckedGenerator.Backend.Text
