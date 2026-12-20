import Midfall.Compiler.Backend.Templates
import Midfall.Compiler.Weights.Source
import Midfall.Compiler.DirectText

/-!
The release patch applied to the generated template. All three search
patterns and their replacements come directly from Weights.repair.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Text

open Midfall Midfall.Generator


open Midfall.LoweringV2

set_option maxRecDepth 32768
set_option maxHeartbeats 3500000

def patched (s : String) (cs : Chars) (he : s.toList = cs) :
    {xs : Chars // (Weights.repair s).toList = xs} :=
  ⟨_,by
    simp (disch := decide) only [Weights.repair,replace,he,String.toList_append,literalChars]
    rfl⟩

def lagPatch (ctx : PartialCtx) :=
  patched _ _ (lagChars ctx).property

#assert_axioms lagPatch [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Text
