import Midfall.Compiler.Backend.Roundtrip

/-!
A kernel evaluator for the existing independent scope checker. The
sole parser operation requiring replacement inside its propositions
is identifier recognition.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.Lex

open Midfall Midfall.Generator


open Scope
open Midfall.Lowering

def safe (x : String) : Decidable (SafeName x) :=
  decidable_of_iff
    (Text.identTok x = true ∧
    (∀ a ∈ x.toList, a.toNat < 128 ∧ (a.isAlphanum = true ∨ a = '_')) ∧
    x ∉ forbidden ∧ YulSemantics.EVM.parse x = none)
    (by rw [SafeName,Text.ident_eq])

theorem safe_eq : instDecidableSafeName = safe := by
  funext x
  exact Subsingleton.elim _ _

noncomputable def fastRead : {f // readCheck = f} :=
  ⟨_,by
    delta readCheck readCheck._f
    rw [safe_eq]⟩

noncomputable def region : {f // checkRegion = f} :=
  ⟨_,by
    delta checkRegion regionCheck regionCheck._f spineCheck spineCheck._f lineCheck exprCheck
      instDecidableConstants instDecidableConstant Ctx.instDecidableFresh
    rw [fastRead.property, safe_eq]⟩

noncomputable def scopeCheck : {f // Source.wellScoped = f} :=
  ⟨_,by
    delta Source.wellScoped Source.clean Scope.main Scope.clean checkedInline
    rw [region.property]⟩

#assert_axioms fastRead [propext, Classical.choice, Quot.sound] native []
#assert_axioms region [propext, Classical.choice, Quot.sound] native []
#assert_axioms scopeCheck [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Backend.Lex
