import Midfall.Compiler.Backend.ExampleVmTokens
import Midfall.Compiler.Backend.ExampleDirectTokens

/-!
Identify both quotient streams with the original rendering templates.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance numeratorLinkModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance numeratorLinkModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


theorem q_mode : qCtx.quotientDirect = none :=
  (congrArg PartialCtx.quotientDirect code_eq.symm).trans rfl

private theorem direct_render {d : Direct.Product} (h : Direct.compile input = some d) :
    (partialCtxOfVerifier d.result.out.model).quotientDirect = some d.build.render :=
  ((Direct.compile_iff _ _).mp h).1.mode.2.2.2.2.1

theorem d_mode : dCtx.quotientDirect = some dOutput.build.render :=
  direct_render (checked_outputs qOutput_gen dOutput_gen).direct

private def segment (c : PartialCtx) :=
  renderQuotientAndLinearization c (renderQuotientHelpers c) (renderQuotientNumeratorBlock c)

private theorem vm_template {c : PartialCtx} {xs ys zs : Chars}
    (h : Text.Simple c) (hm : c.quotientDirect = none)
    (hx : (renderQuotientHelpers c).toList = xs)
    (hy : (renderQuotientNumeratorBlock c).toList = ys)
    (hz : (Text.trailing c).toList = zs) :
    light ++ (segment c).toList = light ++ (xs ++ ys) ++ zs := by
  simp only [segment,Text.joined h,Text.numText,hm,String.toList_append,hx,hy,hz,List.append_assoc]

private theorem direct_template {c : PartialCtx} {b : Direct.Build} {xs zs : Chars}
    (h : Text.Simple c) (hm : c.quotientDirect = some b.render)
    (hx : (Direct.blockText b).toList = xs) (hz : (Text.trailing c).toList = zs) :
    light ++ (segment c).toList = light ++ xs ++ zs := by
  simp only [segment,Text.joined h,Text.numText,hm,String.toList_append,hz,List.append_assoc,
    ←Direct.blockText_eq,hx]

private theorem lift_model {m : Model} {xs : Chars}
    (h : light ++ (segment (partialCtxOfVerifier m)).toList = xs) :
    light ++ (partsOf m).quotientAndLinearization.toList = xs := h

theorem q_quotient :
    light ++ (partsOf qOutput.out.model).quotientAndLinearization.toList = vmQuotientText :=
  lift_model (vm_template q_simple q_mode
    ((congrArg (fun c => (renderQuotientHelpers c).toList) code_eq.symm).trans prefixChars.property)
    ((congrArg (fun c => (renderQuotientNumeratorBlock c).toList) code_eq.symm).trans programChars.property)
    (Text.trailingChars qCtx).property)

theorem d_quotient :
    light ++ (partsOf dOutput.result.out.model).quotientAndLinearization.toList =
      directQuotientText :=
  lift_model (direct_template d_simple d_mode directBlock.property (Text.trailingChars dCtx).property)

#assert_axioms q_quotient [propext, Classical.choice, Quot.sound] native []
#assert_axioms d_quotient [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
