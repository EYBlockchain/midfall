import Midfall.Compiler.Backend.ExampleSharedText
import Midfall.Compiler.Backend.ExampleScope
import Midfall.Compiler.Backend.ExampleNumerator

/-!
The actual generated verifier texts pass both parsers and the independent
lexical and scope checks in every edition used by the release pipeline.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance concreteModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance concreteModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


def guardInsertion := Direct.indent ["{","}"]

theorem guard_inserted : (guardInsertion ++ "\n").toList = '\n' :: gatesText := by
  rw [guardInsertion,String.toList_append,Text.indent_eq]
  simp only [List.map_cons,List.map_nil,Text.literalChars]
  exact show Text.margin [['{'],['}']] ++ ['\n'] = '\n' :: gatesText by decide +kernel

def pointInsertion (o : CertOut) := Direct.indent (PointCheck.lines (renderOf input o).pv)

def sourceFile (o : CertOut) (m : Edition) :=
  let model := o.out.model
  (renderHalo2Verifier (rootCtxOfVerifier model)
    (updated o (partsOf model) (pointInsertion o) guardInsertion m)).toUTF8

theorem source_base (o : CertOut) : sourceFile o .base = (sources o).1 := rfl

theorem source_guarded {b : Bundle} (h : b.pieces.guards = []) :
    b.files.1 = sourceFile b.base.output .guarded := by
  simp only [Bundle.files,Direct.Structured.guardText,h,List.map_nil]
  rfl

theorem source_stamped {b : Bundle} (h : b.pieces.guards = []) :
    (b.stamped input).1 = sourceFile b.base.output .stamped := by
  simp only [Bundle.stamped,Direct.Structured.guardText,h,List.map_nil]
  rfl

theorem ready_source {o : CertOut} {z : Specific} {cs num : Chars}
    (h : Ready o cs num) (points : checkedPoints (renderOf input o).pv = String.ofList rawPoints)
    (scope : ∀ m, Source.wellScoped (z.verifier m) = true) (start : Entry z.head cs)
    (numerator : Segment num (numWords z)) (m : Edition) :
    Source.verifier (sourceFile o m) = some (z.verifier m) ∧
      Scope.verifierCheck (sourceFile o m) = true :=
  (h.rendered (preflight_source points) guard_inserted m).parse (scope m) start numerator


theorem no_calls_q :
    verifierDirectSection (rootCtxOfVerifier qOutput.out.model) = "" := by
  have h : (rootCtxOfVerifier qOutput.out.model).base.quotientDirect = none := q_mode
  rw [verifierDirectSection,h]

theorem no_calls_d :
    verifierDirectSection (rootCtxOfVerifier dOutput.result.out.model) = "" := by
  have h : (rootCtxOfVerifier dOutput.result.out.model).base.quotientDirect =
      some dOutput.build.render := d_mode
  rw [verifierDirectSection,h]
  rfl

theorem q_ready : Ready qOutput (decls qOutput) vmQuotientText := by
  have h := qConfig qOutput_gen
  exact ⟨by decide +kernel,q_simple,unchanged_q,q_constants,q_smoke,
    Text.notice_eq (r := rootCtxOfVerifier _) q_simple h.2.1 h.2.2.1 h.2.2.2.1,
    no_calls_q,rowsQ,q_quotient⟩

theorem d_ready : Ready dOutput.result (decls dOutput.result) directQuotientText := by
  have h := dConfig dOutput_gen
  exact ⟨by decide +kernel,d_simple,unchanged_d,d_constants,d_smoke,
    Text.notice_eq (r := rootCtxOfVerifier _) d_simple h.2.1 h.2.2.1 h.2.2.2.1,
    no_calls_d,rowsD,d_quotient⟩

theorem q_source (m : Edition) :
    Source.verifier (sourceFile qOutput m) = some (vm.verifier m) ∧
      Scope.verifierCheck (sourceFile qOutput m) = true :=
  ready_source q_ready q_points q_scope q_entry vmQuotient_ok m

theorem d_source (m : Edition) :
    Source.verifier (sourceFile dOutput.result m) = some (direct.verifier m) ∧
      Scope.verifierCheck (sourceFile dOutput.result m) = true :=
  ready_source d_ready d_points d_scope d_entry directQuotient_ok m

#assert_axioms q_source [propext, Classical.choice, Quot.sound] native []
#assert_axioms d_source [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
