import Midfall.Compiler.Backend.ExampleSource
import Midfall.Compiler.Backend.ExampleKeySource

/-!
Tie the common syntax witnesses to the original structural generator.
The statement equalities are checked by kernel reduction.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance syntaxModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance syntaxModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example





open Scope Scope.Grammar
open Midfall.CheckedGenerator.Backend.Lex
open Midfall.Lowering Midfall.Lowering.GenAst

set_option maxRecDepth 32768
set_option maxHeartbeats 1100000


open Midfall.Lowering.GenAstPcs

theorem mask_eq : truncMaskExpr = ylit 340282366920938463463374607431768211455 := by
  unfold truncMaskExpr hexLiteral hexVal
  rw [String.foldl_eq_foldl_toList]
  simp only [String.Slice.toString_eq,String.toList_copy_drop,truncMask128,Text.literalChars]
  kernel_rfl

noncomputable def emittedPcs : {f // emitPcsFromPlan = f} :=
  ⟨_,by
    delta emitPcsFromPlan computationsAst pcsBlock2Ast pcsBlock5Ast pcsX4PowersAst
    rw [mask_eq]⟩

private theorem pcsQ : pieces.pcs = emittedPcs.val (renderOf input qOutput).pv := by kernel_rfl
private theorem pcsD : pieces.pcs = emittedPcs.val (renderOf input dOutput.result).pv := by kernel_rfl

structure Emitted (o : CertOut) : Prop where
  first : pieces.first = abiGuardBlock o.out.model
  helpers : pieces.helpers = emitHelpers (renderOf input o).pv
  point : pieces.point = PointCheck.body (renderOf input o).pv
  load : pieces.load = emitVkLoading (renderOf input o).pv
  transcript : pieces.transcript = emitTranscriptParser (renderOf input o).pv
  old : pieces.lagrange = emitLagrange (renderOf input o).pv
  repaired : pieces.repaired = Weights.emit (renderOf input o).pv
  linear : pieces.linear = emitQuotientLin (renderOf input o).pv
  pcs : pieces.pcs = emitPcsFromPlan (renderOf input o).pv
  pairing : pieces.pairing = emitFinalPairing (renderOf input o).pv
  trace : pieces.trace = emitTraceReturn (renderOf input o).pv

theorem q_emitted : Emitted qOutput := by
  have p := pcsQ
  rw [←emittedPcs.property] at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,p,?_,?_⟩ <;> kernel_rfl

theorem d_emitted : Emitted dOutput.result := by
  have p := pcsD
  rw [←emittedPcs.property] at p
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,p,?_,?_⟩ <;> kernel_rfl

theorem guard_empty : pieces.guard = [.block []] := by kernel_rfl

#assert_axioms q_emitted [propext, Classical.choice, Quot.sound] native []
#assert_axioms d_emitted [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
