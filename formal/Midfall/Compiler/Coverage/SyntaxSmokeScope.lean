import Midfall.Compiler.Coverage.SyntaxTemplate
import Midfall.Compiler.Coverage.SyntaxSmokeInline

/-! Scope checks for every admissible parameterization of the constructor smoke test and ABI pre-check. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000


open Constructor (Probe Expr Stmt addr reject Test clear write copy put)
open Direct (num)
open Smoke (raw code first inverse addition scalar pairing large condTest call gas)
variable {q : Constructor.Layout} {cs : Table}

theorem smoke_zero : region 64 common (.root [] []) (raw ⟨0,0⟩) = true := by decide +kernel

theorem small_numbers (hq : q.Fits) : q.wide < 2^256 ∧ q.width < 2^256 := by
  obtain ⟨hp,he,hw,_⟩ := hq
  unfold Constructor.scratch at he
  unfold Constructor.Layout.width Constructor.Layout.words at *
  omega

theorem smoke_shape (hq : q.Fits) : shape 64 (raw q) = shape 64 (raw ⟨0,0⟩) := by
  simp only [raw,shape_append]
  apply congrArg₂ List.append
  · kernel_rfl
  · obtain ⟨hp,hw⟩ := small_numbers hq
    have h32 : 32 * q.words < 2^256 := hw
    simp only [large,code,condTest,call,Smoke.gas,Probe.test,Probe.length,clear,num,shape_append,shape_cons,
      shape_nil,shapeStmt,Option.map_some,reduced,List.map_cons,List.map_nil,
      lit_num hp,lit_num hw,lit_num h32]
    all_goals trivial

theorem smoke_scope (hq : q.Fits) : region 64 common (.root [] []) (raw q) = true :=
  region_of_shape (smoke_shape hq) smoke_zero

theorem smoke (h : Supply common cs) (hc : Scope.Constants cs) (hq : q.Fits) :
    Scope.clean cs (raw q) = true := clean h hc (smoke_scope hq)

theorem first_scope : region 64 common (.root [] []) Envelope.abi = true := by decide +kernel

theorem first_check (h : Supply common cs) (hc : Scope.Constants cs) :
    Scope.clean cs Envelope.abi = true := clean h hc first_scope

#assert_axioms smoke_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms smoke_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms smoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms first_check [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
