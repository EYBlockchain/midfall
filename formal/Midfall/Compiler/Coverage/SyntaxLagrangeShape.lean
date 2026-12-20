import Midfall.Compiler.Coverage.SyntaxPatchText
import Midfall.Compiler.Coverage.SyntaxParserShape

/-! Both Lagrange fragments have fixed scope and arities for all bounded windows. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing
open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open GenAst
open Flow (headRaw endRaw squeezeRaw visitRaw optionalRaw rowRaw lookRaw fieldRaw cutRaw)
set_option maxRecDepth 32768
set_option maxHeartbeats 2600000
variable {cs : Table} {a xs ys hs : Names} {γ δ : Ctx} {b f : Body}
  {p : Decider.Shell.Pin} {c : Bool} {extra : Prototypes}
  {n i j k m : Nat} {z : Flow.Site} {pv : PlanView}

theorem original_shape (h : Patch.Fits k n m) :
    shape 64 (emitLagrangeAt k n m) = shape 64 (emitLagrangeAt 0 0 0) := by
  obtain ⟨hu,_,hm,hn⟩ := h.windows
  simp only [emitLagrangeAt,ylet,yblock,yfor,yop,ylit,
    shape_cons,shape_nil,shapeStmt,reduced,List.map_cons,List.map_nil,Option.map_some,
    lit_num hu,lit_num hm,lit_num hn,lit_num h.kBound]
  all_goals kernel_rfl

theorem updated_shape (h : Patch.Fits k n m) :
    shape 64 (Patch.update k n m) = shape 64 (Patch.update 0 0 0) := by
  obtain ⟨_,hu,hm,hn⟩ := h.windows
  simp only [Patch.update,Weights.patch,Weights.window,emitLagrangeAt,yblock,
    List.take_succ_cons,List.take_zero,List.drop_succ_cons,List.drop_zero,
    List.cons_append,List.nil_append,ylet,yfor,yop,ylit,
    shape_cons,shape_nil,shapeStmt,reduced,List.map_cons,List.map_nil,Option.map_some,
    lit_num hu,lit_num hm,lit_num hn,lit_num h.kBound]
  all_goals kernel_rfl

#assert_axioms original_shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms updated_shape [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
