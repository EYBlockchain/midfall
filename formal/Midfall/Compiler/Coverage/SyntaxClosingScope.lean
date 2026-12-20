import Midfall.Compiler.Coverage.SyntaxPcsRegion
import Midfall.Compiler.Coverage.SyntaxQuotientScope

/-! Check linearization, all PCS blocks, final pairing and the only return. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing
open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open GenAst
set_option maxRecDepth 32768
set_option maxHeartbeats 2600000
variable {cs : Table} {a xs ys hs : Names} {γ δ : Ctx} {b f : Body}
  {p : Decider.Shell.Pin} {c : Bool} {extra : Prototypes}
  {n i j k m : Nat} {z : Flow.Site} {pv : PlanView}

open YulSemantics (Stmt)

structure Closing (pv : PlanView) : Prop where
  exponent : pv.k < 2^256
  batch : pv.memory.accumulatorPairingBatchMptr = 4096
  regions : ∃ bs : List Body, emitPcsFromPlan pv = [.block (bs.map Stmt.block)] ∧
    ∀ b ∈ bs, region 62 common main b = true

theorem Closing.signature (h : Closing pv) : prototypes (Direct.after pv) = [] := by
  obtain ⟨_,_,_,hp,_⟩ := h
  rw [Direct.after,hp,emitFinalPairing]
  cases pv.hasAccumulator <;> kernel_rfl

theorem Closing.ok (h : Closing pv) (s : Supply common cs) (he : Optional extra)
    (hx : xs ⊆ walked) (p : Decider.Shell.Pin) (c : Bool) :
    Chunk (frame cs p c extra (xs ++ active)) (Direct.after pv) := by
  obtain ⟨hk,ha,bs,hp,hq⟩ := h
  apply typed_main s p c he hx
  rw [Direct.after,hp,emitFinalPairing,ha,List.append_assoc _ _ (emitTraceReturn pv),
    seq_append,after_none _ (by kernel_rfl),emitTraceReturn,exit, Bool.and_true,seq_append,
    after_none _ (by kernel_rfl),pcs hq,Bool.and_true]
  exact linear_typed hk

#assert_axioms Closing.signature [propext, Classical.choice, Quot.sound] native []
#assert_axioms Closing.ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
