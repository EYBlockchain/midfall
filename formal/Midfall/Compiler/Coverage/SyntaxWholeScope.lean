import Midfall.Compiler.Coverage.SyntaxNumeratorScope
import Midfall.Compiler.Coverage.SyntaxEntryScope
import Midfall.Compiler.Coverage.SyntaxClosingScope

/-! Combine typed verifier components in source order. The numerator is the only optional top-level signature. -/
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

open Direct.Structured (Output)
open Midfall.LoweringV2 (mainGuardBlock mainLocals)
variable {ctx : PartialCtx} {repaired : Bool} {o : Output} {q : Body}

/-- The exact statement list following the memory guard in the verifier file. -/
def verifierTail (ctx : PartialCtx) (pv : PlanView) (o : Output) (repaired : Bool) (q : Body) :=
  Helpers.code ctx.scalarInvScratchMptr ++
    helpersAt ctx.expectedHasAccumulator ctx.expectedAccOffset ctx.accMsmScratch ++
    mainLocals ++ preflight pv repaired ++ startup ctx ctx.expectedHasAccumulator repaired pv ++
    protect o repaired ++ q ++ Direct.after pv

theorem verifierTail_eq (ctx : PartialCtx) (pv : PlanView) (o : Output) (repaired : Bool)
    (q : Body) :
    mainGuardBlock ++ verifierTail ctx pv o repaired q =
      entry ctx pv o repaired ++ q ++ Direct.after pv := by
  simp only [verifierTail,entry,preamble,List.append_assoc]

theorem whole (h : Entry cs ctx pv o repaired) (hq : Numerator cs p q) (hl : Closing pv) :
    Outer cs p ctx.expectedHasAccumulator (prototypes q)
      (mainGuardBlock ++ verifierTail ctx pv o repaired q) := by
  rw [verifierTail_eq]
  refine ⟨hq.optional,?_,?_⟩
  · rw [prototypes_append,prototypes_append,entry_sig,hl.signature,List.append_nil,funcs]
  · apply Chunk.append
    · apply (h.ok p hq.optional).append
      rw [after_frame,entry_decls,List.append_nil]
      exact hq.chunk h.locals _
    · rw [after_frame,declared_append,hq.locals,List.nil_append,entry_decls,List.append_nil]
      exact hl.ok h.supply hq.optional h.locals p _

#assert_axioms verifierTail_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms whole [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
