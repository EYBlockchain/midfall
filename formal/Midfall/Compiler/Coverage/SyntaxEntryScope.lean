import Midfall.Compiler.Coverage.SyntaxLagrangeScope
import Midfall.Compiler.Coverage.SyntaxPoint
import Midfall.Compiler.Coverage.SyntaxGuards

/-! Check declarations and all validations before the numerator. The base file omits both release additions. -/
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

open Direct.Structured (guardBody Output)
variable {ctx : PartialCtx} {repaired : Bool} {o : Output}

def preflight (pv : PlanView) (repaired : Bool) :=
  if repaired then PointCheck.body pv else []

def protect (o : Output) (repaired : Bool) :=
  if repaired then guardBody o else []

def entry (ctx : PartialCtx) (pv : PlanView) (o : Output) (repaired : Bool) :=
  preamble ctx.expectedHasAccumulator ctx.scalarInvScratchMptr ctx.expectedAccOffset
    ctx.accMsmScratch ++ preflight pv repaired ++
    startup ctx ctx.expectedHasAccumulator repaired pv ++ protect o repaired

structure Entry (cs : Table) (ctx : PartialCtx) (pv : PlanView) (o : Output)
    (repaired : Bool) : Prop where
  supply : Supply common cs
  carriedNames : ctx.expectedHasAccumulator = true → Supply carried cs
  values : Load.Values ctx
  parser : ∃ z, Parser.Fits z ∧ Flow.Taken z pv
  windows : Patch.Fits pv.k pv.numInstances pv.numNegLagranges
  points : repaired = true → PointCheck.Shape pv
  checks : repaired = true → Print.Guards o

theorem entry_sig (ctx : PartialCtx) (pv : PlanView) (o : Output) (repaired : Bool) :
    prototypes (entry ctx pv o repaired) = sig ctx.expectedHasAccumulator := by
  simp only [entry,prototypes_append,preamble_sig,startup_sig]
  cases repaired <;> simp only [show ∀ k, prototypes (preflight pv k) = [] from
      fun k => by cases k <;> rfl,show ∀ k, prototypes (protect o k) = [] from
      fun k => by cases k <;> rfl,List.append_nil]

theorem entry_decls (ctx : PartialCtx) (pv : PlanView) (o : Output) (repaired : Bool) :
    declared (entry ctx pv o repaired) =
      declared (startup ctx ctx.expectedHasAccumulator repaired pv) ++ active := by
  simp only [entry,declared_append,preamble_decls]
  have hp : declared (protect o repaired) = [] := by cases repaired <;> rfl
  have hf : declared (preflight pv repaired) = [] := by cases repaired <;> rfl
  rw [hp,hf,List.nil_append,List.nil_append]

theorem Entry.locals (h : Entry cs ctx pv o repaired) :
    declared (startup ctx ctx.expectedHasAccumulator repaired pv) ⊆ walked := by
  obtain ⟨_,u,t⟩ := h.parser
  exact startup_decls _ _ _ u t

theorem Entry.ok (h : Entry cs ctx pv o repaired) (p : Decider.Shell.Pin)
    (he : Optional extra) :
    Chunk (frame cs p ctx.expectedHasAccumulator extra []) (entry ctx pv o repaired) := by
  have hw := h.values
  have hp : declared (preflight pv repaired) = [] := by cases repaired <;> rfl
  have hc := preamble_ok h.supply he p hw.scalar (off := ctx.expectedAccOffset)
    (scratch := ctx.accMsmScratch)
    (fun hx => ⟨h.carriedNames hx,(hw.acc hx).2⟩)
  obtain ⟨_,u,t⟩ := h.parser
  unfold entry
  apply Chunk.append
  · apply Chunk.append
    · apply hc.append
      rw [after_frame,preamble_decls,List.append_nil]
      cases repaired with
      | false => exact .nil _
      | true => exact point_ok (h.points rfl) h.supply he p _
    · rw [after_frame,declared_append,preamble_decls,hp,List.nil_append,List.append_nil]
      exact startup_ok h.supply he p _ _ hw.words u t h.windows
  · rw [after_frame,declared_append,declared_append,preamble_decls,hp,List.nil_append,List.append_nil]
    cases repaired with
    | false => exact .nil _
    | true => exact typed_main h.supply p _ he h.locals (Print.guards_ok (h.checks rfl) 61 _ _)

#assert_axioms entry_sig [propext, Classical.choice, Quot.sound] native []
#assert_axioms entry_decls [propext, Classical.choice, Quot.sound] native []
#assert_axioms Entry.locals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Entry.ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
