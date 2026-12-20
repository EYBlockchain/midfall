import Midfall.Compiler.Coverage.SyntaxLiteralDirect
import Midfall.Compiler.Coverage.SyntaxQuotientScope
import Midfall.Compiler.Coverage.SyntaxOptimizedPrint

/-! Uniform scoping interface for all four numerator implementations. -/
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

/-- Names introduced by the numerator are statically disjoint from the surrounding walk. -/
structure Numerator (cs : Table) (p : Decider.Shell.Pin) (q : Body) : Prop where
  optional : Optional (prototypes q)
  locals : declared q = []
  chunk : ∀ {xs}, xs ⊆ walked → ∀ c,
    Chunk (frame cs p c (prototypes q) (xs ++ active)) q

theorem Numerator.qvm {prog : QuotientProgram} {r : Qvm.Replies} {ctx : PartialCtx}
    (h : Qvm.Certificate ctx prog r) (s : Supply common cs) (p : Decider.Shell.Pin) :
    Numerator cs p (Solidity.vmNumerator ctx) := by
  have hp := Qvm.parsed h.active h.bounds h.valid h.pow
  have hs := congrArg prototypes hp
  rw [Qvm.program_sig] at hs
  constructor
  · rw [hs]; exact qvm_optional
  · rw [hp,Qvm.program_decl]
  · intro xs hx c
    rw [hs]
    exact qvm_ok s p c hx h

theorem Numerator.direct {d : Direct.Build} {ws : List Direct.Write}
    (h : LiteralDirect.Certificate d ws) (s : Supply common cs) (p : Decider.Shell.Pin) :
    Numerator cs p [.block (Direct.terms d (ws.map Direct.Write.emit))] :=
  ⟨(List.nil_sublist _),rfl,fun hx c =>
    typed_main s p c (List.nil_sublist _) hx (h.typed 62 _ _)⟩

theorem Numerator.optimized {d : Direct.Build} (h : OptimizedScope d b)
    (s : Supply common cs) (p : Decider.Shell.Pin) :
    Numerator cs p (Optimized.program d b) :=
  ⟨(List.nil_sublist _),rfl,fun hx _ => h.chunk s (List.nil_sublist _) hx⟩

theorem Numerator.pinned {l : Vm.Plan} {ext : QuotientExternal} {pin : Evaluator.Pin}
    (s : Supply callerNames cs) (h : (Evaluator.ports l ext).Fits) :
    Numerator cs (some pin) (Evaluator.callerRaw l ext (some pin)) :=
  ⟨(List.nil_sublist _),rfl,fun hx _ => caller_ok s (List.nil_sublist _) hx h⟩

#assert_axioms Numerator.qvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Numerator.direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Numerator.optimized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Numerator.pinned [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
