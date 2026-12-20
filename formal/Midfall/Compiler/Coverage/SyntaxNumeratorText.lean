import Midfall.Compiler.Coverage.SyntaxWeightsText

/-! Identify exact numerator spellings, including the private optimized body. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Envelope
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 65536
set_option maxHeartbeats 2200000

variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}


open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2
open Solidity (Artifact)
open Decider

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂] {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {ar : Artifact}

open Source (Body Table Verifier)
open Direct (num)
open YulSemantics.EVM
open Backend
variable {ctx : PartialCtx} {p : Shell.Pin} {m : Model}

open Backend.Lex (Chars)
open Source (Toks)
open Scope.Grammar (body braces)


open Envelope (light)
open GenAst

open Direct.Structured (Output guardBody guardText)
open Typing (preflight protect lag helpersAt startup verifierTail)
variable {pv : PlanView} {q : Body} {o : Output} {repaired : Bool} {qs : String}

open Typing (Numerator Supply common callerNames OptimizedScope)
variable {cs : Table} {prog : QuotientProgram} {rpl : Qvm.Replies}
  {d : Direct.Build} {ws : List Direct.Write} {pin : Evaluator.Pin}
  {ext : QuotientExternal} {b : Body}

structure Printed (ctx : PartialCtx) (cs : Table) (p : Shell.Pin) (q : Body) where
  privateFields : Private ctx
  text : Stage ctx q
  scope : Numerator cs p q

theorem private_empty (h : ctx.quotientDirect = none) : Private ctx := by
  intro d hd
  rw [h] at hd
  contradiction

theorem private_rendered (h : ctx.quotientDirect = some d.render) : Private ctx := by
  intro q hq
  cases Option.some.inj (hq.symm.trans h)
  rfl

theorem Printed.qvm (he : ctx.quotientExternal = none) (hd : ctx.quotientDirect = none)
    (h : Qvm.Certificate ctx prog rpl) (s : Supply common cs) :
    Printed ctx cs none (Solidity.vmNumerator ctx) := by
  refine ⟨private_empty hd,?_,Numerator.qvm h s none⟩
  rw [Stage,Quotient.inline he hd]
  exact Qvm.program_text h.active h.bounds h.valid h.pow h.limb h.wide

theorem Printed.direct (he : ctx.quotientExternal = none)
    (hd : ctx.quotientDirect = some d.render)
    (h : LiteralDirect.Certificate d ws) (s : Supply common cs) :
    Printed ctx cs none [.block (Direct.terms d (ws.map Direct.Write.emit))] := by
  refine ⟨private_rendered hd,?_,Numerator.direct h s none⟩
  rw [Stage,Quotient.direct he hd]
  exact h.printed

theorem Printed.pinned (he : ctx.quotientExternal = some ext)
    (hd : ctx.quotientDirect = none) (hp : ctx.expectedQuotientCodehash = some pin.2)
    (hc : ctx.simpleSelectorCols.length = l.sortedSimple.length)
    (hb : (Evaluator.ports l ext).Fits) (s : Supply callerNames cs) :
    Printed ctx cs (some pin) (Evaluator.callerRaw l ext (some pin)) :=
  ⟨private_empty hd,Quotient.external_text he hp hc hb,Numerator.pinned s hb⟩

def replaceDirect (ctx : PartialCtx) (d : Direct.Build) (b : Body) :=
  let lines := (YulSemantics.ppStmts opName 0 (Optimized.program d b)).splitOn "\n"
  {ctx with quotientDirect := some {d.render with block := lines}}

theorem replace_release (h : Release ctx) (d : Direct.Build) (b : Body) :
    Release (replaceDirect ctx d b) :=
  ⟨h.trace,h.gas,h.probe,h.embedded,h.defaults⟩

theorem optimized_stage (he : ctx.quotientExternal = none) (h : OptimizedScope d b) :
    Stage (replaceDirect ctx d b) (Optimized.program d b) := by
  let c := replaceDirect ctx d b
  let lines := (YulSemantics.ppStmts opName 0 (Optimized.program d b)).splitOn "\n"
  have hd : c.quotientDirect = some {d.render with block := lines} := rfl
  have hc : c.quotientExternal = none := he
  rw [Stage,Quotient.direct hc hd]
  exact h.printed

#assert_axioms private_empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms private_rendered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.qvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Printed.pinned [propext, Classical.choice, Quot.sound] native []
#assert_axioms replace_release [propext, Classical.choice, Quot.sound] native []
#assert_axioms optimized_stage [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
