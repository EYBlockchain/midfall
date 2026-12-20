import Midfall.Compiler.Coverage.SyntaxEnvelope
import Midfall.Compiler.Coverage.SyntaxQuotientScope
import Midfall.Compiler.Coverage.SyntaxOptimizedPrint

/-! The four numerator branches all satisfy the same printed block contract. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Quotient
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 65536
set_option maxHeartbeats 3500000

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

open Evaluator (Ports ports callerRaw)
variable {ext : QuotientExternal} {pin : Evaluator.Pin} {s t : String}


open Typing Scope
variable {b : Body} {o : Direct.Build} {fs : List Direct.Write} {c : Bool}
  {prog : QuotientProgram} {replies : Qvm.Replies}

def primary (ctx : PartialCtx) :=
  stage ctx (renderQuotientHelpers ctx) (renderQuotientNumeratorBlock ctx)

def source (ctx : PartialCtx) :=
  renderQuotientAndLinearization ctx (renderQuotientHelpers ctx) (renderQuotientNumeratorBlock ctx)

structure SupplyFor (cs : Table) (p : Shell.Pin) : Prop where
  ready : Supply common cs
  pinned : p.isSome = true → Supply callerNames cs

structure Arm (ctx : PartialCtx) (p : Shell.Pin) (b : Body) : Prop where
  text : Piece (primary ctx).toList (body b)
  extra : Optional (prototypes b)
  decl : declared b = []
  checked : ∀ {cs : Table} {c : Bool} {xs : Names}, SupplyFor cs p → xs ⊆ walked →
    Chunk (frame cs p c (prototypes b) (xs ++ active)) b

theorem Arm.full (h : Arm ctx p b) (hr : Envelope.Release ctx) (hk : ctx.k < 2^256) :
    Piece (source ctx).toList (body (b ++ emitQuotientLinAt ctx.k)) := by
  rw [source,split_at hr,String.toList_append,Envelope.body_append]
  exact h.text.append (linear_text hk)

theorem Arm.vm (h : Qvm.Certificate ctx prog replies) (he : ctx.quotientExternal = none)
    (hd : ctx.quotientDirect = none) : Arm ctx none (Solidity.vmNumerator ctx) := by
  have hq := Qvm.parsed h.active h.bounds h.valid h.pow
  have hp : prototypes (Solidity.vmNumerator ctx) = Qvm.signatures := by rw [hq,Qvm.program_sig]
  constructor
  · rw [primary,inline he hd]
    exact Qvm.program_text h.active h.bounds h.valid h.pow h.limb h.wide
  · rw [hp];exact qvm_optional
  · rw [hq,Qvm.program_decl]
  · intro cs c xs hs hx
    rw [hp]
    exact qvm_ok hs.ready _ c hx h

theorem Arm.direct (h : LiteralDirect.Certificate o fs)
    (he : ctx.quotientExternal = none) (hd : ctx.quotientDirect = some o.render) :
    Arm ctx none [.block (Direct.terms o (fs.map Direct.Write.emit))] := by
  constructor
  · rw [primary,Quotient.direct he hd]
    exact h.printed
  · exact List.nil_sublist _
  · rfl
  · intro cs c xs hs hx
    exact typed_main hs.ready _ _ (List.nil_sublist _) hx (h.typed 62 common Typing.main)

def update (ctx : PartialCtx) (d : Direct.Build) (b : Body) :=
  {ctx with quotientDirect := some {d.render with
    block := (YulSemantics.ppStmts opName 0 (Optimized.program d b)).splitOn "\n"}}

theorem Arm.optimized (h : OptimizedScope o b) (he : ctx.quotientExternal = none) :
    Arm (update ctx o b) none (Optimized.program o b) := by
  constructor
  · rw [primary,Quotient.direct (ctx := update ctx o b) he rfl]
    exact h.printed
  · exact List.nil_sublist _
  · rfl
  · intro cs c xs hs hx
    exact h.chunk hs.ready (List.nil_sublist _) hx

theorem Arm.pinned (h : ctx.quotientExternal = some ext)
    (hp : ctx.expectedQuotientCodehash = some pin.2)
    (hc : ctx.simpleSelectorCols.length = l.sortedSimple.length) (hd : (ports l ext).Fits) :
    Arm ctx (some pin) (callerRaw l ext (some pin)) := by
  constructor
  · exact external_text h hp hc hd
  · exact List.nil_sublist _
  · rfl
  · intro cs c xs hs hx
    exact caller_ok (hs.pinned rfl) (List.nil_sublist _) hx hd

#assert_axioms Arm.full [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arm.vm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arm.direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arm.optimized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Arm.pinned [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Quotient
