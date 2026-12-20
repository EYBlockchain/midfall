import Midfall.Compiler.Coverage.SyntaxFileProfile
import Midfall.Compiler.Parity.Syntax

/-! Retrieve the exact scoped and parsed verifier chosen by each reader. -/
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

open Typing (Supply common carried Numerator)
open Solidity (viewOf)
open YulSemantics (Stmt)
variable {cs : Table}

def restOf (gi : GenInput r G₁ G₂ Gₜ) (ar : Artifact) (o : Output) (repaired : Bool)
    (q : Body) :=
  verifierTail (partialCtxOfVerifier ar.output.out.model) (viewOf gi ar) o repaired q

def result (gi : GenInput r G₁ G₂ Gₜ) (ar : Artifact) (o : Output) (repaired : Bool)
    (q : Body) := parsed gi ar (restOf gi ar o repaired q)

def bytes (gi : GenInput r G₁ G₂ Gₜ) (ar : Artifact) (o : Output) (repaired : Bool)
    (qs : String) :=
  let m := ar.output.out.model
  (file m (assembledParts m (viewOf gi ar) o repaired qs)).toUTF8

structure FieldsOK (gi : GenInput r G₁ G₂ Gₜ) (ar : Artifact)
    (o : Output) (repaired : Bool) (qs : String) (q : Body) : Prop where
  privateFields : Private (partialCtxOfVerifier ar.output.out.model)
  points : repaired = true → PointCheck.Shape (viewOf gi ar)
  checks : repaired = true → Print.Guards o
  text : QuotientText (viewOf gi ar) qs q
  scope : Numerator (header gi ar).constants gi.flags.expectedQuotient q

variable (h : FilePlan gi ar z cfg) (f : FieldsOK gi ar o repaired qs q)
include h f
omit [DecidableEq G₂]

theorem FieldsOK.whole :
    let m := ar.output.out.model
    let ctx := partialCtxOfVerifier m
    Ready m (assembledParts m (viewOf gi ar) o repaired qs) (restOf gi ar o repaired q) ∧
    Typing.Outer (header gi ar).constants gi.flags.expectedQuotient ctx.expectedHasAccumulator
      (Scope.prototypes q) (mainGuardBlock ++ restOf gi ar o repaired q) := by
  have he := h.entry f.points f.checks
  exact ⟨(h.core f.privateFields).ready he h.batch f.text,Typing.whole he f.scope h.close⟩

theorem FieldsOK.decider :
    Shell.verifier gi.flags.expectedQuotient (bytes gi ar o repaired qs) =
      some (result gi ar o repaired q) ∧
    Shell.check gi.flags.expectedQuotient (bytes gi ar o repaired qs) = true := by
  obtain ⟨w,t⟩ := FieldsOK.whole h f
  have hm := Smoke.profile h.published h.origin h.small h.reserve
  exact recover_ext h.accepted h.published h.origin h.small h.reserve w
    (t.shell h.support h.constants hm.1.fits)

theorem FieldsOK.base (hp : gi.flags.expectedQuotient = none) :
    Source.verifier (bytes gi ar o repaired qs) = some (result gi ar o repaired q) ∧
    Scope.verifierCheck (bytes gi ar o repaired qs) = true ∧
    Source.pins ar.output (result gi ar o repaired q) := by
  obtain ⟨w,t⟩ := FieldsOK.whole h f
  rw [hp] at t
  have hm := Smoke.profile h.published h.origin h.small h.reserve
  exact recover_base h.accepted h.published h.origin h.small h.reserve w hp
    (t.base h.support h.constants hm.1.fits)

theorem FieldsOK.compare (hp : gi.flags.expectedQuotient = none) :
    Source.compare ar.output (mainGuardBlock ++ restOf gi ar o repaired q)
      (result gi ar o repaired q) = true := by
  have hs := (FieldsOK.base h f hp).2.2
  rw [Source.compare,decide_eq_true hs,abi_eq h.published.params,
    Bool.and_eq_true,Bool.and_eq_true,Parity.body_iff,Parity.body_iff]
  exact ⟨⟨rfl,rfl⟩,rfl⟩

#assert_axioms FieldsOK.whole [propext, Classical.choice, Quot.sound] native []
#assert_axioms FieldsOK.decider [propext, Classical.choice, Quot.sound] native []
#assert_axioms FieldsOK.base [propext, Classical.choice, Quot.sound] native []
#assert_axioms FieldsOK.compare [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
