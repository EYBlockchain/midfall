import Midfall.Compiler.Coverage.SyntaxWholeText

/-! Derive the source-checking parameters from the actual plan, layout and inputs. -/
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

structure FilePlan (gi : GenInput r G₁ G₂ Gₜ) (ar : Artifact)
    (z : Flow.Site) (cfg : VerifierMemoryLayoutConfig) : Prop where
  accepted : Accepted gi
  published : Published gi ar
  built : Flow.Built gi ar.output
  origin : Origin z ar.output.out.plan cfg
  small : Small z
  reserve : Reserve cfg
  instances : gi.cfg.numInstances = z.n
  exponent : gi.vk.domain.k < 64
  pcs : Pcs.Gives ar.output.out.model.pcsComputations (viewOf gi ar)
  regions : ∃ bs : List Body, emitPcsFromPlan (viewOf gi ar) = [.block (bs.map Stmt.block)] ∧
    ∀ x ∈ bs, Typing.region 62 common Typing.main x = true

theorem carried_supply {hash : Word256}
    (h : Constants.Readable ctx hash p cs) (s : Constants.Shape cs)
    (ha : ctx.expectedHasAccumulator = true) :
    Supply carried (Constants.head ctx hash p cs).constants := by
  apply (Typing.supplies h s).sub
  intro x hx
  apply List.mem_append_left
  rcases List.mem_cons.mp hx with rfl|hx
  · simp only [Constants.fixed,ha,ite_true,Constants.gasName,List.mem_append,List.mem_cons,
      true_or,or_true]
  · exact Typing.common_subset _ _ hx

omit [DecidableEq G₂] in
theorem accumulator (h : Built gi ar.output) :
    (partialCtxOfVerifier ar.output.out.model).expectedHasAccumulator =
      (viewOf gi ar).hasAccumulator := by
  change ar.output.out.model.expectedHasAccumulator = gi.cfg.accumulator.isSome
  rw [Assembly.acc h,accExpectationsOf]
  simp only [artifactInputsOf]
  cases gi.cfg.accumulator <;> rfl

namespace FilePlan
variable (h : FilePlan gi ar z cfg)
include h
omit [DecidableEq G₂]

theorem values : Load.Values (partialCtxOfVerifier ar.output.out.model) :=
  Load.values h.accepted h.published h.origin h.small h.instances h.exponent

theorem support : Supply common (header gi ar).constants :=
  Typing.public_names h.published.printable (Typing.artifact _)

theorem constants : Scope.Constants (header gi ar).constants :=
  h.published.printable.scope (Typing.artifact _)

theorem carry : (partialCtxOfVerifier ar.output.out.model).expectedHasAccumulator = true →
    Supply carried (header gi ar).constants :=
  carried_supply h.published.printable (Typing.artifact _)

theorem view : Flow.Taken z (viewOf gi ar) :=
  Flow.taken h.origin h.built h.instances

theorem windows :
    let pv := viewOf gi ar
    Patch.Fits pv.k pv.numInstances pv.numNegLagranges := by
  refine ⟨h.values.words.k,?_,?_⟩
  · rw [h.view.instances]
    exact (Parser.bounds h.small).instances
  · rw [h.view.lagrange]
    have := h.small.rotation
    omega

theorem batch : (viewOf gi ar).memory.accumulatorPairingBatchMptr = 4096 := by
  change ar.output.out.plan.memory.accumulatorPairingBatchMptr = 4096
  rw [← Assembly.memory h.published.model]
  exact h.values.batch

theorem core (hp : Private (partialCtxOfVerifier ar.output.out.model)) :
    Core ar.output.out.model (viewOf gi ar) :=
  ⟨Parser.printed h.accepted h.built h.origin h.small h.instances,hp,
    rfl,rfl,rfl,accumulator h.published.model,h.pcs⟩

theorem entry (hv : repaired = true → PointCheck.Shape (viewOf gi ar))
    (hg : repaired = true → Print.Guards o) :
    Typing.Entry (header gi ar).constants (partialCtxOfVerifier ar.output.out.model)
      (viewOf gi ar) o repaired :=
  ⟨h.support,h.carry,h.values,⟨z,Parser.bounds h.small,h.view⟩,h.windows,hv,hg⟩

theorem close : Typing.Closing (viewOf gi ar) := ⟨h.windows.kBound,h.batch,h.regions⟩

end FilePlan

#assert_axioms carried_supply [propext, Classical.choice, Quot.sound] native []
#assert_axioms accumulator [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.values [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.support [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.constants [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.carry [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.view [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.windows [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.batch [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.core [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.entry [propext, Classical.choice, Quot.sound] native []
#assert_axioms FilePlan.close [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Envelope
