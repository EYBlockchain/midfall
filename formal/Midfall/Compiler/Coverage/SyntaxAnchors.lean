import Midfall.Compiler.Coverage.SyntaxFits
import Midfall.Compiler.Coverage.SyntaxWidth
import Midfall.Compiler.Decider.Program

/-! Link the header recovered from generated source to all public anchors
and the live addresses used by the quotient linearization. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax
open Midfall Midfall.Generator Midfall.Lowering Midfall.Yul
open Midfall.LoweringV2 (Model)
open Midfall.LoweringV3 (cAddr)
open Midfall.Generator.QuotientFold Midfall.Generator.Certified
open Flow (Origin)
open Layout (atOffset)
open PlanNew (pn)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {z : Flow.Site} {l : Vm.Plan} {cfg : VerifierMemoryLayoutConfig}

open Source (Body Header Table Verifier)
open Midfall.LoweringV2 (constTableOf)
open Decider
open Constants

structure Anchors (o : CertOut) (hd : Header) : Prop where
  payload : hd.payload = o.out.plan.vk.len
  runtime : hd.runtime = o.out.plan.vk.runtimeLen
  codehash : hd.codehash = (expectedVkCodehashOf o.out.plan.vk).toNat
  build : hd.buildId = o.out.model.buildId.toNat
  table : hd.constants = constTableOf o.out.model
  scope : Scope.Constants hd.constants
  slots : Source.Addresses o hd.constants
  separate : o.out.model.embeddedVk.isNone = true

variable {o : CertOut} {v : Verifier} {p : Shell.Pin} {xs : Table} {hd : Header}

theorem Anchors.link (h : Anchors o hd) (he : v.head = hd) : Decider.anchors o v := by
  rw [← he] at h
  exact ⟨h.payload,h.runtime,h.codehash,h.build,h.table⟩

theorem Anchors.pins (h : Anchors o hd) (he : v.head = hd)
    (hx : o.out.model.quotientExternal = none) (hs : Source.wellScoped v = true) :
    Source.pins o v := by
  rw [← he] at h
  exact ⟨h.payload,h.runtime,h.codehash,h.build,h.table,h.separate,
    Option.isNone_iff_eq_none.mpr hx,hs,h.slots⟩

theorem r_local (h : Scope.Constants xs) : xs.lookup "r" = none := by
  rw [List.lookup_eq_none_iff]
  intro d hd
  have u := (h.2 _ hd).2.1
  apply bne_iff_ne.mpr
  intro eq
  rw [←eq] at u
  contradiction

theorem header_positions (ctx : PartialCtx) (hash : Word256) (p : Shell.Pin) (xs : Table) :
    let t := (head ctx hash p xs).constants
    t.lookup "X_MPTR" = some (cAddr ctx.memory.xMptr) ∧
    t.lookup "QUOTIENT_MPTR" = some (cAddr ctx.memory.quotientMptr) ∧
    t.lookup "FR_MODULUS" = some Assumptions.r := by
  dsimp only [head,Header.constants,Constants.positions,costs]
  cases p <;> cases ctx.expectedHasAccumulator <;> refine ⟨?_,?_,?_⟩ <;> kernel_rfl

theorem Assembly.anchors {blocks : Vm.Plan → Bool → QuotientComputationBlocks}
    {i : ArtifactBuildInputs} {f : RenderFlags}
    (a : Assembly blocks i f o.out.plan o.out.model) (hs : f.separate = true)
    (h : Readable (partialCtxOfVerifier o.out.model)
      (expectedVkCodehashOf o.out.plan.vk) f.expectedQuotient xs)
    (shape : Constants.Shape xs) :
    Anchors o (parsed o.out.plan o.out.model f xs) := by
  have hc := h.scope shape
  refine ⟨a.vkLen,?_,rfl,rfl,h.inlining.symm,hc,?_,Option.isNone_iff_eq_none.mpr (a.key hs).2⟩
  · change o.out.model.vkLen+1 = 1+o.out.plan.vk.len
    rw [a.vkLen,Nat.add_comm]
  · have t := header_positions (partialCtxOfVerifier o.out.model) (expectedVkCodehashOf o.out.plan.vk)
      f.expectedQuotient xs
    have hx : Source.xSlot o = cAddr (partialCtxOfVerifier o.out.model).memory.xMptr :=
      congrArg (fun m : VerifierMemoryLayout => cAddr m.xMptr) a.memory.symm
    have hq : Source.quotientSlot o = cAddr (partialCtxOfVerifier o.out.model).memory.quotientMptr :=
      congrArg (fun m : VerifierMemoryLayout => cAddr m.quotientMptr) a.memory.symm
    rw [Source.Addresses,hx,hq]
    have bx := h.xMptr.bound
    have bq := h.quotientMptr.bound
    exact ⟨t.1,t.2.1,r_local hc,t.2.2,by omega,by omega⟩

#assert_axioms Anchors.link [propext, Classical.choice, Quot.sound] native []
#assert_axioms Anchors.pins [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.anchors [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
