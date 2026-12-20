import Midfall.Compiler.Coverage.SyntaxBases
import Midfall.Compiler.Coverage.Flow.Model

/-! All header claims from semantic lowering and the planned public memory bounds. -/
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


open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2
open Solidity (Artifact)
open Decider (Accepted Lowered)
open Constants

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂] {gi : GenInput r G₁ G₂ Gₜ} {out : CertOut} {ar : Artifact}

theorem no_direct (h : Arithmetic.Produced gi out) : out.out.plan.direct = none := by
  cases h with
  | relative hg =>
    obtain ⟨_,_,_,_,_,_,_,hp⟩ := hg.lowering
    exact hp.direct
  | original h =>
    obtain ⟨payload,_,_,_,_,ok⟩ := generate_spec h
    unfold generateAll at ok
    obtain ⟨raw,_,ok⟩ := Certified.cert_except_bind_ok ok
    obtain ⟨plan,hplan,ok⟩ := Certified.cert_except_bind_ok ok
    obtain ⟨blocks,_,ok⟩ := Certified.cert_except_bind_ok ok
    obtain ⟨model,_,ok⟩ := Certified.cert_except_bind_ok ok
    split at ok
    · have he : { plan := plan, qblocks := blocks, model := model } = out.out := Except.ok.inj ok
      rw [← he]
      exact Certified.newFromVk_direct_none Features.solidity _
        gi.vk.cs raw gi.cfg.numInstances gi.cfg.accumulator _ plan hplan
    · cases ok

theorem runtime (g : Origin z l cfg) (s : Small z) : l.vk.runtimeLen < 2^200 := by
  change 1 + l.vk.len < 2^200
  rw [←g.bytes]
  have he := s.edge
  have hv := z.v_le
  have h := z.evals_le
  unfold Flow.Site.edge at he
  omega

theorem available {b : Direct.Build} (g : Origin z l cfg)
    (s : Small z) (c : Reserve cfg)
    (p : Direct.Bound l b) (v : b.layout.Valid b.gs) : Space b.layout := by
  have hs : b.layout.stack < 2^256 := by
    rw [p.stack,g.scratch.stack]
    have he := s.edge
    have hsel := s.selectors
    have hw := c.state
    unfold Flow.Site.edge at he
    unfold Flow.stackBase Flow.tmpBase Flow.selBase alignUp
    omega
  have hm := lt_of_le_of_lt v.2.2.1 hs
  refine ⟨hm,lt_of_le_of_lt v.2.1 ?_⟩
  unfold Direct.Layout.power at hm
  omega

theorem suffix (h : Lowered gi ar) (g : Origin z ar.output.out.plan cfg)
    (s : Small z) (c : Reserve cfg) :
    lines (partialCtxOfVerifier ar.output.out.model) = ar.extra.map extraLine ∧
    Constants.Shape ar.extra ∧ ∀ p ∈ ar.extra, Scope.Constant p := by
  have ht := assembled h
  cases h with
  | @qvm o h =>
    change (match o.out.model.quotientDirect with
      | some q => q.constants | none => []) = [].map extraLine ∧
      Constants.Shape [] ∧ ∀ p ∈ ([] : Source.Table), Scope.Constant p
    have hd : o.out.model.quotientDirect = none := by
      cases hf : gi.flags.externalQuotient with
      | true =>
        obtain ⟨_,_,hr⟩ := Assembly.external ht hf
        exact hr.direct
      | false =>
        obtain ⟨_,_,hr⟩ := Assembly.compact ht hf (no_direct h)
        exact hr.direct
    rw [hd]
    exact ⟨rfl,Or.inl rfl,by simp⟩
  | @direct o fs h _ d =>
    change (match o.result.out.model.quotientDirect with
      | some q => q.constants | none => []) = (directTable o.build.layout).map extraLine ∧ _
    rw [d.2.2.2.2.1]
    exact ⟨direct_lines _,.inr ⟨o.build.layout,rfl⟩,(available g s c h.plan d.1).valid.2⟩


def header (gi : GenInput r G₁ G₂ Gₜ) (ar : Artifact) : Source.Header :=
  Assembly.parsed ar.output.out.plan ar.output.out.model gi.flags ar.extra

structure Published (gi : GenInput r G₁ G₂ Gₜ) (ar : Artifact) : Prop where
  model : Built gi ar.output
  runtime : ar.output.out.plan.vk.runtimeLen < 2^200
  fixed : ar.output.out.model.accFixedBases = []
  printable : Readable (partialCtxOfVerifier ar.output.out.model)
    (expectedVkCodehashOf ar.output.out.plan.vk) gi.flags.expectedQuotient ar.extra
  params : Solidity.Parameters (renderOf gi ar.output).pv ar.output.out.model ar.extra
  key : Solidity.KeyLayout (renderOf gi ar.output).pv ar.output.out.model gi.cfg.numInstances
  anchors : Anchors ar.output (header gi ar)

theorem generated (h : Lowered gi ar) (a : Accepted gi) (g : Origin z ar.output.out.plan cfg)
    (s : Small z) (c : Reserve cfg) : Published gi ar := by
  have b := assembled h
  have hs : gi.flags.separate = true := a.shape.separate
  have hv := b.bases a
  have hl := runtime g s
  have hm := Assembly.fits b g s c hv
  obtain ⟨he,hshape,hvalid⟩ := suffix h g s c
  have hr := Assembly.readable b hs hl (pin_size a.placed) hm he hvalid
  obtain ⟨ht,hi⟩ := Limits.minima g
  exact ⟨b,hl,hv,hr,Assembly.parameters b hs hr gi.cfg.accumulator ht hi,
    Assembly.keyLayout b hm hl gi.cfg.accumulator,Assembly.anchors b hs hr hshape⟩

omit [DecidableEq G₂] in
theorem Published.consistent (p : Published gi ar)
    (h : NativeSchedule.check gi.vk ar.output.out.plan.proofLayout = true) :
    Solidity.consistent gi ar :=
  ⟨p.params,p.key,h⟩

#assert_axioms no_direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms runtime [propext, Classical.choice, Quot.sound] native []
#assert_axioms available [propext, Classical.choice, Quot.sound] native []
#assert_axioms suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Published.consistent [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax
