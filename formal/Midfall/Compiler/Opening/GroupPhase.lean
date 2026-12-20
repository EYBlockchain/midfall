import Midfall.Compiler.Opening.Initialize

/-!
Phase A. Every nonzero scaling preserves the actual KZG partition.
At zero the checked duplicate forces native failure and the same
point-set collapse violates a target inversion guard.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.Generator.Certified
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM
open Weights (Algebra Trace)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times resultSlot selectorSlot)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
open Direct.Structured (Bindings)

open NativeSchedule (entry scale count Ordered mapPoint key)
open Midfall.Lowering.Stage (PcsReads pcsReads)
open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)
variable {G G₂ Gₜ : Type}
  [Group G] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G G₂ Gₜ]
variable {ι : Inputs G} {u : Rename G} {vk : VerifyingKey FrR G}
    {codec : G1Codec G} {generator : G} {k : Tail G} {o : CertOut}
    {p : Program} {b : Bindings} {body : Source.Body} {fc : FieldConsts FrR}
    {raw : PcsReads FrR G} {t₂ t₃ : Transcript} {runtime : Bool}

def Program.gs (p : Program) (vk : VerifyingKey FrR G) (o : CertOut) :=
  guards (p.rows vk o.out.plan) (x3At o.out.plan)

def Program.points (p : Program) (u : Rename G) := p.joint.sets.map (Array.map u.scale)

def Program.fields (p : Program) (ι : Inputs G) := p.joint.evaluations.map (fieldArray ι.scalar)

omit [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)] in
theorem Rename.projections (u : Rename G) (qs : Array (Query Nat)) :
    (qs.map u.query).toList.map entry = (qs.toList.map entry).map (NativeSchedule.scale u.x) := by
  rw [Array.toList_map,List.map_map,List.map_map]
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_apply,entry,query,NativeSchedule.scale,mapPoint,scale]
  cases q.commitment <;> rfl

theorem Rename.at_zero (hx : u.x = 0) {qs : Array (Query Nat)}
    (h : rejectedAtZero qs = true) :
    ∃ e, constructIntermediateSets (kzgCommitBeq (P := P)) (qs.map u.query) = .error e := by
  simp only [rejectedAtZero,Bool.and_eq_true,decide_eq_true_eq] at h
  cases he : constructIntermediateSets (kzgCommitBeq (P := P)) (qs.map u.query) with
  | error e => exact ⟨e,rfl⟩
  | ok v =>
    obtain ⟨cm,ps⟩ := v
    have ho : Ordered ((qs.map u.query).toList.map entry) := by
      rw [u.projections,Ordered,List.pairwise_map]
      exact h.1
    have hm := NativeSchedule.count_of_construct NativeSchedule.slots_kzg ho he
    rw [u.projections,hx,h.2] at hm
    contradiction

theorem Interprets.at_zero (h : Interprets ι u vk o p generator k)
    (hc : Certificate vk o b body p) (hx : u.x = 0) :
    ¬Clean ι.scalar (p.gs vk o) ∧
      ∃ e, constructIntermediateSets (kzgCommitBeq (P := P)) (p.qs.map u.query) = .error e :=
  ⟨hc.shape.collapsed h.rotates hx _,u.at_zero hx hc.zero⟩

theorem Interprets.nonzero (h : Interprets ι u vk o p generator k)
    (hc : Certificate vk o b body p) (hfc : fc.numBits = 255) (hx : u.x ≠ 0) :
    ∃ cm ps ms, constructIntermediateSets (kzgCommitBeq (P := P)) (p.qs.map u.query) =
        .ok (cm,ps) ∧
      MultiPrepare.buildQ (P := P) Features.solidity fc k.x1 cm ps =
        .ok (ms,p.fields ι,p.points u) ∧ Relates ι ms p.joint.commitments := by
  have hg := u.construct hx (u.respects_kzg (P := P)) hc.groups
  have hw : truncatedPowers fc.numBits k.x1 p.width =
      (weights 2 p.width).map (Term.eval ι.scalar) := by rw [hfc,h.x1.weights]
  obtain ⟨ms,hms,hr⟩ := h.basis.build (P := P) (cm := p.cm) (ps := p.ps) fc k.x1
    rfl hw hc.terms
  exact ⟨_,_,ms,hg,hms,hr⟩

omit [Module (ZMod r) (Additive G)] in
theorem Interprets.fEval (h : Interprets ι u vk o p generator k)
    (hc : Certificate vk o b body p) (hx : u.x ≠ 0) :
    Reflects ι.scalar (p.gs vk o) (p.f vk o.out.plan)
      (MultiPrepare.fEval (p.points u) (p.fields ι) k.qEvals k.x2 k.x3) := by
  have he := hc.shape.fEval h.rotates hx h.q h.n (x2At o.out.plan) (x3At o.out.plan) h.inverses
  rw [h.x2,h.x3] at he
  exact he

#assert_axioms Interprets.at_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Interprets.nonzero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Interprets.fEval [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
