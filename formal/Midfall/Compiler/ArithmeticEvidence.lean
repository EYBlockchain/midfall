import Midfall.Compiler.ArithmeticPlan
import Midfall.Compiler.Shared

/-! Projection from the two checked QVM planning procedures to shared semantic evidence. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Arithmetic

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute Midfall.Generator.PlanNew
open Midfall.Generator.QuotientEvaluator

open Midfall.Generator.QuotientBlocks

variable {n : Nat} {rel : Candidate} {m : ConstraintSystemMeta} {δ : Fr r}
  {cs : ConstraintSystem (Fr r)} {enc : Option Generator.AccumulatorEncoding}
  {l : Vm.Plan}

structure Planned (rel : Candidate) (δ : Fr r) (cs : ConstraintSystem (Fr r))
    (m : ConstraintSystemMeta) (l : Vm.Plan) : Prop where
  key : l.vk = rel.key
  direct : l.direct = none
  meta_eq : l.meta_.numEvals = m.numEvals ∧ l.meta_.protocol = m.protocol
  wire : ProofCalldataLayout.fromProtocol l.meta_.protocol abiVerifyProofProofCptr
    l.meta_.numEvals l.meta_.numPointSets = .ok l.proofLayout
  words : vkCarriesBuild l.vk rel.build = true
  parts : ∃ p, Descriptor.parts (frFieldCtx δ) (labels cs) l.meta_ l.data = .ok p ∧
    l.sortedSimple = p.sortedSimple

theorem planned
    (h : newRel rel Features.solidity (frFieldCtx δ) cs m n enc rel.key = .ok l) :
    Planned rel δ cs m l := by
  unfold newRel at h
  obtain ⟨⟨vp,t,d,pre⟩,hs,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨proof,hp,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨native,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨pcs,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨acc,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨mem,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨op,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨⟨p,u,a⟩,_,h⟩ := Certified.cert_except_bind_ok h
  dsimp only at h
  split at h
  · split at h
    · rename_i hw
      obtain ⟨parts,he,h⟩ := Certified.cert_except_bind_ok h
      split at h
      · rename_i hc
        cases h
        refine ⟨rfl,rfl,LoweringV3.metaDataForStableStaticLayout_meta_preserved _ rfl _ _ _ _ hs,
          hp,?_,parts,he,?_⟩
        · exact hw
        · exact hc
      · cases h
    · cases h
  · cases h
  · cases h

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {o : CertOut}

structure Generated (gi : GenInput r G₁ G₂ Gₜ) (o : CertOut) : Prop where
  run : generate gi = .ok o
  lowering : ∃ raw v rel,
    ConstraintSystemMeta.new Features.solidity gi.vk.cs gi.cfg.numCommittedInstances = .ok raw ∧
    generateBaseVk gi.codecs (buildInputsOf gi raw) = .ok v ∧
    candidate (frFieldCtx gi.E.delta) gi.vk.cs raw v = .ok rel ∧
    srsFingerprint gi.codecs (buildInputsOf gi raw) = .ok o.fingerprint ∧
    Planned rel gi.E.delta gi.vk.cs raw o.out.plan
  blocks : Callback.qvm gi.vk gi.E.delta o.out.plan =
    .ok o.out.qblocks
  render : generateVerifierFromPlan (fun _ _ => o.out.qblocks) (artifactInputsOf gi o.fingerprint)
    gi.flags o.out.plan = .ok o.out.model
  valid : Halo2Verifier.validateLayout o.out.model = .ok ()

theorem generated (ok : generate gi = .ok o) : Generated gi o := by
  have h := ok
  unfold generate buildVM at h
  obtain ⟨raw,hr,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨v,hv,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨rel,hc,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨fp,hf,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨l,hl,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨qs,hq,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨model,hm,h⟩ := Certified.cert_except_bind_ok h
  split at h
  · rename_i hp
    cases h
    exact ⟨ok,⟨raw,v,rel,hr,hv,hc,hf,planned hl⟩,hq,hm,hp⟩
  · cases h

/-- A successful generation is always witnessed by the exact ordinary
generator equation or the complete arithmetic generation trace. -/
inductive Produced (gi : GenInput r G₁ G₂ Gₜ) (o : CertOut) : Prop
  | original : Generates gi o → Produced gi o
  | relative : Generated gi o → Produced gi o

/-- On the arithmetic path the payload bound refers to the actual
emitted key. Calling the old hybrid planner here would check a different key. -/
structure Counts (gi : GenInput r G₁ G₂ Gₜ) (o : CertOut) : Prop where
  payload : o.out.plan.vk.len < 2^200
  instances : gi.cfg.numInstances < 2^32
  metaCounts : ∀ m, rawMetaOf gi = some m → MetaCountsBound m

def counts (gi : GenInput r G₁ G₂ Gₜ) (o : CertOut) : Bool :=
  decide (o.out.plan.vk.len < 2^200) && decide (gi.cfg.numInstances < 2^32) &&
    match rawMetaOf gi with
    | some m => metaCountsBoundB m
    | none => true

theorem actual (hg : Generates gi o) (h : CountBound gi) : Counts gi o := by
  obtain ⟨p,_,_,hp,he⟩ := payloadOf_of_generates hg
  exact ⟨show (renderOf gi o).plan.vk.len < 2^200 by rw [he]; exact h.payload p hp,
    h.instances,h.metaCounts⟩

theorem of_counts (h : counts gi o = true) : Counts gi o := by
  simp only [counts,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro m hm
  rw [hm] at h
  exact metaCountsBound_of_b h.2

def check (gi : GenInput r G₁ G₂ Gₜ) (o : CertOut) : Bool :=
  checkShared gi o && counts gi o && stackCheck o && Vm.validate gi.vk (relative o.out.plan)

def checked (gi : GenInput r G₁ G₂ Gₜ) : Option CertOut :=
  (generate gi).toOption.filter (check gi)

structure Post (gi : GenInput r G₁ G₂ Gₜ) (o : CertOut) : Prop where
  generated : Produced gi o
  validation : VmPost gi o ∨ Generated gi o ∧ check gi o = true
  common : Shared gi o
  counts : Counts gi o
  boundedStack : ∃ b, quotientBuildOf o.out.plan = some b ∧ b.maxStack ≤ b.bytes.size

theorem old {fuel : Nat} (h : Vm.compile fuel gi = some o) : Post gi o ∧
    ∃ q rows c a, Vm.Certificate gi.vk (packetPlan gi.vk o.out.plan) q rows c a := by
  obtain ⟨hc,hv⟩ := (Vm.compile_iff ..).mp h
  have hp := compileVm_ok hc
  exact ⟨⟨.original hp.generated,.inl hp,vm_shared hc,actual hp.generated hp.counts,hp.boundedStack⟩,
    (Vm.validate_iff ..).mp (physical_ok ((Vm.validate_iff ..).mpr hv))⟩

theorem checked_ok (h : checked gi = some o) : Post gi o ∧
    ∃ q rows c a, Vm.Certificate gi.vk (packetPlan gi.vk o.out.plan) q rows c a := by
  obtain ⟨he,hv⟩ := Option.filter_eq_some_iff.mp h
  have hg : generate gi = .ok o := by
    cases hx : generate gi <;> simp_all [Except.toOption]
  have ho := generated hg
  have ht := hv
  simp only [check,Bool.and_eq_true] at hv
  obtain ⟨⟨⟨hs,hc⟩,hb⟩,hm⟩ := hv
  refine ⟨⟨.relative ho,.inr ⟨ho,ht⟩,(checkShared_iff ..).mp hs,of_counts hc,?_⟩,?_⟩
  · unfold stackCheck at hb
    cases hh : quotientBuildOf o.out.plan with
    | none => simp [hh] at hb
    | some b => exact ⟨b,rfl,by simpa [hh] using hb⟩
  · rw [relative_plan hm]
    exact (Vm.validate_iff ..).mp hm


#assert_axioms planned [propext, Classical.choice, Quot.sound] native []
#assert_axioms generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms actual [propext, Classical.choice, Quot.sound] native []
#assert_axioms of_counts [propext, Classical.choice, Quot.sound] native []
#assert_axioms old [propext, Classical.choice, Quot.sound] native []
#assert_axioms checked_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Arithmetic
