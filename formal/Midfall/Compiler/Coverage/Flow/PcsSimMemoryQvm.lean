import Midfall.Compiler.Coverage.Flow.PcsSimMemoryLayout

/-! Preserve the exact reservation in both the relative and the original QVM plans. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 450000

noncomputable section

variable {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}


namespace Flow.PcsSim

open Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientEvaluator

variable {n : Nat} {rel : Arithmetic.Candidate} {m : ConstraintSystemMeta} {δ : Fr r}
  {c : ConstraintSystem (Fr r)} {enc : Option Generator.AccumulatorEncoding}
  {l : Vm.Plan} {vk : Halo2VerifyingKey} {vp : Ptr} {mem : VerifierMemoryLayout}
  {o : CertOut} {typed : Bool} {gs : Direct.Gates} {db : Direct.Build}
  {gc : GeneratorConfig}

theorem relative_pcs
    (h : Arithmetic.newRel rel Features.solidity (frFieldCtx δ) c m n enc rel.key = .ok l) :
    Sized l := by
  unfold Arithmetic.newRel at h
  obtain ⟨⟨vp,meta_,dat,_⟩,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨pcs,hp,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨mem,hm,h⟩ := Certified.cert_except_bind_ok h
  have hc : mem.pcs = pcs := layout_pcs hm
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨⟨_,_,_⟩,_,h⟩ := Certified.cert_except_bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  split at h <;> try contradiction
  cases h
  exact hp.trans (congrArg Except.ok hc.symm)

theorem original_pcs
    (h : newFromVk Features.solidity (frFieldCtx δ) c m n enc vk = .ok l) :
    Sized l := by
  unfold newFromVk at h
  obtain ⟨⟨vp,meta_,dat,_⟩,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨pcs,hp,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨mem,hm,h⟩ := Certified.cert_except_bind_ok h
  have hc : mem.pcs = pcs := layout_pcs hm
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  obtain ⟨⟨_,_,_⟩,_,h⟩ := Certified.cert_except_bind_ok h
  dsimp only at h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  exact hp.trans (congrArg Except.ok hc.symm)

#assert_axioms relative_pcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms original_pcs [propext, Classical.choice, Quot.sound] native []
end Flow.PcsSim

end

end Midfall.CheckedGenerator.Coverage
