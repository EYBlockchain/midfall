import Midfall.Compiler.Coverage.Flow.PcsSimReceipt

/-! The memory allocator preserves the exact PCS reservation selected by the Direct planner. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 250000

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

def Sized (l : Vm.Plan) : Prop :=
  memoryRequirements l.meta_ l.data = .ok l.memory.pcs

theorem layout_pcs
    (h : memoryLayoutFor (envOf (frFieldCtx δ) c) m n vk vp cfg = .ok mem) :
    mem.pcs = cfg.pcs := by
  unfold memoryLayoutFor at h
  obtain ⟨_,_,h⟩ := Certified.cert_except_bind_ok h
  exact congrArg VerifierMemoryLayout.pcs (Except.ok.inj h).symm

theorem direct_pcs (ok : Direct.plan δ c gc m vk gs typed = .ok (l,db)) : Sized l := by
  unfold Direct.plan at ok
  obtain ⟨⟨vp,meta_,dat,_⟩,_,ok⟩ := Runs.bind.mp ok
  obtain ⟨_,_,ok⟩ := Runs.bind.mp ok
  obtain ⟨_,_,ok⟩ := Runs.bind.mp ok
  obtain ⟨pcs,hp,ok⟩ := Runs.bind.mp ok
  obtain ⟨_,_,ok⟩ := Runs.bind.mp ok
  obtain ⟨mem,hm,ok⟩ := Runs.bind.mp ok
  have hc : mem.pcs = pcs := layout_pcs hm
  cases ho : vk.quotientConstOffsetWords with
  | none => simp only [ho] at ok; contradiction
  | some off =>
    simp only [ho] at ok
    obtain ⟨_,_,ok⟩ := Runs.bind.mp ok
    obtain ⟨_,_,ok⟩ := Runs.bind.mp ok
    obtain ⟨_,_,ok⟩ := Runs.bind.mp ok
    split at ok
    · cases ok
      exact hp.trans (congrArg Except.ok hc.symm)
    · contradiction
    · contradiction

#assert_axioms layout_pcs [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_pcs [propext, Classical.choice, Quot.sound] native []
end Flow.PcsSim

end

end Midfall.CheckedGenerator.Coverage
