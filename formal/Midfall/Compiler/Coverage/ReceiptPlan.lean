import Midfall.Compiler.Coverage.ReceiptEntries
import Midfall.Compiler.Coverage.Vm.Visit

/-! The successful QVM and Direct planners both provide exactly the
identity parts and column table needed by the manifest reader. This
also covers optimization and externalization, which keep the plan. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.LoweringV2
open Midfall.Generator.QuotientBlocks Midfall.Generator.QuotientFold
open Midfall.Generator.QuotientEvaluator Midfall.Generator.PlanNew

local instance manifestG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance manifestG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))


namespace Manifest

variable {δ : Fr r} {cs : ConstraintSystem (Fr r)} {l : Vm.Plan}
  {d : Data} {a raw : ConstraintSystemMeta} {vk : Halo2VerifyingKey}

private theorem qvm_columns {q : QuotientProgramPlan}
    (h : quotientProgramPlan (frFieldCtx δ) cs a d = .ok q) :
    ∃ parts, quotientIdentityParts (frFieldCtx δ) cs a d = .ok parts ∧
      q.sortedSimple = parts.sortedSimple := by
  unfold quotientProgramPlan at h
  obtain ⟨p,hp,h⟩ := Runs.bind.mp h
  obtain ⟨_,_,h⟩ := Runs.bind.mp h
  obtain ⟨_,_,h⟩ := Runs.bind.mp h
  dsimp only at h
  split at h
  · contradiction
  · cases h
    exact ⟨p,hp,rfl⟩

theorem qvm {n : Nat} {enc : Option Generator.AccumulatorEncoding}
    (h : newFromVk Features.solidity (frFieldCtx δ) cs raw n enc vk = .ok l) :
    Ready δ cs l := by
  unfold newFromVk at h
  obtain ⟨⟨vp,m,dat,pre⟩,_,h⟩ := Runs.bind.mp h
  obtain ⟨proof,_,h⟩ := Runs.bind.mp h
  obtain ⟨q,hq,h⟩ := Runs.bind.mp h
  obtain ⟨parts,hp,hc⟩ := qvm_columns hq
  obtain ⟨build,_,h⟩ := Runs.bind.mp h
  obtain ⟨native,_,h⟩ := Runs.bind.mp h
  obtain ⟨pcs,_,h⟩ := Runs.bind.mp h
  obtain ⟨acc,_,h⟩ := Runs.bind.mp h
  obtain ⟨memory,_,h⟩ := Runs.bind.mp h
  obtain ⟨op,_,h⟩ := Runs.bind.mp h
  obtain ⟨⟨prog,ptr,slots⟩,_,h⟩ := Runs.bind.mp h
  dsimp only at h
  split at h
  · obtain ⟨baseline,_,h⟩ := Runs.bind.mp h
    split at h
    · split at h
      · cases h
        exact ready (Diagnostics.parts_preserved hp) hc
      · contradiction
    · contradiction
  · contradiction
  · contradiction

theorem direct {typed : Bool} {cfg : GeneratorConfig} {gs : Direct.Gates} {b : Direct.Build}
    (h : Direct.plan δ cs cfg raw vk gs typed = .ok (l,b)) : Ready δ cs l := by
  unfold Direct.plan at h
  obtain ⟨⟨vp,m,dat,pre⟩,_,h⟩ := Runs.bind.mp h
  obtain ⟨proof,_,h⟩ := Runs.bind.mp h
  obtain ⟨scratch,_,h⟩ := Runs.bind.mp h
  obtain ⟨pcs,_,h⟩ := Runs.bind.mp h
  obtain ⟨acc,_,h⟩ := Runs.bind.mp h
  obtain ⟨mem,_,h⟩ := Runs.bind.mp h
  cases ho : vk.quotientConstOffsetWords with
  | none => simp only [ho] at h; contradiction
  | some off =>
    simp only [ho] at h
    obtain ⟨fs,_,h⟩ := Runs.bind.mp h
    obtain ⟨parts,hp,h⟩ := Runs.bind.mp h
    obtain ⟨recd,_,h⟩ := Runs.bind.mp h
    split at h
    · cases h
      exact ready_typed hp (from_typed hp).1.symm
    · contradiction
    · contradiction

variable {gi : DeciderRequest.Model} {o : CertOut}
  {fuel : Nat} {x : Release.Pinned.Request} {c : Codegen.Target}
  {job : Decider.Build} {t : Decider.Target} {art : Release.Artifact}

theorem vm_ready (h : Arithmetic.Produced gi o) :
    Ready gi.E.delta gi.vk.cs o.out.plan := by
  cases h with
  | original h =>
    obtain ⟨_,_,_,hp,rfl⟩ := pfx_plan_of_generated (generated_of h)
    exact qvm hp
  | relative h =>
    obtain ⟨_,_,_,_,_,_,_,p⟩ := h.lowering
    obtain ⟨_,hp,hc⟩ := p.parts
    exact ready_typed hp hc

theorem direct_ready {p : Direct.Product} (h : Direct.Generated gi p) :
    Ready gi.E.delta gi.vk.cs p.result.out.plan := by
  obtain ⟨typed,hg⟩ := h.built
  unfold Direct.generate at hg
  split at hg
  · contradiction
  · cases gs : Direct.compileGates gi.vk.cs gi.vk.cs.gates.toList with
    | none => simp only [gs] at hg; contradiction
    | some gates =>
      simp only [gs] at hg
      obtain ⟨raw,_,hg⟩ := Runs.bind.mp hg
      obtain ⟨vk,_,hg⟩ := Runs.bind.mp hg
      obtain ⟨fp,_,hg⟩ := Runs.bind.mp hg
      obtain ⟨⟨pl,b⟩,hplan,hg⟩ := Runs.bind.mp hg
      obtain ⟨model,_,hg⟩ := Runs.bind.mp hg
      split at hg
      · cases hg
        exact direct hplan
      · cases hg

theorem base (h : Codegen.generate fuel x.input c = some art) :
    Ready Release.Pinned.delta x.key.cs art.out.out.plan := by
  obtain ⟨ref,he,hb⟩ := Codegen.canonical h
  have p := Release.provenance he
  rw [Release.Artifact.out,← hb]
  cases hm : c.mode with
  | qvm => exact vm_ready (p.vm hm)
  | direct =>
    obtain ⟨z,fs,hz,d⟩ := p.direct hm
    rw [hz]
    exact direct_ready d

theorem widened (h : Decider.generate fuel gi t = some job) :
    Ready gi.E.delta gi.vk.cs job.out.out.plan := by
  obtain ⟨v,hb⟩ := Decider.built h
  have g := hb.engine.lowered
  suffices ∀ a, Decider.Lowered gi a → Ready gi.E.delta gi.vk.cs a.output.out.plan from
    this _ g
  intro a h
  cases h with
  | qvm hg => exact vm_ready hg
  | direct hg _ _ => exact direct_ready hg

#assert_axioms qvm [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct [propext, Classical.choice, Quot.sound] native []
#assert_axioms vm_ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms base [propext, Classical.choice, Quot.sound] native []
#assert_axioms widened [propext, Classical.choice, Quot.sound] native []

end Manifest
end Midfall.CheckedGenerator.Coverage
