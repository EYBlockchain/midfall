import Midfall.Compiler.Coverage.VkTable

/-! The sizing pass and the materialized pass compute the same candidate. This uses equality of layout inputs and the concrete planner callbacks, without any assumption that candidates at different sizes agree. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkFinalG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkFinalG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


variable {P : Type} {env : VkBuildEnv P} {i : Inputs} {n : Counts} {b : VkQuotientBuild}

structure Standard (env : VkBuildEnv P) : Prop where
  memory : env.newVerifierMemoryLayout = VerifierMemoryLayout.new
  program : ∀ m d, env.compactQuotientProgramFor m d =
    (env.quotientProgramPlan m d >>= env.buildQuotientProgramItems)

theorem standard (field : QuotientEvaluator.FieldCtx (Fr r)) (cs : ConstraintSystem (Fr r)) :
    Standard (vkBuildEnvOf field cs) := ⟨rfl,fun _ _ => rfl⟩

def attempt (env : VkBuildEnv P) (i : Inputs) (n : Counts) : Except Fault VkQuotientBuild := do
  let (_,m,d,_) ← metaDataForStableStaticLayoutInputs Features.solidity env i (zeroed i n)
  env.compactQuotientProgramFor m d

theorem attempted {b : VkQuotientBuild} (h : attempt env i n = .ok b) :
    ∃ p m d l, metaDataForStableStaticLayoutInputs Features.solidity env i (zeroed i n) =
      .ok (p,m,d,l) ∧ env.compactQuotientProgramFor m d = .ok b := by
  unfold attempt at h
  cases he : metaDataForStableStaticLayoutInputs Features.solidity env i (zeroed i n) with
  | error _ => rw [he] at h; cases h
  | ok x =>
    obtain ⟨p,m,d,l⟩ := x
    rw [he] at h
    exact ⟨p,m,d,l,rfl,h⟩

theorem replay (s : Standard env) (h : attempt env i n = .ok b) :
    ∃ p m d l pl, metaDataForStableStaticLayoutInputs Features.solidity env i (zeroed i n) =
      .ok (p,m,d,l) ∧ env.quotientProgramPlan m d = .ok pl ∧
      env.buildQuotientProgramItems pl = .ok b := by
  obtain ⟨p,m,d,l,hm,hb⟩ := attempted h
  rw [s.program] at hb
  cases he : env.quotientProgramPlan m d with
  | error _ => rw [he] at hb; cases hb
  | ok pl =>
    rw [he] at hb
    exact ⟨p,m,d,l,pl,hm,he,hb⟩

theorem qvm_replay (s : Standard env) (h : attempt env i n = .ok b) (fit : needed b ≤ n) :
    ∃ p m d l pl, metaDataForStableStaticLayoutInputs Features.solidity env i (qvm i n b) =
      .ok (p,m,d,l) ∧ env.quotientProgramPlan m d = .ok pl ∧
      env.buildQuotientProgramItems pl = .ok b := by
  simp only [← (zeroed_equal_qvm i fit).stable s.memory]
  exact replay s h

theorem materialize (s : Standard env) (h : attempt env i n = .ok b) (fit : needed b ≤ n) :
    generateVkFillAndFinal Features.solidity env i (ready i n b) (checked n b) =
      .ok (qvm i n b) := by
  obtain ⟨p,m,d,l,pl,hm,hp,hb⟩ := replay s h
  rw [(zeroed_equal_written i fit).stable s.memory] at hm
  have hv := (qvm_sections i fit).validate
  have hw := written_ok i fit
  unfold generateVkFillAndFinal
  simp only [ready,checked]
  rw [← bind_assoc,hw]
  simp only [bind,Except.bind,hm,hp,hb,beq_self_eq_true]
  erw [hv]
  rfl

theorem finalize (s : Standard env) (h : attempt env i n = .ok b) (fit : needed b ≤ n) :
    generateVkFinalize Features.solidity env i 31 (ready i n b) = .ok (qvm i n b) := by
  rw [generateVkFinalize,checked_ok fit]
  exact materialize s h fit


end Vk

#assert_axioms Vk.standard [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.attempted [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.replay [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.qvm_replay [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.materialize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.finalize [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

