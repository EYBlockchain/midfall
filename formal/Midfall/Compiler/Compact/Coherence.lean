import Midfall.Compiler.Compact.Plan

/-! Recover the actual SRS checks from either planning mode. The statement
is about the successful generated payload, never an assumed SRS check. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compact

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {a : Sums G₁}

open Solidity (Artifact Bundle Mode)
variable {art : Artifact} {b b' : Bundle} {m m' : Mode}

theorem lower_base (h : Decider.Lowered gi art) : Release.Base gi art.output := by
  cases h with
  | qvm hg =>
    cases hg with
    | original hg =>
      obtain ⟨raw,_,hr,hv,hf,_⟩ := generate_spec hg
      obtain ⟨vk,hk⟩ := generateVk_base hv
      exact ⟨raw,vk,hr,hk,hf⟩
    | relative hg =>
      obtain ⟨raw,vk,_,hr,hk,_,hf,_⟩ := hg.lowering
      exact ⟨raw,vk,hr,hk,hf⟩
  | direct hg _ _ =>
    obtain ⟨raw,hr,hv,hf⟩ := hg.key
    unfold generateVkDirect at hv
    obtain ⟨vk,hk,_⟩ := Midfall.Generator.Certified.cert_except_bind_ok hv
    exact ⟨raw,vk,hr,hk,hf⟩

theorem coherent (hp : Decider.Plan gi m b) : Release.Coherent gi :=
  (lower_base hp.lowered).coherent

theorem same_fingerprint (hp : Decider.Plan gi m b) (hp' : Decider.Plan gi m' b') :
    b.base.output.fingerprint = b'.base.output.fingerprint :=
  (lower_base hp.lowered).same_fingerprint (lower_base hp'.lowered)

theorem full_ok (h : fullPlan gi m = some b) :
    Decider.Plan gi m b ∧ Release.Coherent gi := by
  rw [full_plan_eq] at h
  have hp := Decider.planned h
  exact ⟨hp,coherent hp⟩

theorem test_ok (h : testPlan gi m = some b) :
    Decider.Plan (testInput gi) m b ∧ Release.Coherent (testInput gi) := by
  rw [test_plan_eq] at h
  exact ⟨Decider.planned h,test_coherent gi⟩

#assert_axioms lower_base [propext, Classical.choice, Quot.sound] native []
#assert_axioms coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms same_fingerprint [propext, Classical.choice, Quot.sound] native []
#assert_axioms full_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compact
