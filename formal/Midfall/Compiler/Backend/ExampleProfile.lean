import Midfall.Compiler.Backend.Example
import Midfall.Compiler.Public.Profile

/-!
The small example witnesses the public input requirements together
with both backend interfaces. Proofs here use the actual generation
results and their projections. Evaluating the completed post-generation
checks is covered separately by `Example.test`.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example


theorem coherent : Release.Coherent input := by
  obtain ⟨o,h⟩ := generated.1
  obtain ⟨raw,_,hr,hv,hf,_⟩ := generate_spec h
  obtain ⟨v,hk⟩ := generateVk_base hv
  exact (show Release.Base input o from ⟨raw,v,hr,hk,hf⟩).coherent

theorem profile : Release.InputOK input := by
  have h := admissible
  simp only [Release.admissible, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hs,hm⟩,hn⟩,hr⟩ := h
  simp only [metadataCheck, Bool.and_eq_true, decide_eq_true_eq] at hm
  have shape := (profileCheck_iff _).mp hs
  have size := shape.wf.domainConsistent.1
  refine ⟨shape, coherent, hn, ?_, by decide +kernel, by decide +kernel, size,
    by decide +kernel, by decide +kernel, ?_, hm.1.1, hm.1.2, hm.2⟩
  · split at hr
    · rename_i raw he
      exact ⟨raw,he,metaCountsBound_of_b hr⟩
    · cases hr
  · rw [size]
    exact (rootCheck_iff _ _).mp (by decide +kernel)

theorem witness :
    Release.InputOK input ∧ Constructor.Aligned input ∧ Constructor.Honest input product ∧
    LoweringV3.G1CodecLawsV3 input.E.g1 ∧ gas.Functional ∧
    (∃ o, Generates input o) ∧ (∃ o, Direct.generate input = .ok o) :=
  ⟨profile, aligned input, holds, codec, functional, generated⟩

#assert_axioms coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms profile [propext, Classical.choice, Quot.sound] native []
#assert_axioms witness [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
