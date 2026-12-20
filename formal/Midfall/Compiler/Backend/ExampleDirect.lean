import Midfall.Compiler.Backend.ExampleModes
import Midfall.Compiler.Backend.DirectEvaluation

/-!
A kernel witness for the first source stage. Both renderings have
valid key layouts. The entire generated Direct block parses to exactly
the statements required by its static certificate.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM
open Solidity

local instance blockModuleG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance blockModuleG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Example


private def keyLayout (gi : Input) (o : CertOut) : Bool :=
  decide (KeyLayout (renderOf gi o).pv o.out.model gi.cfg.numInstances)

noncomputable def stage (gi : Input) : Bool :=
  match Midfall.Generator.Certified.generate gi, Direct.generate gi with
  | .ok q,.ok d =>
    keyLayout gi q && keyLayout gi d.result && (Text.direct d.build).val.isSome
  | _,_ => false

set_option maxRecDepth 8192 in
theorem stage_ok : stage input = true := by
  rw [← input_eq]
  decide +kernel

theorem parse_ok {q : CertOut} {d : Direct.Product}
    (hq : Generates input q) (hd : Direct.generate input = .ok d) :
    KeyLayout (renderOf input q).pv q.out.model input.cfg.numInstances ∧
    KeyLayout (renderOf input d.result).pv d.result.out.model input.cfg.numInstances ∧
    ∃ fs, Direct.parse d.build = some fs := by
  have h := stage_ok
  unfold Generates at hq
  simp only [stage,hq,hd,keyLayout,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [(Text.direct d.build).property, ← Option.isSome_iff_exists]
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem direct_witness :
    ∃ d fs, Direct.compile input = some d ∧ Direct.parse d.build = some fs ∧
      Source.block (Direct.familiesText d.build) = some fs ∧
      Source.block (Direct.blockText d.build) = some (Direct.terms d.build fs) ∧
      (∀ fuel, Solidity.build fuel input .direct = some (.direct d fs)) := by
  obtain ⟨⟨q,hq⟩,⟨d,hd⟩⟩ := generated
  have hc := (checked_outputs hq hd).direct
  obtain ⟨_,_,fs,hf⟩ := parse_ok hq hd
  have hp := Direct.parse_ok hf
  refine ⟨d,fs,hc,hf,hp.1,hp.2,fun fuel => ?_⟩
  simp only [Solidity.build,hc,hf,Option.bind_eq_bind,Option.bind_some]
  rfl

#assert_axioms stage_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms parse_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms direct_witness [propext, Classical.choice, Quot.sound] native []

end Example
end Midfall.CheckedGenerator.Backend
