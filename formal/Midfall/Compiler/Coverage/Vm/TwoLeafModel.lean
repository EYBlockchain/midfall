import Midfall.Compiler.Coverage.Vm.TwoLeafSetup

/-! One public-point input for all four F2 targets, carrying 16 public words and a 12-word accumulator suffix. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

noncomputable def input : DeciderRequest.Input :=
  ⟨key,16,some 4,none,some (basis,publicPoint)⟩

noncomputable def model (t : Decider.Target) : DeciderRequest.Model :=
  (input.publicInput t basis publicPoint).model scaled

theorem denotes (t : Decider.Target) : input.Denotes t (model t) :=
  ⟨scaled,publicPoint_bytes,rfl⟩

theorem raw_denotes (t : Decider.Target) :
    DeciderRequest.Denotes (DeciderRequest.encode input) t (model t) :=
  ⟨_,rfl,denotes t⟩

theorem represents : Represents input := ⟨scaled,publicPoint_bytes,setup⟩

theorem suffix : Suffix input := by exact (rfl : 4 + 12 = 16)

theorem coherent_of_setup {q : DeciderRequest.Input}
    {xs : List G₁z} {s : G2fold} (h : Setup q.key xs s)
    (p : Ceremony.Point) (t : Decider.Target) :
    Release.Coherent ((q.publicInput t xs p).model s) :=
  ⟨h.sum,rfl,h.equation⟩

theorem coherent (t : Decider.Target) : Release.Coherent (model t) :=
  coherent_of_setup (q := input) setup publicPoint t

theorem public_of_setup {q : DeciderRequest.Input}
    (h : Represents q) : DeciderRequest.Positive q.frame := by
  unfold Represents at h
  cases hq : q.setup with
  | none => rw [DeciderRequest.Input.frame_test hq]; trivial
  | some a =>
    obtain ⟨xs,p⟩ := a
    rw [hq] at h
    obtain ⟨s,hp,hs⟩ := h
    rw [DeciderRequest.Input.frame_public hq .qvm,DeciderRequest.Positive]
    apply (q.publicInput .qvm xs p).attested_iff.mpr
    exact (Ceremony.Input.attested_iff
      (q := (q.publicInput .qvm xs p).ceremony)
      (s := s) hp).mpr hs.consistent

theorem attested_of_setup {q : DeciderRequest.Input}
    (h : Represents q) : DeciderRequest.Attested (DeciderRequest.encode q) :=
  ⟨q.frame,by rw [DeciderRequest.frameOf,DeciderRequest.decode_encode]; rfl,public_of_setup h⟩

theorem public_setup : DeciderRequest.Positive input.frame := public_of_setup represents

theorem attested : DeciderRequest.Attested (DeciderRequest.encode input) :=
  attested_of_setup represents

theorem committed (t : Decider.Target) :
    (model t).vk.cs.numInstanceColumns = 2 ∧ (model t).cfg.numCommittedInstances = 1 ∧
    (model t).cfg.numInstances = 16 ∧
    (model t).cfg.accumulator = some (Generator.AccumulatorEncoding.new 4 7 56) :=
  ⟨sizes.2.2.1,rfl,rfl,rfl⟩

#assert_axioms denotes [propext, Classical.choice, Quot.sound] native []
#assert_axioms raw_denotes [propext, Classical.choice, Quot.sound] native []
#assert_axioms represents [propext, Classical.choice, Quot.sound] native []
#assert_axioms suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms coherent_of_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms coherent [propext, Classical.choice, Quot.sound] native []
#assert_axioms public_of_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms attested_of_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms public_setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms attested [propext, Classical.choice, Quot.sound] native []
#assert_axioms committed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
