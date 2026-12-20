import Midfall.Compiler.Coverage.VkAdvertised
import Midfall.Compiler.Coverage.Metadata

/-! The advertised accumulator suffix is exactly twelve words. At ordinary public sizes the generator’s saturating check and both release-mode usize operations agree on zero trailing fixed scalars. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Artifact

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {gi : DeciderRequest.Model} {fp : H256}
  {r₀ : Release.Pinned.Request} {target : Codegen.Target}
  {r₁ : DeciderRequest.Input} {mode : Decider.Target}
  {n k b u t : Nat} {cs : Array Nat} {s : Streams} {l : Vm.Plan}
  {cfg : VerifierMemoryLayoutConfig} {x : Halo2VerifyingKey} {p : Ptr}
  {i : Vk.Inputs} {m : VerifierMemoryLayout} {a : ConstraintSystemMeta} {d : Data}
  {qs : QuotientComputationBlocks} {flags : RenderFlags} {arg : ArtifactBuildInputs}
  {ev : QuotientExternal}

structure Settings (gi : DeciderRequest.Model) : Prop where
  pin : gi.flags.expectedQuotient.isSome = gi.flags.externalQuotient
  tail : ∀ e, gi.cfg.accumulator = some e → e.fixedScalarCount gi.cfg.numInstances = .ok 0

set_option maxRecDepth 4096 in
theorem fixed_empty (hn : n + 12 < 2^31) :
    (Generator.AccumulatorEncoding.new n 7 56).fixedScalarCount (n + 12) = .ok 0 := by
  let e := Generator.AccumulatorEncoding.new n 7 56
  have hp : e.fixedPayloadWords = .ok 12 := by rfl'
  have hu : n + 12 < 2^64 := by omega
  have hb : usizeSaturatingAdd e.offset 12 = n + 12 := by
    change usizeSaturatingAdd n 12 = _
    rw [usizeSaturatingAdd,usizeMax,ite_eq_right (by omega)]
  have hv : e.validateForNumInstances (n + 12) = .ok () := by
    have hc : (decide (e.numLimbs ≠ Generator.AccumulatorEncoding.supportedNumLimbs) ||
        decide (e.numLimbBits ≠ Generator.AccumulatorEncoding.supportedNumLimbBits)) = false := rfl
    simp only [Generator.AccumulatorEncoding.validateForNumInstances,hc,Bool.false_eq_true,
      ite_false,hp,bind,Except.bind,hb,gt_iff_lt,lt_self_iff_false]
    rfl
  have hs : usizeSub (n + 12) (usizeAdd e.offset 12) = 0 := by
    change usizeSub (n+12) (usizeAdd n 12) = _
    rw [usizeSub,usizeAdd,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hu,Nat.add_sub_of_le hu.le,
      Nat.mod_self]
  change e.fixedScalarCount _ = _
  simp only [Generator.AccumulatorEncoding.fixedScalarCount,hv,hp,bind,Except.bind,hs]
  rfl

theorem base (r : Release.Pinned.Request) : Settings r.input :=
  ⟨rfl,fun _ h => by cases h⟩

theorem wide (h : Advertised mode r₁) (hd : r₁.Denotes mode gi) : Settings gi := by
  obtain ⟨_,hc,hf⟩ := hd.fields
  constructor
  · rw [hf]; rfl
  · intro e he
    rw [hc] at he ⊢
    have hs := h.carried
    unfold Suffix at hs
    change (r₁.accOffset.map fun j => Generator.AccumulatorEncoding.new j 7 56) = _ at he
    change e.fixedScalarCount r₁.instances = _
    cases ho : r₁.accOffset with
    | none => rw [ho] at he; contradiction
    | some j =>
      rw [ho] at he hs
      cases he
      change j + 12 = r₁.instances at hs
      rw [← hs]
      exact fixed_empty (hs.trans_lt h.circuit.instances)

theorem Settings.terms (h : Settings gi) :
    accMsmTerms gi.cfg.accumulator gi.cfg.numInstances =
      .ok (if gi.cfg.accumulator.isSome then 1 else 0) := by
  cases he : gi.cfg.accumulator with
  | none => rfl
  | some e => rw [accMsmTerms,h.tail e he]; rfl

theorem Settings.bases (h : Settings gi) (p : Ptr) (x : Halo2VerifyingKey) (fp : H256) :
    accFixedBasesOf (artifactInputsOf gi fp) p x = .ok [] := by
  rw [accFixedBasesOf]
  dsimp only [artifactInputsOf]
  cases he : gi.cfg.accumulator with
  | none => rfl
  | some e => dsimp only; erw [h.tail e he]; rfl

end Artifact

end Qvm

#assert_axioms Qvm.Artifact.fixed_empty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.wide [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.Settings.terms [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.Settings.bases [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

