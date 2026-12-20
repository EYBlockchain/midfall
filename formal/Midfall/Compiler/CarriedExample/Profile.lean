import Midfall.Compiler.CarriedExample.Input
import Midfall.Compiler.CompactDirect.Certificate
import Midfall.Compiler.CarriedExample.Sort

/-! Admission of this test vector and the actual arithmetic payloads
selected by the two generators. The full post-generation validations
are executed by the replay script. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.CarriedExample

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance profileG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance profileG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.Generator.PlanNew Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientBlocks Midfall.Generator.QuotientFold

theorem admit (t : Decider.Target) (hp : Decider.placement (input t).flags = true) :
    Decider.admitInput (input t) t = true := by
  have shape : profileCheck (Decider.core (input .qvm)) = true := by
    unfold profileCheck
    rw [Bool.and_eq_true]
    refine ⟨by decide +kernel,List.all_eq_true.mpr ?_⟩
    exact fun Q _ => Backend.points (input .qvm) Q
  unfold Decider.admitInput Decider.accepted
  have m : t.matches (input t).flags := ⟨rfl,rfl⟩
  have h : profileCheck (Decider.core (input t)) = true := shape
  rw [h,hp,decide_eq_true m]
  change (true && Decider.metadata (input .qvm) && true &&
    ((input .qvm).cfg.accumulator.isNone || Decider.encoding (input .qvm).cfg.accumulator
      (input .qvm).cfg.numInstances) && true &&
    decide ((input .qvm).srs.gLagrange.length = (input .qvm).vk.domain.n) &&
    match rawMetaOf (input .qvm) with
    | some raw => metaCountsBoundB raw
    | none => false) = true
  decide +kernel

theorem admissible :
    Decider.admitInput (input .qvm) .qvm = true ∧
    Decider.admitInput (input .direct) .direct = true ∧
    Decider.admitInput (input compact) compact = true ∧
    ∀ p : Evaluator.Pin, 0 < p.1 → p.1 < 2^64 → p.2 ≠ 0 →
      Decider.admitInput (input (.external p)) (.external p) = true := by
  refine ⟨admit _ rfl,admit _ rfl,admit _ rfl,?_⟩
  rintro ⟨n,h⟩ h₀ h₁ h₂
  exact admit _ (decide_eq_true (show 0 < n ∧ n < 2^64 ∧ h ≠ 0 from ⟨h₀,h₁,h₂⟩))

#assert_axioms admit [propext, Classical.choice, Quot.sound] native []
#assert_axioms admissible [propext, Classical.choice, Quot.sound] native []

def dEval : {z : Except Fault Direct.Product // Direct.generate (input compact) = z} :=
  ⟨_,by
    delta Direct.generate Direct.plan Direct.record QuotientFold.check orderedGroupByKey
      Direct.layoutOf envOf compactQuotientProgramFor quotientProgramPlan nativeGateIndices
      defaultNativeGateByteBudget quotientIdentityParts sortedNats
    rw [Sort.replacement]⟩

def count (d : Direct.Product) : Option Nat :=
  (CompactDirect.generate d.build {compact := true}
    (Optimized.Emit.argumentDecl d.build [])).map CompactDirect.Generated.convolutions

def countEval : {f : Direct.Product → Option Nat // count = f} :=
  ⟨_,by
    delta count CompactDirect.generate CompactDirect.gate CompactDirect.lower
      CompactDirect.lower._f CompactDirect.prepare CompactDirect.patterns
      CompactDirect.candidates CompactDirect.collect CompactDirect.collect._f
      CompactDirect.pieces CompactDirect.recognize CompactDirect.ordered
    rw [Sort.replacement]⟩

theorem sameCount (d : Direct.Product) (args : Vm.Execution.Stmt) :
    (CompactDirect.generate d.build {compact := true} args).map
      CompactDirect.Generated.convolutions = count d := by
  unfold count CompactDirect.generate
  simp only [Option.bind_eq_bind,Option.map_bind,Function.comp_def,Option.pure_def,Option.map_some]

set_option maxRecDepth 16384 in
theorem compactGenerated :
    ∃ d, Direct.generate (input compact) = .ok d ∧
      ∀ cs fs, ∃ g : CompactDirect.Generated,
        CompactDirect.generate d.build {compact := true}
          (Optimized.Emit.argumentDecl d.build (Direct.Structured.closedFamilies cs fs)) = some g ∧
        g.convolutions = 1 ∧
        Optimized.Emit.translate d.build cs fs {compact := true} = some ⟨g.body,g.stats⟩ := by
  have h : ((Direct.generate (input compact)).toOption.bind count) = some 1 := by
    rw [dEval.property,countEval.property]
    decide +kernel
  obtain ⟨d,hg,hp⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨d,Opening.option_ok hg,?_⟩
  intro cs fs
  obtain ⟨g,hg,hn⟩ := Option.map_eq_some_iff.mp
    ((sameCount d (Optimized.Emit.argumentDecl d.build
      (Direct.Structured.closedFamilies cs fs))).trans hp)
  exact ⟨g,hg,hn,CompactDirect.selected rfl hg (by omega)⟩

#assert_axioms sameCount [propext, Classical.choice, Quot.sound] native []
#assert_axioms compactGenerated [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.CarriedExample

