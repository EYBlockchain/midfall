import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Engine
import Midfall.Compiler.Coverage.Schedule.Build

/-! Typed descriptor construction is total in both coordinate systems. The first pass checks bytecode operand widths on relative displacements. The physical pass only uses natural-valued pointers. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

namespace Check

open Midfall.Generator.QuotientValidator

variable {v : Key} {f : Vm.Frame} {rows : Gates}
  {parts : QuotientIdentityParts} {q : QuotientProgramPlan} {z : PlannedQuotient}
  {x y : Halo2VerifyingKey} {p : Ptr} {m memory : VerifierMemoryLayout} {dat : Data}
  {model : QuotientOperandModel} {a : ConstraintSystemMeta}
  {n j k b : Nat} {cs : Array Nat} {δ : FrR}
variable {i : Vk.Inputs} {a' : QuotientProgramBuild} {w : Arithmetic.Candidate}

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold
variable {proof : ProofCalldataLayout} {pcs : PcsMemoryRequirements}
  {l : Vm.Plan} {prog : QuotientProgram} {ptr : Nat} {slots : QuotientStateSlots}


variable {s : Streams} {t u : Nat} {enc : Option Midfall.Generator.AccumulatorEncoding}

variable {gi : DeciderRequest.Model} {fp : H256}
  {r₀ : Release.Pinned.Request} {target : Codegen.Target}
  {r₁ : DeciderRequest.Input} {mode : Decider.Target}
  {jobs : List (List String)} {blocks : QuotientComputationBlocks} {out : CertOut}

theorem prepare_all (hi : Initial i.vk i.numInstances b cs)
    (ha : i.meta_ = (schedule i.vk b cs).metadata) (δ : FrR) :
    ∃ parts w, Prepared i δ (schedule i.vk b cs) parts w := by
  obtain ⟨parts,hp⟩ := Schedule.total hi δ (m := Vk.Relative.virtualLayout i)
    (x := Vk.base i) (k := 0) (ready hi)
  refine ⟨parts,_,prepare hi ha ?_⟩
  rw [ha]
  exact hp

theorem physical_parts (hi : Initial v n b cs) (δ : FrR) (x : Halo2VerifyingKey) :
    let s := schedule v b cs
    ∃ out, Diagnostics.parts (frFieldCtx δ) v.cs (metadata s) (actual s n x) = .ok out := by
  let s := schedule v b cs
  have hl : Vk.Relative.Located (Layout.initial s n x (offset s n)) := Vk.Relative.layout ..
  exact Schedule.physical hi δ hl x (Pcs.needed s)

theorem plan_all (hi : Initial i.vk i.numInstances b cs)
    (h : Prepared i δ (schedule i.vk b cs) parts w)
    (hb : Before (schedule i.vk b cs) i.numInstances w enc t) :
    let s := schedule i.vk b cs
    ∃ l u pcs z, Arithmetic.newRel w Features.solidity (frFieldCtx δ) i.vk.cs s.metadata
        i.numInstances enc w.key = .ok l ∧
      Executed i.vk s i.numInstances w t u pcs z l :=
  newRel hi h hb (physical_parts hi δ w.key)

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.prepare_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.physical_parts [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.plan_all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
