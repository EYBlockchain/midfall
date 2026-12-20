import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Before

/-! The reserved and finalized memories agree on the key and evaluation arrays. PCS spill only changes later scratch regions. -/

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

theorem reserve (hi : Initial i.vk i.numInstances b cs)
    (h : Prepared i δ (schedule i.vk b cs) parts w) :
    let s := schedule i.vk b cs
    metaDataForStableStaticLayout Features.solidity (envOf (frFieldCtx δ) i.vk.cs)
      s.metadata i.numInstances w.key = .ok (Layout.finished s i.numInstances (Pcs.needed s) w.key)
      ∧ Pcs.needed s ≤ 2000 := by
  obtain ⟨hf,hp⟩ := keys hi h
  exact Pcs.reservation hi rfl hf hp

theorem sized (hi : Initial i.vk i.numInstances b cs)
    (h : Prepared i δ (schedule i.vk b cs) parts w) :
    let s := schedule i.vk b cs
    ∃ pcs, memoryRequirements (metadata s) (actual s i.numInstances w.key) = .ok pcs ∧
      Pcs.Limited pcs := by
  let s := schedule i.vk b cs
  obtain ⟨hf,hp⟩ := keys hi h
  have ha : Pcs.Available s (actual s i.numInstances w.key) :=
    (Pcs.form hi).available hf hp i.numInstances 0 (offset s i.numInstances)
      verifierMemoryLayoutConfigDefault
  obtain ⟨z,bs,hz⟩ := Pcs.sizing hi ha rfl
  exact ⟨_,hz.memory⟩

theorem offsets (s : Streams) :
    ProofCalldataLayout.fromProtocol (metadata s).protocol abiVerifyProofProofCptr
      (metadata s).numEvals (metadata s).numPointSets = .ok (proofAt s) :=
  WirePlan.exact_offsets s _ _ _

theorem data_adjust (s : Streams) (x : Halo2VerifyingKey) (m : VerifierMemoryLayout) :
    Allocation.result s x m = Allocation.result s x (Spill.adjust m) := rfl

theorem Concrete.adjust (h : Concrete dat p m) : Concrete dat p (Spill.adjust m) :=
  ⟨h.theta,h.instance_,h.key,h.challenge,h.evals,h.first,h.last,h.blind,h.beta,h.gamma,h.x,
    h.challengeBase,h.trash,h.same,h.public_eq,h.aligned,h.located⟩

theorem StackRoom.adjust (h : StackRoom m a') : StackRoom (Spill.adjust m) a' := h

theorem data_eq (s : Streams) (n : Nat) (w : Arithmetic.Candidate) (t u : Nat)
    (pcs : PcsMemoryRequirements) :
    actual s n w.key = Allocation.result s w.key (placed s n w t u pcs) :=
  (Layout.raw_eq s n (Pcs.needed s) w.key (offset s n) (config w t u pcs)).trans (data_adjust ..)

theorem physical (s : Streams) (n : Nat) (w : Arithmetic.Candidate) (t u : Nat)
    (pcs : PcsMemoryRequirements) :
    Concrete (actual s n w.key) (start s n) (placed s n w t u pcs) := by
  have hc := concrete (p := start s n) rfl (metadata s) w.key
    (Layout.config s n (Pcs.needed s) (config w t u pcs)) s
  rw [data_eq s n w t u pcs,placed,← data_adjust]
  exact hc.adjust

theorem room (s : Streams) (n : Nat) (w : Arithmetic.Candidate) (t u : Nat)
    (pcs : PcsMemoryRequirements) : StackRoom (placed s n w t u pcs) w.build :=
  StackRoom.adjust <| stack_room (metadata s) w.key (start s n)
    (Layout.config s n (Pcs.needed s) (config w t u pcs)) (le_max_left ..)

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.reserve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.sized [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.offsets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.data_adjust [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Concrete.adjust [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.StackRoom.adjust [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.data_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.physical [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.room [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

