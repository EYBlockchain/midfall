import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Invariant
import Midfall.Compiler.Coverage.Vm.Scratch
import Midfall.Compiler.Coverage.Pcs.Sizing

/-! Concrete placement of the symbolic VM candidate. The remaining shared allocation checks see the actual key, proof offsets, PCS scratch and VM sizes. -/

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

def metadata (s : Streams) := s.metadata.setNumPointSets (Pcs.needed s)
def offset (s : Streams) (n : Nat) := WirePlan.top s n (Pcs.needed s)
def start (s : Streams) (n : Nat) := Layout.atOffset (offset s n)
def actual (s : Streams) (n : Nat) (x : Halo2VerifyingKey) := Layout.raw s n x (offset s n)
def proofAt (s : Streams) :=
  WirePlan.offsets s abiVerifyProofProofCptr (metadata s).numEvals (Pcs.needed s)
def config (w : Arithmetic.Candidate) (t u : Nat) (pcs : PcsMemoryRequirements) :=
  {verifierMemoryLayoutConfigDefault with
    quotientStateWords := quotientStateWords w.plan.selectorFold
    quotientStackWords := quotientStackWordsForBuild w.build u
    accMsmTerms := t
    pcs := pcs}
def placed (s : Streams) (n : Nat) (w : Arithmetic.Candidate) (t u : Nat)
    (pcs : PcsMemoryRequirements) :=
  Spill.adjust (Layout.allocated s n (Pcs.needed s) w.key (offset s n) (config w t u pcs))

structure Before (s : Streams) (n : Nat) (w : Arithmetic.Candidate)
    (enc : Option Midfall.Generator.AccumulatorEncoding) (t : Nat) : Prop where
  terms : accMsmTerms enc n = .ok t
  memory : ∀ u ≤ 320, ∀ pcs, Pcs.Limited pcs → (placed s n w t u pcs).validate = .ok ()
  coverage : ∀ u ≤ 320, ∀ pcs, Pcs.Limited pcs →
    validateAbsorbedG1PrecompileCoverage (metadata s) (actual s n w.key) (placed s n w t u pcs)
      (proofAt s) = .ok (.ok ())

theorem state_bound (h : Limits w) (t u : Nat) (pcs : PcsMemoryRequirements) :
    (config w t u pcs).quotientStateWords ≤ 836 := by
  have hp := h.power
  change quotientStateWords w.plan.selectorFold ≤ 836
  rw [quotientStateWords,quotientFixedStateWords,selectorPowerWords]
  split <;> omega

theorem stack_bound (h : Limits w) (hu : u ≤ 320) (t : Nat) (pcs : PcsMemoryRequirements) :
    (config w t u pcs).quotientStackWords ≤ 320 :=
  max_le (h.stack.trans (by decide)) hu

theorem keys (hi : Initial i.vk i.numInstances b cs)
    (h : Prepared i δ (schedule i.vk b cs) parts w) :
    w.key.fixedComms.length = (schedule i.vk b cs).fixed ∧
    w.key.permutationComms.length = (schedule i.vk b cs).columns.length := by
  rw [h.key_ok.1.fixed_length,h.key_ok.1.perm_length,
      hi.key.domain.wf.fixedCommitmentsMatch,hi.key.domain.wf.permutationCommitmentsMatch]
  exact ⟨rfl,Array.length_toList.symm⟩

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.state_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.stack_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.keys [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

