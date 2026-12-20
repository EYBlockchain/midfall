import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Planning

/-! Composition for the checked QVM generator. The two remaining shared facts are allocator correctness and generation of the PCS computations. Neither postulates any VM output, source text, or checker result. -/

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

abbrev basis (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat) :=
  buildInputsOf gi (schedule gi.vk b cs).metadata

def terms (gi : DeciderRequest.Model) : Nat := if gi.cfg.accumulator.isSome then 1 else 0

abbrev CandidateFor (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat)
    (w : Arithmetic.Candidate) (parts : QuotientIdentityParts) :=
  Prepared (basis gi b cs) gi.E.delta (schedule gi.vk b cs) parts w

abbrev Done (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat) (w : Arithmetic.Candidate)
    (u : Nat) (pcs : PcsMemoryRequirements) (z : PlannedQuotient) (l : Vm.Plan) :=
  Executed gi.vk (schedule gi.vk b cs) gi.cfg.numInstances w (terms gi) u pcs z l

def Allocator (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat) : Prop :=
  ∀ w parts, CandidateFor gi b cs w parts →
    Before (schedule gi.vk b cs) gi.cfg.numInstances w gi.cfg.accumulator (terms gi)

def Computations (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat) : Prop :=
  ∀ w parts u pcs z l, CandidateFor gi b cs w parts → Done gi b cs w u pcs z l →
    ∃ jobs, computations l.meta_ l.data l.memory Features.solidity.truncatedChallenges
      gi.flags.trace = .ok jobs

def Materialized (gi : DeciderRequest.Model) (b : Nat) (cs : Array Nat) (out : CertOut) : Prop :=
  ∃ w parts u pcs z jobs, CandidateFor gi b cs w parts ∧
    Before (schedule gi.vk b cs) gi.cfg.numInstances w gi.cfg.accumulator (terms gi) ∧
    Arithmetic.newRel w Features.solidity (frFieldCtx gi.E.delta) gi.vk.cs
      (schedule gi.vk b cs).metadata gi.cfg.numInstances gi.cfg.accumulator w.key =
      .ok out.out.plan ∧
    Done gi b cs w u pcs z out.out.plan ∧
    computations out.out.plan.meta_ out.out.plan.data out.out.plan.memory
      Features.solidity.truncatedChallenges gi.flags.trace = .ok jobs ∧
    Produced gi (Vk.fingerprint (basis gi b cs)) out.out.plan jobs out

theorem overall (hi : Initial gi.vk gi.cfg.numInstances b cs) (hs : Artifact.Settings gi)
    (hb : Allocator gi b cs) (hc : Computations gi b cs)
    (hg : ∀ w parts, CandidateFor gi b cs w parts →
      Arithmetic.generate (P := pairingC) gi = core gi (schedule gi.vk b cs).metadata w
        (Vk.fingerprint (basis gi b cs))) :
    ∃ out, Arithmetic.generate (P := pairingC) gi = .ok out ∧ Materialized gi b cs out := by
  obtain ⟨parts,w,h⟩ := prepare_all (i := basis gi b cs) hi rfl gi.E.delta
  have hr := hb w parts h
  obtain ⟨l,u,pcs,z,hl,he⟩ := plan_all hi h hr
  obtain ⟨jobs,hj⟩ := hc w parts u pcs z l h he
  obtain ⟨out,ho⟩ := Executed.generate he hi h hs hj (Vk.fingerprint (basis gi b cs))
  refine ⟨out,(hg w parts h).trans (ho.core_ok hl),w,parts,u,pcs,z,jobs,h,hr,?_⟩
  rw [ho.plan]
  exact ⟨hl,he,hj,ho⟩

theorem base_all (h : BaseAdvertised target r₀) (hi : Initial r₀.key r₀.instances b cs)
    (hb : Allocator r₀.input b cs) (hc : Computations r₀.input b cs) :
    ∃ out, Arithmetic.generate (P := pairingC) r₀.input = .ok out ∧
      Materialized r₀.input b cs out :=
  overall hi (Artifact.base r₀) hb hc fun _ _ hp => base_generated h hi hp

theorem wide_all (h : Advertised mode r₁) (hd : r₁.Denotes mode gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (hb : Allocator gi b cs) (hc : Computations gi b cs) :
    ∃ out, Arithmetic.generate (P := pairingC) gi = .ok out ∧ Materialized gi b cs out :=
  overall hi (Artifact.wide h hd) hb hc fun _ _ hp => wide_generated h hd hi hp

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.overall [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.base_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.wide_all [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
