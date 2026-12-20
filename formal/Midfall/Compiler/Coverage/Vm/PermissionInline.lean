import Midfall.Compiler.Coverage.Vm.PermissionCheck
import Midfall.Compiler.Coverage.Vm.RuntimeCheck
import Midfall.Compiler.Coverage.Flow.PcsBounds

/-! Close inline QVM memory permissions from the generated build and its initial inputs. -/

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
  {jobs : List (List String)} {blocks : QuotientComputationBlocks} {out : CertOut}

open Direct.Structured (Bindings Output bindings)
variable {B : Bindings} {O : Output}

open Interpret (Script Contents Region Access Board Host Complete)
open Vm.Execution (Addressed Covered nativeRows)
open Midfall.Generator (partialCtxOfVerifier)
open Evaluator (compactModel)
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

open Midfall.LoweringV2 (constTableOf)
open Permissions (boundary Vars Heap)
open Syntax.Access (Saved Runs Same)
open YulSemantics.EVM (evm)
open YulSemantics (hoist)

variable {xs : Vars} {heap : Heap} {body : Vm.Execution.Block}

theorem Materialized.permissions (h : Materialized gi b cs out)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (ht : gi.flags.trace = false)
    (he : gi.flags.externalQuotient = false)
    (hc : Interpret.Constants out.out.plan (constTableOf out.out.model))
    (hb : bindings gi.vk gi.E.delta out.out.plan = some B)
    (ho : Direct.Structured.compile gi.vk B.input = .ok O)
    (hz : out.out.plan.quotient = some z)
    (hs : Saved (Permission.copied out.out.plan) heap)
    (hr : Permissions.get xs "r" = some (.number Vm.Execution.modulus))
    (hp : Decider.powerCheck (.qvm out) body = true) :
    Runs (Permission.image out.out.plan) boundary [hoist evm body] xs heap
      (Vm.Execution.program out) (Same xs) (8 * Vm.Execution.allowance 1024 out z + 128) := by
  have hc' := h.inline_ok hi ht he hc hb ho (Nat.le_refl 1024)
  obtain ⟨w,parts,u,pcs,z',jobs,h,_,_,hp',_,_⟩ := h
  have hg := hp'.storage hi h hb
  refine Permission.check hc' hg ?_ hz hs hr hp
  rw [Vm.Execution.vkBase,(origin hp'.result).addresses.vk,Flow.pn_offset]
  exact Flow.PcsProof.header_start _

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.Materialized.permissions [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
