import Midfall.Compiler.Coverage.Vm.PermissionInline

/-! A uniform input-independent permission budget follows from the native cap on quotient program bytes. -/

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
open Vm.Execution (usePow program vkBase)

variable {xs : Vars} {heap : Heap} {body : Vm.Execution.Block}

theorem Materialized.permissions_bounded (h : Materialized gi b cs out)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (ht : gi.flags.trace = false)
    (he : gi.flags.externalQuotient = false)
    (hc : Interpret.Constants out.out.plan (constTableOf out.out.model))
    (hb : bindings gi.vk gi.E.delta out.out.plan = some B)
    (ho : Direct.Structured.compile gi.vk B.input = .ok O)
    (hs : Saved (Permission.copied out.out.plan) heap)
    (hr : Permissions.get xs "r" = some (.number Vm.Execution.modulus))
    (hp : Decider.powerCheck (.qvm out) body = true) :
    Runs (Permission.image out.out.plan) boundary [hoist evm body] xs heap
      (program out) (Same xs) 1600000 := by
  have full := h
  obtain ⟨w,parts,u,pcs,z,jobs,h,_,_,hd,_,hu⟩ := h
  obtain ⟨_,hg,_⟩ := hu.system
  have hv := (full.certificate hi ht hd.selected.quotient hb ho).2 he
  have hw := hd.storage hi h hb
  have ha := Interpret.actual hw (region h hd.selected) (usePow out)
  obtain ⟨_,ws,_,_,_,safe,_,hx⟩ := Executed.run hd hi h hb ho ha hc (view out)
  rw [← Interpret.actual_body hc hv hg.columns] at hx
  have run := hx _ (Nat.le_refl (z.program.len + 1024))
  rw [Interpret.real] at run
  have low : boundary ≤ vkBase out.out.plan := by
    rw [vkBase,(origin hd.result).addresses.vk,Flow.pn_offset]
    exact Flow.PcsProof.header_start _
  have bound : z.program.len ≤ 197122 := hd.selected.len ▸ h.bounds.bytes
  intro n hn
  obtain ⟨_,f⟩ := Permission.execute (key := Permission.image out.out.plan)
    run (Permission.guard safe low)
  obtain ⟨ys,k,hk,_,t⟩ := f ⟨Permission.ready hw low _ _,hr,Permission.Available.top hp,hs,.nil⟩
    (n := n) (by omega)
  cases t
  exact .inr ⟨xs,k,hk,rfl⟩

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.Materialized.permissions_bounded [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
