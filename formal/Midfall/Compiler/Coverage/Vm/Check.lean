import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Overall
import Midfall.Compiler.ArithmeticEvidence

/-! The executable checks for arithmetic compilation. The stack inequality holds for all packet sequences, independently of the advertised height bound. -/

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


theorem stack_emit (e : QuotientExpr) (base : Nat) :
    stack e ≤ (emit base e).length := by
  induction e generalizing base with
  | const _ | mem _ => exact Nat.le_refl 1
  | neg e ih =>
    rw [stack,Arithmetic.emit,List.length_append]; exact (ih base).trans (Nat.le_add_right ..)
  | add a b ih jh | mul a b ih jh =>
    have ha := ih base
    have hb := jh (base + (values a).length)
    simp only [stack,Arithmetic.emit,List.length_append,List.length_cons,List.length_nil]
    omega

theorem peak_packet (sf : SelectorFoldPlan) (base : Nat) (p : QuotientProgramItem) :
    peak p ≤ (packet sf base p).length := by
  cases p with
  | identity i =>
    rw [peak,packet,List.length_append]
    exact (stack_emit ..).trans (Nat.le_add_right ..)
  | _ => exact Nat.zero_le _

theorem max_program (sf : SelectorFoldPlan) (base top : Nat) (ps : List QuotientProgramItem) :
    ps.foldl (fun n p => max n (peak p)) top ≤ top + (program sf base ps).length := by
  induction ps generalizing base top with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    rw [List.foldl_cons,program,List.length_append]
    refine (ih (base + (constants p).length) _).trans ?_
    have := peak_packet sf base p
    omega

theorem length_ops (ops : List Arithmetic.Op) :
    ops.length ≤ (ops.flatMap Arithmetic.Op.bytes).length := by
  induction ops with
  | nil => exact Nat.le_refl _
  | cons op ops ih =>
    rw [List.length_cons,List.flatMap_cons,List.length_append,Arithmetic.Op.bytes,List.length_cons]
    omega

theorem stack_bytes (q : QuotientProgramPlan) :
    (build q).maxStack ≤ (build q).bytes.size := by
  simp only [build,size]
  have hm := max_program q.selectorFold 0 0 q.items
  rw [Nat.zero_add] at hm
  exact hm.trans (length_ops _)

theorem Materialized.check (h : Materialized gi b cs out)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (hc : gi.cfg.numCommittedInstances = 1)
    (hs : checkShared (P := pairingC) gi out = true) :
    Arithmetic.check (P := pairingC) gi out = true := by
  obtain ⟨w,parts,u,pcs,z,jobs,h,_,_,he,_,_⟩ := h
  obtain ⟨a,ha,hc⟩ := hi.key.raw (gi := gi) hc
  simp only [Arithmetic.check,Bool.and_eq_true]
  refine ⟨⟨⟨hs,?_⟩,?_⟩,?_⟩
  · simp only [Arithmetic.counts,Bool.and_eq_true,decide_eq_true_eq]
    rw [he.selected.key]
    erw [ha]
    exact ⟨⟨h.small hi.key,hi.key.instances.trans (by decide)⟩,hc⟩
  · rw [stackCheck,quotientBuildOf,he.selected.quotient,Option.map_some,he.selected.build,h.build]
    exact decide_eq_true (stack_bytes _)
  · rw [← he.relative]; exact he.validated

theorem Materialized.checked (h : Materialized gi b cs out)
    (hi : Initial gi.vk gi.cfg.numInstances b cs) (hc : gi.cfg.numCommittedInstances = 1)
    (hs : checkShared (P := pairingC) gi out = true)
    (hg : Arithmetic.generate (P := pairingC) gi = .ok out) :
    Arithmetic.checked (P := pairingC) gi = some out := by
  apply Option.filter_eq_some_iff.mpr
  exact ⟨congrArg Except.toOption hg,h.check hi hc hs⟩

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.stack_emit [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.peak_packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.max_program [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.length_ops [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.stack_bytes [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Materialized.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.Materialized.checked [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

