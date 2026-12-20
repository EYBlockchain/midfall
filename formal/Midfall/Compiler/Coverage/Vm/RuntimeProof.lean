import Midfall.Compiler.Coverage.Vm.RuntimeFit

/-! Obtain all callback execution bounds from the input dimensions and read the instruction stream from the checked key itself. -/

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

theorem callback_bounds (hi : Initial v n b cs)
    (hp : l.meta_.protocol = (schedule v b cs).plan)
    (hc : Counts l.meta_ parts) (hw : Writes.Suitable l B O) :
    Interpret.Families B parts O := by
  let st := schedule v b cs
  have hs : st.sets ≤ 64 := hi.key.sets
  have ht : st.identities.trash ≤ 16 := hi.dimensions.trash
  have hm : st.identities.permutation ≤ 129 := by
    simp only [Streams.identities]; split <;> omega
  have hu : st.chunks.sum ≤ st.chunks.length * 33 := by
    change cs.toList.sum ≤ cs.toList.length * 33
    simpa using List.sum_le_length_nsmul cs.toList 33 hi.bound
  have hb : st.chunks.length ≤ 16 := by
    change cs.toList.length ≤ 16
    rw [Array.length_toList,hi.length]
    exact hi.dimensions.lookups
  have hl : st.identities.lookup ≤ 560 := by rw [Trace.lookup_count]; omega
  refine ⟨⟨hw.permutation.1,?_⟩,⟨hw.lookup.1,?_⟩,⟨hw.trash.1,?_⟩,
    hc.permutation.trans hw.permutation.2.symm,hc.lookup.trans hw.lookup.2.symm,
    hc.trash.trans hw.trash.2.symm⟩
  · rw [Array.length_toList,hw.permutation.2,hp]
    exact hm.trans (by decide)
  · rw [Array.length_toList,hw.lookup.2,hp]
    exact hl
  · rw [Array.length_toList,hw.trash.2,hp]
    exact ht.trans (by decide)

theorem contents (h : Prepared i δ s parts w) (hs : Selected w l z) :
    Contents l z := by
  have hk : Vm.pinned l.vk z = true := by
    rw [hs.key,h.key]
    exact Vk.pinned i (enough w.build) z (by rw [hs.build]; rfl) (by rw [hs.build]; rfl)
      (by rw [hs.build]; exact hs.len)
  unfold Contents
  exact of_decide_eq_true hk

theorem region (h : Prepared i δ s parts w) (hs : Selected w l z) :
    Region l z := ⟨h.span hs,fun _ hj => h.coefficient hs hj⟩

theorem actual_code (he : Evidence v f rows parts)
    (hq : z.plan = choice f.meta_ parts) (hb : z.build = build z.plan)
    (hc : Contents l z) :
    Interpret.Here z 0 (Interpret.instructions z) ∧
    Interpret.width (Interpret.instructions z) = z.program.len := by
  have ho : Octets (bytes (Interpret.instructions z)) :=
    (assembled he.emitted he.linked he.ready he.exact hq hb).1
  have hw : bytesToNats z.build.bytes = bytes (Interpret.instructions z) := by
    rw [hb]
    exact exact_bytes ho
  have ha := congrArg List.length hw
  rw [Midfall.Lowering.bytesToNats_length,← hc.2.2.2.2.2.1] at ha
  exact ⟨⟨Interpret.Fetched.full hc hw,List.Subset.refl _,ho⟩,ha.symm⟩

end Check

end Emit

end Qvm

#assert_axioms Qvm.Emit.Check.callback_bounds [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.contents [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.region [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Check.actual_code [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
