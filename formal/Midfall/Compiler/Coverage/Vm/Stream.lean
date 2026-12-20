import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Packet

/-! Whole arithmetic programs. The byte sequence the checker recovers, including all selector and family folds, is exactly the one emitted. All checks below use the concrete truncated byte array stored in the key. -/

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

variable {v : Key} {f : Vm.Frame} {s : Streams} {rows : Gates}
  {δ : FrR} {parts : QuotientIdentityParts} {q : QuotientProgramPlan}
  {a : ConstraintSystemMeta} {d : Data} {l : Vm.Plan} {z : PlannedQuotient}
  {k j n b : Nat} {cs : Array Nat} {x : Halo2VerifyingKey}
  {m : VerifierMemoryLayout}

variable {pool : List Word256} {pre post : List Nat} {sf : SelectorFoldPlan}
  {items : List QuotientProgramItem} {p : QuotientProgramItem} {i : QuotientIdentity}
  {ps : List Vm.Packet} {pk : Vm.Packet}


theorem marker_flag (hp : p ∈ markers a) :
    (p = .nativePermutation ∧ 0 < a.numPermutationZs) ∨
    (p = .nativeLookup ∧ 0 < a.numLookups) := by
  rw [markers] at hp
  split_ifs at hp <;> simp at hp <;> tauto

theorem safe_marker (hq : z.plan = choice f.meta_ parts) (hp : p ∈ markers f.meta_) :
    Safe f rows z n p := by
  rcases marker_flag hp with ⟨rfl,hm⟩ | ⟨rfl,hm⟩
  · refine ⟨?_,?_,fun _ => rfl⟩
    · simp only [split,Vm.Packet.check,hq]
      exact decide_eq_true hm
    · exact List.forall_mem_singleton.mpr (show qOpNativePermutation < 256 by decide)
  · refine ⟨?_,?_,fun _ => rfl⟩
    · simp only [split,Vm.Packet.check,hq]
      exact decide_eq_true hm
    · exact List.forall_mem_singleton.mpr (show qOpNativeLookup < 256 by decide)

def complete (f : Vm.Frame) (rows : Gates) (z : PlannedQuotient) (n : Nat)
    (items : List QuotientProgramItem) : Prop :=
  let bs := bytes (program z.plan.selectorFold n items)
  let pkts := Vm.packetize z.plan z.build.consts items bs
  Octets bs ∧ pkts.flatMap (Vm.Packet.bytes z.plan) = bs ∧
    ∀ p ∈ pkts, p.check f rows z = true

theorem sequence (h : ∀ p ∈ items, ∀ k,
    Placed z.build.consts k (constants p) → Safe f rows z k p)
    (hp : Placed z.build.consts n (items.flatMap constants)) :
    complete f rows z n items := by
  induction items generalizing n with
  | nil => exact ⟨List.forall_mem_nil _,rfl,List.forall_mem_nil _⟩
  | cons p items ih =>
    rw [List.flatMap_cons] at hp
    rw [List.forall_mem_cons] at h
    have hs := h.1 n hp.left
    have ht := ih h.2 hp.right
    unfold complete at ht ⊢
    dsimp only at ht ⊢
    rw [program,bytes_append,← packet_bytes,hs.packetize,List.flatMap_cons,
      List.forall_mem_cons,ht.2.1]
    exact ⟨hs.width.append ht.1,rfl,hs.check,ht.2.2⟩

theorem assembled (hr : Stream v f rows) (h : Linked f rows parts)
    (hs : Ready v f) (hx : Exact f.meta_ parts)
    (hq : z.plan = choice f.meta_ parts) (hb : z.build = build z.plan) :
    complete f rows z 0 z.plan.items := by
  have hh : z.build.consts.length ≤ 65536 := by
    rw [hb,hq]
    exact le_trans (pool_bound hr h hx) (by decide)
  apply sequence _ (by rw [hb]; exact Placed.all _)
  intro p hp k hk
  rw [hq,hx.items] at hp
  rcases List.mem_append.mp hp with hi | hm
  · obtain ⟨i,hii,rfl⟩ := List.mem_map.mp hi
    exact safe_identity hr h hs hq hh hii hk
  · exact safe_marker hq hm

theorem check_stream (hs : complete f rows z 0 z.plan.items) (hb : z.build = build z.plan) :
    Vm.checkStream f rows z = true := by
  apply (Vm.checkStream_iff ..).mpr
  have he : bytesToNats z.build.bytes = bytes (program z.plan.selectorFold 0 z.plan.items) := by
    rw [hb]
    exact exact_bytes hs.1
  rw [Vm.packets,he]
  exact hs.2

theorem size_bound (hr : Stream v f rows) (h : Linked f rows parts)
    (hx : Exact f.meta_ parts) (hs : complete f rows z 0 z.plan.items)
    (hq : z.plan = choice f.meta_ parts) (hb : z.build = build z.plan) :
    z.build.bytes.size ≤ 197122 := by
  have he : z.build.bytes.size = (bytes (program z.plan.selectorFold 0 z.plan.items)).length := by
    rw [hb]
    exact exact_size hs.1
  rw [he,hq]
  exact length_bound hr h hx

end Emit

end Qvm

#assert_axioms Qvm.Emit.marker_flag [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.safe_marker [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.sequence [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.assembled [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.check_stream [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.size_bound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

