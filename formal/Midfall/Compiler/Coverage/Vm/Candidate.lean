import Midfall.Compiler.Arithmetic
import Midfall.Compiler.ArithmeticPlan
import Midfall.Compiler.Coverage.Vm.Evidence

/-! Arithmetic candidate, tied to the VK including its guard word. Reservation needs only the byte length in the symbolic allocation. The two VK accounting sections and the published payload agree with that length. -/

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

variable {i : Vk.Inputs} {a' : QuotientProgramBuild} {w : Arithmetic.Candidate}

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

def guarded (a : QuotientProgramBuild) : Vk.Counts :=
  (a.consts.length,PackedProgramCodec.wordLenForBytes a.bytes.size + 1)

theorem enough (a : QuotientProgramBuild) : Vk.needed (Vk.fromBuild a) ≤ guarded a :=
  ⟨le_rfl,Nat.le_succ _⟩

theorem payload (i : Vk.Inputs) (a : QuotientProgramBuild) :
    Arithmetic.payload (Vk.base i) a =
      Vk.qvm i (guarded a) (Vk.fromBuild a) := by
  simp only [Arithmetic.payload,Vk.fromBuild,Vk.qvm,Vk.written,guarded,Vk.padded,
    Vk.base,Vk.header_length,Vk.packed_length,Nat.sub_self,List.replicate_zero,
    List.append_nil,Nat.add_sub_cancel_left,List.replicate_succ]

def packed (i : Vk.Inputs) (f : Vm.Frame) (p : QuotientProgramPlan) (a : QuotientProgramBuild) :
    Arithmetic.Candidate :=
  ⟨f,p,a,Vk.qvm i (guarded a) (Vk.fromBuild a)⟩

theorem candidate (hf : Vk.Relative.frame i = .ok f)
    (hc : compile (frFieldCtx δ) i.vk.cs f.meta_ f.data = .ok (q,a')) :
    Arithmetic.candidate (frFieldCtx δ) i.vk.cs i.meta_ (Vk.base i) =
      .ok (packed i f q a') := by
  have he : Arithmetic.frame i.meta_ (Vk.base i) = .ok f := hf
  have hv : (Arithmetic.payload (Vk.base i) a').validatePayloadLayout = .ok () := by
    rw [payload]
    exact (Vk.qvm_sections i (enough a')).validate
  rw [payload] at hv
  simp only [Arithmetic.candidate,he,hc,bind,Except.bind,hv,pure,Except.pure,payload]
  rfl

def entry (i : Vk.Inputs) (s : Streams) := Vk.Relative.expected i s

def source (i : Vk.Inputs) (s : Streams) (parts : QuotientIdentityParts) :
    Arithmetic.Candidate :=
  let f := entry i s
  let p := choice f.meta_ parts
  packed i f p (build p)

theorem ready (h : Initial i.vk i.numInstances b cs) :
    Ready i.vk (entry i (schedule i.vk b cs)) := by
  let m := VerifierMemoryLayout.new i.meta_ (Vk.base i) (ptrMemory (valueFromNat 0))
    verifierMemoryLayoutConfigDefault
  exact ready_relative h (Vk.base i) m 0

theorem size (xs : List Nat) : (qvmBytesOfNats xs).size = xs.length := by
  suffices h : ∀ a : Bytes,
      (xs.foldl (fun b n => ByteArray.push b (Nat.toUInt8 n)) a).size =
        a.size + xs.length by
    rw [qvmBytesOfNats,h]
    exact Nat.zero_add _
  induction xs with
  | nil => intro a; rfl
  | cons n xs ih =>
    intro a
    rw [List.foldl_cons,ih,List.length_cons,ByteArray.size_push]
    omega

structure Limits (w : Arithmetic.Candidate) : Prop where
  constants : w.build.consts.length ≤ 32768
  stack : w.build.maxStack ≤ 128
  bytes : w.build.bytes.size ≤ 197122
  packed : PackedProgramCodec.wordLenForBytes w.build.bytes.size ≤ 6161
  power : w.plan.selectorFold.maxPower ≤ 833

theorem limits (h : Evidence v f rows parts)
    (hq : w.plan = choice f.meta_ parts) (hb : w.build = build w.plan) : Limits w := by
  have hz : w.build.bytes.size ≤ 197122 := by
    rw [hb,hq,build]
    dsimp only
    rw [size]
    exact length_bound h.emitted h.linked h.exact
  refine ⟨?_,?_,hz,?_,?_⟩
  · rw [hb,hq]; exact pool_bound h.emitted h.linked h.exact
  · rw [hb,hq]; exact stack_bound h.emitted h.linked h.exact
  · rw [PackedProgramCodec.wordLenForBytes,show Generator.wordBytes = 32 from rfl]
    omega
  · rw [hq]; exact h.linked.sizes.power

structure Prepared (i : Vk.Inputs) (δ : FrR) (s : Streams) (parts : QuotientIdentityParts)
    (w : Arithmetic.Candidate) : Prop where
  raw : i.meta_ = s.metadata
  frame : w.input = entry i s
  plan : w.plan = choice w.input.meta_ parts
  build : w.build = Arithmetic.build w.plan
  key : w.key = Vk.qvm i (guarded w.build) (Vk.fromBuild w.build)
  checked : Arithmetic.candidate (frFieldCtx δ) i.vk.cs i.meta_ (Vk.base i) = .ok w
  evidence : ∃ rows, Evidence i.vk w.input rows parts
  bounds : Limits w

theorem prepare (h : Initial i.vk i.numInstances b cs)
    (hm : i.meta_ = (schedule i.vk b cs).metadata)
    (hp : Diagnostics.parts (frFieldCtx δ) i.vk.cs i.meta_
      (entry i (schedule i.vk b cs)).data = .ok parts) :
    Prepared i δ (schedule i.vk b cs) parts (source i (schedule i.vk b cs) parts) := by
  rw [hm] at hp
  obtain ⟨rows,he⟩ := evidence h (k := 0) rfl (ready h) hp
  exact ⟨hm,rfl,rfl,rfl,rfl,candidate (Vk.Relative.frame_ok h hm) (he.compile hp),
    ⟨rows,he⟩,limits he rfl rfl⟩

theorem Prepared.key_ok (h : Prepared i δ s parts w) :
    Vk.Shape i w.key ∧ Vk.Sections w.key 31 w.build.consts.length
      (PackedProgramCodec.wordLenForBytes w.build.bytes.size + 1) ∧
      w.key.validatePayloadLayout = .ok () ∧ vkCarriesBuild w.key w.build = true := by
  rw [h.key]
  exact ⟨Vk.qvm_shape ..,Vk.qvm_sections i (enough w.build),
    (Vk.qvm_sections i (enough w.build)).validate,Vk.carries i (enough w.build)⟩

end Emit

end Qvm

#assert_axioms Qvm.Emit.enough [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.payload [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.candidate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.ready [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.size [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.limits [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.prepare [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.Prepared.key_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
