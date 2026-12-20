import Midfall.Compiler.Coverage.Flow.BindCells

/-! Address totality including separation, alignment, and 256-bit bounds for every symbolic load. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open PlanNew (pn)
open Vm (Term)
open Direct (Slot)
open Direct.Structured (Inputs Bindings querySlots queryLayout load image bindings Bound)
open Allocation (tables)


namespace Bind
variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig}


variable {z : Site}

def scalarOffsets : List Nat := [992,160,832,32,64,0,96,896,928,960]

theorem scalar_ok : scalarOffsets.Nodup ∧
    ∀ p ∈ scalarOffsets, p % 32 = 0 ∧ p + 32 ≤ 7040 := by decide +kernel

def pointers (t n : Nat) :=
  scalarOffsets.map (t + ·) ++ Weights.blockPointers (t+7040) n

theorem pointer_range {t n p : Nat} (h : p ∈ Weights.blockPointers (t+7040) n) :
    t+7040 ≤ p ∧ p + 32 ≤ t + 7040 + 32*n ∧ p % 32 = t % 32 := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  have := List.mem_range.mp hi
  omega

theorem pointer_nodup (t n : Nat) : (pointers t n).Nodup := by
  refine List.nodup_append.mpr
    ⟨scalar_ok.1.map (fun {_ _} h => by omega), List.nodup_range.map
      (fun {_ _} h => by omega),?_⟩
  intro x hx y hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  have := (scalar_ok.2 p hp).2
  have := (pointer_range hy).1
  omega

theorem pointer_fit (h : z.Fits) :
    ∀ p ∈ pointers z.t z.s.evals.length, p % 32 = 0 ∧ p + 32 ≤ 2^256 := by
  intro p hp
  have ht : z.t % 32 = 0 := by unfold Site.t alignUp; omega
  have hu : z.t + 7040 + 32*z.s.evals.length ≤ 2^256 :=
    z.evals_le.trans (Nat.le_trans (Nat.le_add_right _ _) h.memory.le)
  rcases List.mem_append.mp hp with hs | he
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    obtain ⟨hdiv,hpos⟩ := scalar_ok.2 q hq
    omega
  · obtain ⟨_,hpos,hdiv⟩ := pointer_range he
    exact ⟨hdiv.trans ht,hpos.trans hu⟩

theorem pointer_eq (ho : Origin z l cfg) (he : NativeSchedule.evalCount v = z.s.evals.length) :
    Weights.sourcePointers v l = pointers z.t z.s.evals.length := by
  have ha := ho.addresses
  simp only [Weights.sourcePointers,Weights.scalarPointers,Weights.spills,
    ha.instanceEval,ha.x,ha.xN,ha.beta,ha.gamma,ha.theta,ha.trashChallenge,ha.lLast,ha.lBlind,
    ha.l0,ha.reversedEvals,pn_offset,he]
  rfl

def binding (v : Key) (s : Streams) (l : Vm.Plan) (δ : Fr r) : Bindings :=
  let I := readAt s l δ
  ⟨I,(I.cells v.cs).map addressOf⟩

theorem Seated.image (h : Seated v n a cs k l) (δ : Fr r)
    (he : NativeSchedule.evalCount v = (schedule v a cs).evals.length) :
    image v.cs δ l = some (binding v (schedule v a cs) l δ) := by
  exact Option.bind_eq_some_iff.mpr ⟨_,inputs_read h.init h.placed h.allocated δ,
    Option.bind_eq_some_iff.mpr ⟨_,addressed (h.cells δ he),rfl⟩⟩

theorem Seated.bound (h : Seated v n a cs k l) (δ : Fr r)
    (he : NativeSchedule.evalCount v = (schedule v a cs).evals.length)
    (ho : Origin (ofInput v n a cs k l.vk.len) l cfg)
    (hf : (ofInput v n a cs k l.vk.len).Fits) :
    Bound v.cs l (binding v (schedule v a cs) l δ) := by
  have hp := ordered (h.cells δ he)
  rw [pointer_eq ho he] at hp
  exact ⟨h.resolved,widths h.metadata δ,hp.symm.nodup (pointer_nodup ..),
    fun p ph => pointer_fit hf p (hp.mem_iff.mp ph)⟩

theorem Seated.binds (h : Seated v n a cs k l) (δ : Fr r)
    (he : NativeSchedule.evalCount v = (schedule v a cs).evals.length)
    (ho : Origin (ofInput v n a cs k l.vk.len) l cfg)
    (hf : (ofInput v n a cs k l.vk.len).Fits) :
    bindings v δ l = some (binding v (schedule v a cs) l δ) := by
  unfold Direct.Structured.bindings
  rw [h.image δ he]
  simp only [Option.bind_eq_bind,Option.bind_some,h.bound δ he ho hf,↓reduceIte]

#assert_axioms Seated.binds [propext, Classical.choice, Quot.sound] native []

end Bind

end Midfall.CheckedGenerator.Coverage.Flow
