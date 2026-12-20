import Midfall.Compiler.Coverage.Vm.Literal
import Midfall.Compiler.DirectFamilies.Check

/-! The Direct read and write regions follow from the shared physical layout, including all query and coefficient addresses. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Writes

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Direct (Tree Write)
open Direct.Structured (Bindings Output asTree covered)
open Vm (Term)

open Direct.Structured
open Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {v : Key} {n b a i j d k : Nat} {cs : Array Nat} {B : Bindings}
  {δ : FrR} {s : Streams} {l : Vm.Plan} {O : Output} {x y z : Vm.Term}
  {α β : Type} {xs : List α} {ys : List β}

open Direct (Build Layout Gates pool)
open Qvm (Stream columns)
open Vm.Execution (vkBase mainSlot resultSlot ySlot)
open PlanNew (pn)
variable {u : Build} {f : Vm.Frame}


structure Image (l : Vm.Plan) (B : Bindings) (u : Build) : Prop where
  mem : Storage l B (2 + u.layout.count)
  frame : u.layout.frame = Vm.frame l
  instancePtr : u.layout.instancePtr = pn l.memory.instanceEvalMptr
  table : u.layout.selector = l.memory.selectorAccMptr
  state : u.layout.state = mainSlot l
  temp : u.layout.stack = l.memory.quotientStackMptr
  scratch : u.layout.stackWords = 0
  challenge : u.yp = ySlot l
  result : u.dest = resultSlot l
  simple : u.layout.columns = l.sortedSimple
  key : ∃ off, u.layout.constBase = vkBase l + 32*off ∧
    32*(off + (pool u.gs).length) ≤ l.vk.len

namespace Image

theorem base (h : Image l B u) : 128 ≤ u.layout.constBase := by
  obtain ⟨off,he,_⟩ := h.key
  rw [he]
  exact h.mem.vk.trans (Nat.le_add_right ..)

theorem selectors (h : Image l B u) :
    u.layout.selector + 32*u.layout.columns.length ≤ u.layout.state := by
  rw [h.table,h.state,h.simple]
  exact h.mem.selectors

theorem lower (h : Image l B u) : 128 ≤ u.layout.selector := by
  rw [h.table]
  have := h.mem.result
  have := h.mem.second
  have := h.mem.top.1
  omega

theorem powers (h : Image l B u) :
    u.layout.power u.layout.count ≤ u.layout.stack := by
  rw [Layout.power,h.state,h.temp]
  have := h.mem.state
  omega

theorem bound (h : Image l B u) :
    u.layout.stack + 32*u.layout.stackWords ≤ 2^256 := by
  rw [h.temp,h.scratch,Nat.mul_zero,Nat.add_zero]
  exact h.mem.stack.trans h.mem.top.2.2.2

theorem free (h : Image l B u) {a : Nat} (ha : a % 32 = 0)
    (he : a+32 ≤ l.memory.selectorAccMptr) : u.layout.free a := by
  rw [← h.table] at he
  have := h.selectors
  have := h.bound
  have hs := h.powers
  rw [Layout.power] at hs
  unfold Layout.free Layout.power
  omega

theorem challenge_free (h : Image l B u) : u.layout.free u.yp := by
  rw [h.challenge]
  exact h.free h.mem.challenge (by have := h.mem.second; have := h.mem.result; omega)

theorem result_free (h : Image l B u) : u.layout.free u.dest := by
  rw [h.result]
  exact h.free h.mem.scalar h.mem.result

theorem input_free (h : Image l B u) {a : Nat} (ha : a ∈ B.addresses) : u.layout.free a :=
  h.free (h.mem.input _ ha).2.2.2.2 (h.mem.input _ ha).2.1

theorem const_below (h : Image l B u) (hi : i < (pool u.gs).length) :
    u.layout.constPtr i + 32 ≤ vkBase l + l.vk.len := by
  obtain ⟨off,he,hb⟩ := h.key
  rw [Layout.constPtr,he]
  omega

theorem const_free (h : Image l B u) (hi : i < (pool u.gs).length) :
    u.layout.free (u.layout.constPtr i) := by
  apply h.free
  · obtain ⟨off,he,_⟩ := h.key
    rw [Layout.constPtr,he]
    have := h.mem.aligned
    omega
  · have := h.const_below hi
    have := h.mem.first
    have := h.mem.second
    have := h.mem.result
    omega

theorem resolve (h : Image l B u) (s : Direct.Slot) :
    u.layout.resolve s = (queryLayout l).resolve s := by
  cases s <;> simp only [Layout.resolve,h.frame,h.instancePtr,queryLayout,Direct.layoutOf]
  rfl

theorem agree (h : Image l B u) (hb : bindings v δ l = some B)
    {s : Direct.Slot} (hs : s ∈ querySlots v.cs) : slotAgrees u B s := by
  have hr := (bindings_read hb).1
  have hx := ((reader hb).slot hs).1
  rw [hr] at hx
  have hm : (queryLayout l).ptr s ∈ B.addresses := (of_decide_eq_true
    (show decide (0 = 0 ∧ (queryLayout l).ptr s < 2^256 ∧ (queryLayout l).ptr s ∈ B.addresses) =
      true from hx)).2.2
  unfold slotAgrees
  simp only [Layout.ptr,h.resolve,hr]
  exact ⟨hm,trivial⟩

theorem check (h : Image l B u) (hb : bindings v δ l = some B) (ht : Stream v f u.gs) :
    u.layout.check u.gs = true := by
  simp only [Layout.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.mem_range]
  refine ⟨?_,fun _ hi => h.const_free hi⟩
  intro s hs
  obtain ⟨g,hg,hs⟩ := List.mem_flatMap.mp hs
  have hm := ht.reads _ hg _ hs
  exact ⟨by rw [h.resolve,(bindings_ok hb).2.1 s hm]; rfl,h.input_free (h.agree hb hm).1⟩

theorem printed (h : Image l B u) (hb : bindings v δ l = some B) (ht : Stream v f u.gs)
    (hc : l.sortedSimple = columns v) (hn : u.gs.length ≤ u.layout.count) :
    Printed u.layout u.gs := by
  have he := h.simple.trans hc
  refine ⟨⟨h.check hb ht,h.selectors,h.powers,h.bound,hn,he.symm ▸ Qvm.distinct _,?_⟩,
    h.lower,h.base,?_,ht.stack⟩
  · intro g hg
    cases hq : g.1 with
    | none => exact List.mem_cons_self
    | some k => simpa [Layout.buckets,he] using ht.targets _ hg _ hq
  · exact fun _ hg _ hs => (h.mem.inputs _ (h.agree hb (ht.reads _ hg _ hs)).1).1

end Image

#assert_axioms Image.base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.selectors [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.lower [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.powers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.challenge_free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.result_free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.input_free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.const_below [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.const_free [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.resolve [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.agree [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.check [propext, Classical.choice, Quot.sound] native []
#assert_axioms Image.printed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes

