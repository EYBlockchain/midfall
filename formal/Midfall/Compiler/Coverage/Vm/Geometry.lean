import Midfall.Compiler.Coverage.Vm.Physical

/-! The shared physical memory diagram for gate operands, VK windows, selector cells, the scalar accumulator, the y powers, and the native and VM scratch stack. -/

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


open Vm.Execution (vkBase ySlot mainSlot resultSlot)
open PlanNew (pn)
open Flow (Origin ofInput pn_offset selBase tmpBase stackBase)
variable {cfg : VerifierMemoryLayoutConfig} {site : Flow.Site}


open Vm.Execution (Free)

def Separate (r p : Nat) : Prop := p + 32 ≤ r ∨ r + 32 ≤ p

def Slot (p : Nat) := Word p ∧ p % 32 = 0

structure Storage (l : Vm.Plan) (B : Bindings) (d : Nat) : Prop where
  vk : 128 ≤ vkBase l
  aligned : vkBase l % 32 = 0
  first : vkBase l + l.vk.len ≤ ySlot l
  second : ySlot l + 32 ≤ resultSlot l
  result : resultSlot l + 32 ≤ l.memory.selectorAccMptr
  selectors : l.memory.selectorAccMptr + 32*l.sortedSimple.length ≤ mainSlot l
  state : mainSlot l + 32*d ≤ l.memory.quotientStackMptr
  stack : l.memory.quotientStackMptr ≤ l.memory.quotientStackHi
  bound : l.memory.quotientStackHi < 2^240
  challenge : ySlot l % 32 = 0
  scalar : resultSlot l % 32 = 0
  table : l.memory.selectorAccMptr % 32 = 0
  accumulator : mainSlot l % 32 = 0
  start : l.memory.quotientStackMptr % 32 = 0
  input : ∀ p ∈ B.addresses, vkBase l + l.vk.len ≤ p ∧
    p+32 ≤ l.memory.selectorAccMptr ∧ Separate (ySlot l) p ∧
    Separate (resultSlot l) p ∧ p%32 = 0

theorem vk_align (site : Flow.Site) : site.v % 32 = 0 := by
  unfold Flow.Site.v WirePlan.top
  omega

theorem theta_align (site : Flow.Site) : site.t % 32 = 0 := by
  unfold Flow.Site.t
  exact (align _).2.2

theorem storage_reserved (hi : Initial v n b cs) (ho : Origin (ofInput v n b cs k l.vk.len) l cfg)
    (ha : l.data = Allocation.result (schedule v b cs) l.vk l.memory)
    (hb : bindings v δ l = some B)
    (hs : l.sortedSimple.length = v.cs.numSimpleSelectors)
    (hk : k ≤ 2000) (hl : l.vk.len < 2^200)
    (hw : cfg.quotientStateWords < 2^96) (hq : cfg.quotientStackWords < 2^96) :
    Storage l B cfg.quotientStateWords := by
  let site := ofInput v n b cs k l.vk.len
  have hlen : l.sortedSimple.length = site.s.simple := hs
  have hbound : site.s.simple ≤ 128 := hi.key.selectors.trans hi.dimensions.fixed
  have hkey : vkBase l = site.v := by rw [vkBase,ho.addresses.vk,pn_offset]
  have hy : ySlot l = site.t + 128 := by rw [ySlot,ho.addresses.y,pn_offset]
  have hr : resultSlot l = site.t + 1024 := by rw [resultSlot,ho.addresses.quotientEval,pn_offset]
  obtain ⟨hc,hsel,hst,hstk,hu⟩ := scratch_reserved site hbound hw hq (edge hi hk hl) ho
  have hz : site.v + l.vk.len ≤ site.t := site.v_le
  have hn := site.evals_le
  have ht := theta_align site
  refine ⟨hkey.symm ▸ low site,hkey.symm ▸ vk_align site,?_,?_,?_,?_,hst,hstk,hu,?_,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · omega
  · rw [hlen]; exact hsel
  · omega
  · omega
  · rw [ho.scratch.selector]; exact (align _).2.2
  · rw [mainSlot,ho.scratch.temp]; exact (align _).2.2
  · rw [ho.scratch.stack]; exact (align _).2.2
  · intro p hp
    have hm := reserved site ((addresses hi ho ha hb).mem_iff.mp hp)
    have hd := ((bindings_ok hb).2.2.2.2 p hp).1
    unfold Reserved at hm
    unfold Separate
    omega

theorem storage (hi : Initial v n b cs) (ho : Origin (ofInput v n b cs k l.vk.len) l cfg)
    (ha : l.data = Allocation.result (schedule v b cs) l.vk l.memory)
    (hb : bindings v δ l = some B)
    (hs : l.sortedSimple.length = v.cs.numSimpleSelectors)
    (hk : k ≤ 2000) (hl : l.vk.len < 2^200)
    (hw : cfg.quotientStateWords ≤ 2048) (hq : cfg.quotientStackWords ≤ 1024) :
    Storage l B cfg.quotientStateWords :=
  storage_reserved hi ho ha hb hs hk hl (hw.trans_lt (by decide)) (hq.trans_lt (by decide))

namespace Storage

theorem top (h : Storage l B d) :
    128 ≤ ySlot l ∧ resultSlot l + 32 ≤ mainSlot l ∧
      l.memory.selectorAccMptr ≤ mainSlot l ∧ l.memory.quotientStackHi ≤ 2^256 := by
  have := h.vk
  have := h.first
  have := h.result
  have := h.selectors
  have := h.bound
  omega

theorem batch (h : Storage l B d) : Slot (ySlot l) := by
  have := h.top
  have := h.second
  have := h.state
  have := h.stack
  exact ⟨by unfold Word; omega,h.challenge⟩

theorem dest (h : Storage l B d) : Slot (resultSlot l) := by
  have := h.top
  have := h.second
  have := h.state
  have := h.stack
  exact ⟨by unfold Word; omega,h.scalar⟩

theorem main (h : Storage l B d) (hd : 1 ≤ d) : Slot (mainSlot l) := by
  have := h.second
  have := h.top
  have := h.state
  have := h.stack
  exact ⟨by unfold Word; omega,h.accumulator⟩

theorem inputs (h : Storage l B d) : ∀ p ∈ B.addresses, Word p := by
  intro p hp
  have := h.top
  have := h.vk
  have := h.state
  have := h.stack
  have := h.input p hp
  unfold Word
  omega

theorem safe (h : Storage l B d) (hd : 1 ≤ d) {ws : Vm.Execution.Cells}
    (hw : ∀ w ∈ ws, w.1 = resultSlot l ∨
      l.memory.selectorAccMptr ≤ w.1 ∧ w.1 + 32 ≤ l.memory.quotientStackHi) :
    Vm.Execution.Safe l B ws := by
  have := h.first
  have := h.second
  have := h.result
  have := h.state
  refine ⟨by omega,h.result,h.selectors,by omega,h.stack,h.top.2.2.2,?_,?_,hw⟩
  · unfold Free; omega
  · intro p hp
    have hm := h.input p hp
    exact ⟨hm.2.2.2.1,.inl hm.2.1⟩

end Storage

#assert_axioms vk_align [propext, Classical.choice, Quot.sound] native []
#assert_axioms theta_align [propext, Classical.choice, Quot.sound] native []
#assert_axioms storage_reserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms storage [propext, Classical.choice, Quot.sound] native []
#assert_axioms Storage.top [propext, Classical.choice, Quot.sound] native []
#assert_axioms Storage.batch [propext, Classical.choice, Quot.sound] native []
#assert_axioms Storage.dest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Storage.main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Storage.inputs [propext, Classical.choice, Quot.sound] native []
#assert_axioms Storage.safe [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes
