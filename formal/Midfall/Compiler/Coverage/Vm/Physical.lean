import Midfall.Compiler.Coverage.Vm.Suitability
import Midfall.Compiler.Coverage.Pcs.NativeCounts
import Midfall.Compiler.VmExecution.Deliver

/-! The exact loaded words lie strictly between the deployed VK and the selector arena. Both separate the result slot and the batching challenge from every callback operand. -/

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


theorem addresses (hi : Initial v n b cs) (ho : Origin (ofInput v n b cs k l.vk.len) l cfg)
    (ha : l.data = Allocation.result (schedule v b cs) l.vk l.memory)
    (hb : bindings v δ l = some B) :
    let z := ofInput v n b cs k l.vk.len
    B.addresses.Perm (Flow.Bind.pointers z.t z.s.evals.length) := by
  have hs : Flow.Bind.Seated v n b cs k l :=
    ⟨hi,Flow.Bind.located ho,ho.metadata,ha⟩
  have he := Pcs.native_scalars hi
  have hm := (bindings_ok hb).1
  rw [hs.image δ he] at hm
  cases Option.some.inj hm
  have hd := Flow.Bind.ordered (hs.cells δ he)
  rw [Flow.Bind.pointer_eq ho he] at hd
  exact hd

def Reserved (t edge p : Nat) : Prop :=
  t ≤ p ∧ p+32 ≤ edge ∧
  (p+32 ≤ t+128 ∨ t+160 ≤ p) ∧
  (p+32 ≤ t+1024 ∨ t+1056 ≤ p)

theorem separate {t p : Nat} (h : p ∈ Flow.Bind.scalarOffsets) :
    Reserved t (t+7040) (t+p) := by
  simp only [Flow.Bind.scalarOffsets,List.mem_cons,List.not_mem_nil,or_false] at h
  unfold Reserved
  omega

theorem reserved (site : Flow.Site) {p : Nat}
    (h : p ∈ Flow.Bind.pointers site.t site.s.evals.length) :
    Reserved site.t site.a p := by
  have := site.evals_le
  rcases List.mem_append.mp h with hs | he
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hs
    have hy := separate (t := site.t) hq
    unfold Reserved at *
    omega
  · have he := Flow.Bind.pointer_range he
    unfold Reserved
    omega

theorem low (site : Flow.Site) : 128 ≤ site.v := by
  have := site.start_bound
  unfold Flow.buf at this
  omega

theorem edge (hi : Initial v n b cs) (hk : k ≤ 2000) {len : Nat} (hl : len < 2^200) :
    (ofInput v n b cs k len).edge < 2^210 := by
  have ht := hi.top_bound hk
  have hn := hi.key.instances
  have hp := hi.commitments
  have he := hi.evals
  simp only [Flow.Site.edge,Flow.Site.a,Flow.Site.evals,Flow.Site.t,Flow.Site.v,ofInput,alignUp]
  omega

theorem stack_hi (ho : Origin site l cfg) :
    l.memory.quotientStackHi =
      l.memory.quotientStackMptr + max (cfg.quotientStackWords*32) (6*32) := by
  rw [ho.memory]
  rfl

theorem align (i : Nat) :
    i ≤ alignUp i 32 ∧ alignUp i 32 ≤ i + 31 ∧ alignUp i 32 % 32 = 0 := by
  unfold alignUp
  omega

theorem scratch_reserved (site : Flow.Site) (hs : site.s.simple ≤ 128) (hw : cfg.quotientStateWords < 2^96)
    (hq : cfg.quotientStackWords < 2^96) (he : site.edge < 2^210) (ho : Origin site l cfg) :
    site.a ≤ l.memory.selectorAccMptr ∧
    l.memory.selectorAccMptr + 32*site.s.simple ≤ mainSlot l ∧
    mainSlot l + 32*cfg.quotientStateWords ≤ l.memory.quotientStackMptr ∧
    l.memory.quotientStackMptr ≤ l.memory.quotientStackHi ∧
    l.memory.quotientStackHi < 2^240 := by
  unfold mainSlot
  rw [stack_hi ho,ho.scratch.selector,ho.scratch.temp,ho.scratch.stack]
  have hx := align (site.a + site.s.commitments.length*128)
  have hy := align (selBase site.s site.a + site.s.simple*32)
  have hz := align (tmpBase site.s site.a + cfg.quotientStateWords*32)
  simp only [Flow.Site.edge,stackBase,tmpBase,selBase] at he hx hy hz ⊢
  omega

theorem scratch (site : Flow.Site) (hs : site.s.simple ≤ 128) (hw : cfg.quotientStateWords ≤ 2048)
    (hq : cfg.quotientStackWords ≤ 1024) (he : site.edge < 2^210) (ho : Origin site l cfg) :
    site.a ≤ l.memory.selectorAccMptr ∧
    l.memory.selectorAccMptr + 32*site.s.simple ≤ mainSlot l ∧
    mainSlot l + 32*cfg.quotientStateWords ≤ l.memory.quotientStackMptr ∧
    l.memory.quotientStackMptr ≤ l.memory.quotientStackHi ∧
    l.memory.quotientStackHi < 2^240 :=
  scratch_reserved site hs (hw.trans_lt (by decide)) (hq.trans_lt (by decide)) he ho

#assert_axioms scratch_reserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms addresses [propext, Classical.choice, Quot.sound] native []
#assert_axioms separate [propext, Classical.choice, Quot.sound] native []
#assert_axioms reserved [propext, Classical.choice, Quot.sound] native []
#assert_axioms low [propext, Classical.choice, Quot.sound] native []
#assert_axioms edge [propext, Classical.choice, Quot.sound] native []
#assert_axioms stack_hi [propext, Classical.choice, Quot.sound] native []
#assert_axioms align [propext, Classical.choice, Quot.sound] native []
#assert_axioms scratch [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Writes
