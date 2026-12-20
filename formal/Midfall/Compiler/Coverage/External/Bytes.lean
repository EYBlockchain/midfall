import Midfall.Compiler.Coverage.External.Shadow
/-! Guarded evaluator reads agree with the VK at every unaligned offset, including a zero-padded suffix. -/
set_option autoImplicit false
set_option maxHeartbeats 140000
namespace Midfall.CheckedGenerator.Coverage
namespace External
open Midfall Midfall.Yul Midfall.Halo2 Midfall.Generator
open YulSemantics.EVM
open Vm.Execution (vkBase windows window)
open Evaluator (stream spanWords offset Window)
variable {p i : Nat} {w : U256} {l : Vm.Plan} {a : PlannedQuotient}
theorem view (hw : (p,w) ∈ windows l a) :
    ∃ i, p = vkBase l + i ∧ w = window l.vk i ∧ i+32 ≤ l.vk.len := by
  unfold windows Vm.Execution.offsets at hw
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hw
  exact ⟨i,(congrArg Prod.fst he).symm,(congrArg Prod.snd he).symm,
    of_decide_eq_true (List.mem_filter.mp hi).2⟩

theorem same_word (hi : (stream l a).Inside (vkBase l + i)) :
    (stream l a).read (vkBase l + i) = .number (window l.vk i) := by
  rw [Window.read,ite_eq_left hi]
  apply congrArg Permissions.Value.number
  simp only [Window.Inside,Window.stop,Window.length,stream] at hi
  unfold window
  change loadWord (stream l a).byte (vkBase l + i - (vkBase l + offset l)) = _
  rw [Nat.add_sub_add_left]
  unfold loadWord
  apply Midfall.Yul.Word.foldl_congr
  intro j hj val
  have := List.mem_range.mp hj
  simp only [Window.byte,stream,ByteArray.data_extract,Array.getElem?_extract]
  split
  · rw [show offset l + (i-offset l+j) = i+j by omega]
  · rw [Array.getElem?_eq_none (by omega)]

theorem fixed_read (hw : (p,w) ∈ windows l a) (hi : (stream l a).Inside p) :
    vkBase l ≤ p ∧ p+32 ≤ vkBase l + l.vk.len ∧ (stream l a).read p = .number w := by
  obtain ⟨i,rfl,rfl,he⟩ := view hw
  exact ⟨by omega,by omega,same_word hi⟩

end External


#assert_axioms External.view [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.same_word [propext, Classical.choice, Quot.sound] native []
#assert_axioms External.fixed_read [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
