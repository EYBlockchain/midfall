import Midfall.Compiler.Coverage.VkEntries

/-! Run the exact fourteen builder actions using the checked append invariant. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkConstantsG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkConstantsG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


private theorem start : VkHeaderLayout.builder = filled [] := rfl

private theorem write {xs ys : Constants} {slot : VkHeaderSlot} {w : Nat} {site : String}
    (hoff : xs.length = slot.word) (hw : w = (VkHeaderLayout.field slot).widthWords)
    (hlen : ys.length = w) :
    unwrapAt site ((filled xs).insert slot w ys) = .ok (filled (xs ++ ys)) := by
  rw [fill_insert hoff hw hlen]
  rfl

private theorem finish {xs : Constants} {site : String} (hl : xs.length = 31) :
    unwrapAt site (filled xs).finish = .ok xs := by
  rw [fill_finish xs hl]
  rfl

private theorem eight {xs : List Word256} (h : xs.length = 8) :
    ∃ a b c d e f g i, xs = [a,b,c,d,e,f,g,i] := by
  obtain ⟨a,b,c,d,he⟩ := List.length_eq_four.mp (show (xs.take 4).length = 4 by
    rw [List.length_take,h]; rfl)
  obtain ⟨e,f,g,i,hf⟩ := List.length_eq_four.mp (show (xs.drop 4).length = 4 by
    rw [List.length_drop,h])
  exact ⟨a,b,c,d,e,f,g,i,(List.take_append_drop 4 xs).symm.trans (congrArg₂ List.append he hf)⟩

theorem entries (i : Inputs) (pre : Scalars) {a b d : List Word256}
    (ha : a.length = 4) (hb : b.length = 8) (hd : d.length = 8) :
    generateBaseVkHeader i pre a b d = .ok (constants i pre a b d) := by
  obtain ⟨_,_,_,_,rfl⟩ := List.length_eq_four.mp ha
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := eight hb
  obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := eight hd
  simp only [generateBaseVkHeader,start,headerScalarInsert,headerG1Insert,
    headerG2Insert,VkHeaderBuilder.scalar,VkHeaderBuilder.g1,VkHeaderBuilder.g2,
    bind,Except.bind]
  iterate 14
    rewrite [write]
    case hoff => rfl
    case hw => rfl
    case hlen => rfl
    dsimp only
  rewrite [finish]
  · rfl
  · rfl

end Vk

#assert_axioms Vk.entries [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

