import Midfall.Compiler.Coverage.VkHeader

/-! Invariant for the actual header builder. Appending a field replaces
exactly the next uninitialized slots. Both the overlap test and the
final scan for missing entries are proved on the symbolic header. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkEntriesG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkEntriesG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


def filled (xs : Constants) : VkHeaderBuilder :=
  ⟨xs.map some ++ List.replicate (31-xs.length) none⟩

theorem fill_step (xs : Constants) (v : String × Word256) (n k : Nat) (name : String)
    (h : n+k = xs.length) (hl : xs.length < 31) :
    VkHeaderBuilder.step n name (filled xs) (k,v) = .ok (filled (xs ++ [v])) := by
  have hg : (filled xs).words[xs.length]? = some none := by
    rw [filled,List.getElem?_append_right (by simp),List.length_map,Nat.sub_self,
      List.getElem?_replicate,ite_eq_left (by omega)]
  have ht : (filled xs).words.take xs.length = xs.map some := by
    let l := xs.map some
    have hl' : xs.length = l.length := by simp [l]
    change (l ++ List.replicate (31-xs.length) none).take _ = l
    rw [hl',List.take_left]
  have hd : (filled xs).words.drop (xs.length+1) = List.replicate (31-(xs.length+1)) none := by
    let l := xs.map some
    have hl' : xs.length = l.length := by simp [l]
    change (l ++ List.replicate (31-xs.length) none).drop _ = _
    rw [hl',← List.drop_drop,List.drop_left,List.drop_replicate,Nat.sub_sub]
  simp only [VkHeaderBuilder.step,h,hg,ht,hd]
  simp only [filled,List.map_append,List.length_append,List.length_singleton,List.map_cons,
    List.map_nil]

theorem fill_many (xs ys : Constants) (name : String) (hl : xs.length + ys.length ≤ 31) :
    ((List.range ys.length).zip ys).foldlM (VkHeaderBuilder.step xs.length name) (filled xs) =
      .ok (filled (xs ++ ys)) := by
  induction ys using List.reverseRecOn with
  | nil => simp [pure,Except.pure]
  | append_singleton ys v ih =>
    rw [List.length_append,List.length_singleton] at hl
    rw [List.length_append,List.length_singleton,List.range_succ,
      List.zip_append (List.length_range),List.foldlM_append,ih (by omega)]
    change (VkHeaderBuilder.step xs.length name (filled (xs ++ ys)) (ys.length,v) >>=
      fun z => Except.ok z) = _
    rw [fill_step _ _ _ _ _ List.length_append.symm (by rw [List.length_append]; omega),
      List.append_assoc]
    rfl

theorem fill_insert {xs ys : Constants} {slot : VkHeaderSlot} {w : Nat}
    (hoff : xs.length = slot.word) (hw : w = (VkHeaderLayout.field slot).widthWords)
    (hlen : ys.length = w) :
    (filled xs).insert slot w ys = .ok (filled (xs ++ ys)) := by
  have fit : slot.word + (VkHeaderLayout.field slot).widthWords ≤ 31 := by
    cases slot <;> decide
  have len : (filled xs).words.length = 31 := by
    simp only [filled,List.length_append,List.length_map,List.length_replicate]
    omega
  unfold VkHeaderBuilder.insert
  dsimp only
  rw [bne_eq_false_iff_eq.mpr hw.symm,ite_eq_right (by decide),
    bne_eq_false_iff_eq.mpr (hlen.trans hw),ite_eq_right (by decide),len,
    ite_eq_right (Nat.not_lt.mpr fit),←hoff]
  exact fill_many _ _ _ (by omega)

private theorem finish_list (xs : Constants) :
    VkHeaderBuilder.finish ⟨xs.map some⟩ = .ok xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x ih =>
    unfold VkHeaderBuilder.finish at *
    simp only [List.map_append,List.length_map,List.length_append,List.length_singleton,
      List.range_succ] at *
    rw [List.zip_append (by simp),List.foldl_append,ih]
    rfl

theorem fill_finish (xs : Constants) (hl : xs.length = 31) :
    (filled xs).finish = .ok xs := by
  simp only [filled,hl,Nat.sub_self,List.replicate_zero,List.append_nil,finish_list]

end Vk

#assert_axioms Vk.fill_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.fill_many [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.fill_insert [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.fill_finish [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

