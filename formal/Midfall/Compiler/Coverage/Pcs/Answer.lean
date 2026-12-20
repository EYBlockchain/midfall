import Midfall.Compiler.Coverage.Pcs.Ref

/-! All KZG query consistency checks from point and evaluation availability. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw Allocation.columns_lawful
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {a : PcsQuerySource} {d : Data}


theorem z_mem {i : Nat} {k : PermutationZEval} (hi : i < s.sets)
    (hk : PcsQuerySource.permutationZ i k ∈ s.zSources i) : .permutationZ i k ∈ s.pcs := by
  rw [layout]
  exact List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,hk⟩))

def zptr (d : Data) (i : Nat) := d.permutationZComms[i]?.getD g1Identity

theorem zp (h : Available s d) {i : Nat} (hi : i < s.sets) :
    d.permutationZComms[i]? = some (zptr d i) := by
  have hn : i < d.permutationZComms.length := h.size.symm ▸ hi
  rw [zptr,List.getElem?_eq_getElem hn]; rfl

def Available.zs (h : Available s d) : ZData s (go s d) where
  atZ := zptr d
  disjoint := by
    apply List.Nodup.map_on _ List.nodup_range
    intro i hi j hj he
    have h₁ : address d (some (.permProduct 0 i)) = some (zptr d i) := zp h (List.mem_range.mp hi)
    have h₂ : address d (some (.permProduct 0 j)) = some (zptr d j) := zp h (List.mem_range.mp hj)
    have hh := injective h.separated (h₁.trans (congrArg some he)) h₂
    simpa using hh
  head := fun i hi =>
    instance_slot s d (.permutationZ i .cur)
      (h.links _ (z_mem hi (by simp [zSources]))) rfl (zp h hi)
  next := fun i hi =>
    instance_slot s d (.permutationZ i .next)
      (h.links _ (z_mem hi (by simp [zSources]))) rfl (zp h hi)
  last := fun i hi =>
    instance_slot s d (.permutationZ i .last)
      (h.links _ (z_mem (by omega) (by simp [zSources,Nat.ne_of_lt hi]))) rfl (zp h (by omega))

theorem Available.answered (h : Available s d) (hn : (s.pcs.map (ref s)).Nodup) :
    queries s.metadata d = .ok (s.pcs.map (go s d)) :=
  answer h.zs (fun _ hx => (h.links _ hx).ok) (h.single hn) h.proper

theorem Available.count (h : Available s d) (hn : (s.pcs.map (ref s)).Nodup)
    (hd : d.dummyEvalWords = []) :
    numPointSets s.metadata d = .ok (width (s.pcs.map (go s d))) ∧
      width (s.pcs.map (go s d)) ≤ s.pcs.length := by
  obtain ⟨_,_,_,_,hl⟩ := intermediate (h.single hn)
  exact ⟨Pcs.count (h.answered hn) hd (h.single hn),hl.trans (by simp)⟩

end Pcs


#assert_axioms Pcs.z_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.zp [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Available.answered [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Available.count [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
