import Midfall.Compiler.Coverage.Pcs.ZKeys

/-! First appearances of 0, 1 and the last rotation in both schedules. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {is : List Nat}

attribute [local instance] ecTest ecLaw
namespace ZData

variable (d : ZData s f) {i : Nat}


include d

theorem early (h : i < s.sets) : rot ((pair i).map f) = [0,1] := by
  change [(f (.permutationZ i .cur)).rotation,(f (.permutationZ i .next)).rotation] = _
  rw [show (f (.permutationZ i .cur)).rotation = 0 from congrArg Prod.snd (d.head _ h),
    show (f (.permutationZ i .next)).rotation = 1 from congrArg Prod.snd (d.next _ h)]

theorem final (h : i + 1 < s.sets) : rot ((extra s i).map f) = [s.rotation] := by
  rw [extra,ite_eq_left (bne_iff_ne.mpr (Nat.ne_of_lt h))]
  exact congrArg (fun t => [t.2]) (d.last _ h)

theorem symbols (h : ∀ j ∈ is, j < s.sets) :
    (∀ x ∈ rot ((is.flatMap pair).map f), x ∈ ([0,1] : List Int)) ∧
    (∀ x ∈ rot ((is.flatMap (extra s)).map f), x = s.rotation) := by
  constructor
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp ha
    rw [← d.early (h _ hj)]
    exact List.mem_map_of_mem (List.mem_map_of_mem ha)
  · intro x hx
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp ha
    have h₀ := h _ hj
    by_cases hh : j+1 < s.sets
    · have h₁ : (f a).rotation ∈ rot ((extra s j).map f) :=
        List.mem_map_of_mem (List.mem_map_of_mem ha)
      rw [d.final hh] at h₁
      exact List.mem_singleton.mp h₁
    · simp [extra,show j+1 = s.sets by omega] at ha

theorem z_symbols (h : ∀ j ∈ is, j < s.sets) :
    ∀ x ∈ rot ((block s is).map f), x ∈ ([0,1,s.rotation] : List Int) := by
  intro x hx
  have hp := ((rearrange s is).map f).map Query.rotation
  have hm := hp.mem_iff.mpr hx
  simp only [swept,List.map_append,List.map_reverse,List.mem_append,List.mem_reverse] at hm
  rcases hm with hm|hm
  · simpa using List.mem_append_left [s.rotation] ((d.symbols h).1 _ hm)
  · simp [(d.symbols h).2 _ hm]

omit d in
theorem single_reverse {α : Type} {ys : List α} {r : α} (h : ∀ x ∈ ys, x = r) :
    ys.reverse = ys := by
  have hr : ys = List.replicate ys.length r := List.eq_replicate_iff.mpr ⟨rfl,h⟩
  exact (congrArg List.reverse hr).trans (by rw [List.reverse_replicate]; exact hr.symm)

theorem rotations (h : i+1 < s.sets) (hs : ∀ j ∈ is, j < s.sets) :
    firsts (rot ((block s (i :: is)).map f)) = firsts (rot ((swept s (i :: is)).map f)) := by
  have hv := d.symbols (is := i :: is) (List.forall_mem_cons.mpr ⟨by omega,hs⟩)
  have hf : firsts (rot ((block s (i::is)).map f)) = firsts [0,1,s.rotation] := by
    change firsts (rot (((pair i ++ extra s i) ++ block s is).map f)) = _
    have ha := d.early (i := i) (by omega)
    have hb := d.final h
    unfold rot at *
    rw [List.map_append,List.map_append,List.map_append,List.map_append,ha,hb]
    exact skip_all _ _ (d.z_symbols hs)
  have he := single_reverse (ys := rot (((i::is).flatMap (extra s)).map f)) hv.2
  have ha := d.early (i := i) (by omega)
  have hb := d.final h
  obtain ⟨v,u⟩ := d.symbols hs
  rw [hf,swept]
  unfold rot at *
  rw [List.map_append,List.map_append,List.map_reverse,List.map_reverse,he,
    List.flatMap_cons,List.flatMap_cons,List.map_append,List.map_append,List.map_append,List.map_append,
    ha,hb]
  symm
  exact first_both _ _ _ _ (skip_all _ _ v) (skip_all _ _ (fun x hx => List.mem_singleton.mpr (u x hx)))

theorem rotation_after :
    firsts (rot ((block s (List.range s.sets)).map f)) =
    firsts (rot ((swept s (List.range s.sets)).map f)) := by
  cases hn : s.sets with
  | zero => rfl
  | succ n =>
    cases n with
    | zero => simp [block,swept,zSources,pair,extra,hn,List.range_succ]
    | succ n =>
      rw [List.range_succ_eq_map]
      apply d.rotations (by omega)
      intro j hj
      obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
      have := List.mem_range.mp hk
      omega

end ZData

end Pcs


#assert_axioms Pcs.ZData.early [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.final [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.symbols [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.z_symbols [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.single_reverse [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.rotations [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.rotation_after [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
