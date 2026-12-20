import Midfall.Compiler.Coverage.Pcs.ZRot

/-! The upstream permutation reordering preserves all computed openings and their order. -/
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


theorem select_append (a b : List Query) (c : EcPoint) :
    onKey (a ++ b) c = onKey a c ++ onKey b c := List.filter_append ..

theorem row_mem (h : i < s.sets) :
    ∀ x ∈ keys ((s.zSources i).map f), x = d.atZ i := by
  intro x hx
  have h₁ := (first_mem x _).mpr hx
  rw [d.zRow h, first_mem, d.two h] at h₁
  simpa using h₁

include d

theorem other (h : ∀ j ∈ is, j < s.sets) {c : EcPoint} (hc : c ∉ is.map d.atZ) :
    onKey ((block s is).map f) c = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro q hq he
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp ha
  have hk : (f a).comm ∈ keys ((s.zSources j).map f) :=
    List.mem_map_of_mem (List.mem_map_of_mem ha)
  exact hc (List.mem_map.mpr ⟨j,hj,(d.row_mem (h j hj) _ hk).symm.trans (eq_of_beq he)⟩)

theorem per_key (h : ∀ j ∈ is, j < s.sets) (hn : (is.map d.atZ).Nodup) (c : EcPoint) :
    onKey ((block s is).map f) c = onKey ((swept s is).map f) c := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.forall_mem_cons] at h
    rw [List.map_cons,List.nodup_cons] at hn
    have hr : (extra s i).reverse = extra s i := by unfold extra; split <;> rfl
    have ht : swept s (i::is) = (pair i ++ swept s is) ++ extra s i := by
      simp only [swept,List.flatMap_cons,List.reverse_append,hr,List.append_assoc]
    change onKey (((pair i ++ extra s i) ++ block s is).map f) c = _
    simp only [ht,List.map_append,select_append,← ih h.2 hn.2,List.append_assoc]
    by_cases hc : c = d.atZ i
    · subst c
      rw [d.other h.2 hn.1,List.append_nil,List.nil_append]
    · have hh : onKey ((extra s i).map f) c = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro p hp he
        exact hc ((eq_of_beq he).symm.trans (d.late h.1 _ (List.mem_map_of_mem hp)))
      rw [hh,List.append_nil,List.nil_append]

def permuted (s : Streams) := leading s ++ swept s (List.range s.sets) ++ trailing s

omit d in
theorem perm (s : Streams) : (permuted s).Perm s.pcs := by
  rw [layout]
  exact ((rearrange _ _).append_left _).append_right _

theorem equivalence (h : Unique (s.pcs.map f)) :
    constructIntermediateSetsImpl (s.pcs.map f) =
    constructIntermediateSetsImpl ((permuted s).map f) := by
  have hu : Unique ((permuted s).map f) := ((((perm s).map f).map site).nodup_iff).mpr h
  refine equiv h hu ?_ ?_ ?_
  · simp only [layout,permuted,keys,List.map_append]
    exact first_same _ _ _ _ (d.key_after (fun _ => List.mem_range.mp))
  · simp only [layout,permuted,rot,List.map_append]
    exact first_same _ _ _ _ d.rotation_after
  · intro c
    simp only [layout,permuted,List.map_append,select_append]
    rw [d.per_key (fun _ => List.mem_range.mp) d.disjoint]

end ZData

end Pcs


#assert_axioms Pcs.ZData.select_append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.row_mem [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.other [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.per_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.equivalence [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
