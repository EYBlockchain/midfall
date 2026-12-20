import Midfall.Compiler.Coverage.Pcs.ZBlock

/-! Deferring permutation last rows preserves the order of first occurrences of commitments. -/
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


theorem two (h : i < s.sets) : keys ((pair i).map f) = [d.atZ i,d.atZ i] := by
  change [(f (.permutationZ i .cur)).comm,(f (.permutationZ i .next)).comm] = _
  rw [show (f (.permutationZ i .cur)).comm = d.atZ i from congrArg Prod.fst (d.head _ h),
    show (f (.permutationZ i .next)).comm = d.atZ i from congrArg Prod.fst (d.next _ h)]

theorem late (h : i < s.sets) :
    ∀ x ∈ keys ((extra s i).map f), x = d.atZ i := by
  unfold extra
  split
  next he =>
    have hi : i+1 ≠ s.sets := bne_iff_ne.mp he
    have hx : (f (.permutationZ i .last)).comm = d.atZ i := congrArg Prod.fst (d.last _ (by omega))
    simp [keys,hx]
  next => simp [keys]

include d

theorem zRow (h : i < s.sets) :
    firsts (keys ((s.zSources i).map f)) = firsts (keys ((pair i).map f)) := by
  change firsts (keys ((pair i ++ extra s i).map f)) = _
  rw [List.map_append,show ∀ l r, keys (l ++ r) = keys l ++ keys r from fun _ _ => List.map_append]
  apply skip_all
  intro x hx
  rw [d.late h x hx,d.two h]
  exact List.mem_cons_self

theorem key_pass (h : ∀ i ∈ is, i < s.sets) :
    firsts (keys ((block s is).map f)) = firsts (keys ((is.flatMap pair).map f)) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.forall_mem_cons] at h
    change firsts (keys ((s.zSources i ++ block s is).map f)) = _
    simp only [List.flatMap_cons,List.map_append,keys]
    exact first_both _ _ _ _ (d.zRow h.1) (ih h.2)

theorem key_after (h : ∀ i ∈ is, i < s.sets) :
    firsts (keys ((block s is).map f)) = firsts (keys ((swept s is).map f)) := by
  rw [d.key_pass h,swept,List.map_append,keys,keys,List.map_append]
  symm
  apply skip_all
  intro c hc
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hc
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  obtain ⟨j,hj,ha⟩ := List.mem_flatMap.mp (List.mem_reverse.mp ha)
  have h₂ : (f a).comm ∈ keys ((extra s j).map f) := List.mem_map_of_mem (List.mem_map_of_mem ha)
  have h₃ : (f a).comm ∈ keys ((pair j).map f) := by
    rw [d.late (h j hj) _ h₂,d.two (h j hj)]
    exact List.mem_cons_self
  obtain ⟨g,hg,he⟩ := List.mem_map.mp h₃
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hg
  exact List.mem_map.mpr ⟨_,List.mem_map_of_mem (List.mem_flatMap.mpr ⟨j,hj,hu⟩),he⟩

end ZData

end Pcs


#assert_axioms Pcs.ZData.two [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.late [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.zRow [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.key_pass [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.ZData.key_after [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
