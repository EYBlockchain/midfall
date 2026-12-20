import Midfall.Compiler.Coverage.Pcs.Structured

/-! Every scheduled PCS source resolves at every allocated static offset. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw Allocation.columns_lawful
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {a : PcsQuerySource} {d : Data}

open Allocation
variable {vk : Key} {n i j b : Nat} {cs : Array Nat}
  {m : VerifierMemoryLayout} {v : Halo2VerifyingKey}
  {q : QueryKey} {g : Nat → Allocation.Cell} {ys : List Nat}


structure Form (s : Streams) : Prop extends Fresh s where
  adviceHi : ∀ q ∈ s.adviceQ, q.column < s.adv
  fixedHi : ∀ q ∈ s.ordinary, q.column < s.fixed
  committedHi : ∀ q ∈ s.committed, q.column < 1
  negative : s.rotation < 0

theorem form (h : Initial vk n b cs) : Form (schedule vk b cs) := by
  refine ⟨fresh_queries h,?_,?_,?_,?_⟩
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    exact (h.key.queries.bounds x hx).2.1
  · intro q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    exact (h.key.queries.fixed x hx).2.1
  · intro q hq
    exact of_decide_eq_true (List.mem_filter.mp hq).2
  · simp [schedule]; omega

theorem z_all (hi : i < s.sets) :
    ∀ a ∈ s.zSources i, Linked s (result s v m) a := by
  intro a ha
  simp only [zSources,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with (rfl|rfl)|ha
  · exact z_link hi (by simp)
  · exact z_link hi (by simp)
  · split at ha
    next he =>
      rw [List.mem_singleton] at ha
      subst a
      exact z_link hi (fun _ => bne_iff_ne.mp he)
    next => contradiction

theorem l_all (h : (i,j) ∈ s.indexed) :
    ∀ a ∈ lSources (i,j), Linked s (result s v m) a := by
  intro a ha
  have hj := indexed_at h
  simp only [lSources,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,List.mem_map,
    List.mem_range] at ha
  rcases ha with (rfl|⟨k,hk,rfl⟩)|rfl|rfl
  · exact mult_link hj
  · exact helper_link hj hk
  · exact acc_link hj (.inl rfl)
  · exact acc_link hj (.inr rfl)

theorem Form.links (h : Form s) : ∀ a ∈ s.pcs, Linked s (result s v m) a := by
  intro a ha
  simp only [pcs,List.mem_append,List.mem_map,List.mem_flatten,List.mem_range,List.mem_singleton] at ha
  rcases ha with ((((((⟨q,hq,rfl⟩|⟨q,hq,rfl⟩)|⟨_,⟨i,hi,rfl⟩,hx⟩)|⟨_,⟨⟨i,j⟩,hj,rfl⟩,hx⟩)|
    ⟨i,hi,rfl⟩)|⟨q,hq,rfl⟩)|⟨c,hc,rfl⟩)|rfl
  · exact advice_link hq (h.adviceHi _ hq)
  · exact committedInstance_link hq (h.committedHi _ hq)
  · exact z_all hi _ hx
  · exact l_all hj _ hx
  · exact trash_link hi
  · exact fixed_link hq (h.fixedHi _ hq)
  · exact common_link hc
  · exact lin_link _ _

theorem Form.available (h : Form s) (hf : v.fixedComms.length = s.fixed)
    (hp : v.permutationComms.length = s.columns.length) (n k off : Nat)
    (cfg : VerifierMemoryLayoutConfig) :
    Available s (result s v (Layout.allocated s n k v off cfg)) :=
  ⟨Flow.ec_nodup_of_counts s n k v off cfg hf hp, rfl,by simp [result,points,takeIter],h.links⟩

end Pcs


#assert_axioms Pcs.form [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.z_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.l_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Form.links [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Form.available [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
