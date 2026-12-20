import Midfall.Compiler.Coverage.Rotation.Roots

/-! Every opening slot uses an exponent computed from the native key. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}

namespace Rotation

variable {b : Nat} {cs : Array Nat} {j u : Int}
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

open NativeSchedule (Opening adviceSlots instanceSlots permSlots lookupRow lookupSlots trashSlots
  fixedSlots sigmaSlots openings permCount)
open Pcs (logical references)
variable {o : Opening}

theorem current : (0 : Int) ∈ exponents vk b := List.mem_cons_self

theorem next (h : 0 < permCount vk ∨ 0 < vk.cs.lookups.size) :
    (1 : Int) ∈ exponents vk b := by
  have he : products vk > 0 ∨ 0 < vk.cs.lookups.size := h
  simp only [exponents,he,ite_true,List.mem_cons,List.mem_append]
  exact .inr (.inl (.inr (.inl True.intro)))

theorem last (h : 1 < permCount vk) : -((b : Int)+1) ∈ exponents vk b := by
  have he : products vk > 1 := h
  simp only [exponents,he,ite_true,List.mem_cons,List.mem_append]
  exact .inr (.inr (.inl True.intro))

theorem of_perm (h : o ∈ permSlots (permCount vk) b) (hs : b < 2^31) :
    o.2.int ∈ exponents vk b := by
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i,hi,hi'⟩ := List.mem_flatMap.mp h
    have hp := List.mem_range.mp hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hi'
    rcases hi' with rfl | rfl
    · exact current
    · exact next (.inl (by omega))
  · obtain ⟨i,hi,hi'⟩ := List.mem_flatMap.mp h
    have hl := List.length_pos_of_mem hi
    rw [List.length_drop,List.length_reverse,List.length_range] at hl
    cases List.mem_singleton.mp hi'
    rw [Pcs.times hs]
    exact last (by omega)

theorem of_lookup (h : o ∈ lookupSlots cs.toList) (hi : cs.size = vk.cs.lookups.size) :
    o.2.int ∈ exponents vk b := by
  obtain ⟨i,hj,hs⟩ := List.mem_flatMap.mp h
  have hl := List.length_pos_of_mem hj
  simp only [List.length_zip,List.length_range,Array.length_toList,min_self] at hl
  rcases List.mem_append.mp hs with he|he
  · rcases List.mem_append.mp he with he|he
    · cases List.mem_singleton.mp he
      exact current
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp he
      exact current
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    · exact current
    · exact next (.inr (by omega))

theorem of_opening (h : Initial vk n b cs)
    (ho : o ∈ openings vk b (permCount vk) cs.toList) :
    o.2.int ∈ exponents vk b := by
  have hc := h.key.queries
  simp only [openings,List.mem_append] at ho
  rcases ho with ((((((ho|ho)|ho)|ho)|ho)|ho)|ho)
  · obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp ho
    cases List.mem_singleton.mp he
    exact List.mem_cons.mpr (.inr (List.mem_append_left _
      (List.mem_append_left _ (List.mem_map.mpr ⟨_,(List.of_mem_zip hp).2,rfl⟩))))
  · obtain ⟨p,hp,he⟩ := List.mem_flatMap.mp ho
    split at he
    · cases List.mem_singleton.mp he
      have hx : columnSite p.2 ∈ vk.cs.instanceQueries.toList.map columnSite :=
        List.mem_map.mpr ⟨p.2,(List.of_mem_zip hp).2,rfl⟩
      rw [hc.inputs] at hx
      simp only [columnSite,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hx
      have eq : p.2.2.int = 0 := hx.elim And.right And.right
      exact eq.symm ▸ current
    · contradiction
  · exact of_perm ho h.dimensions.blind.2
  · exact of_lookup ho h.length
  · obtain ⟨_,_,h'⟩ := List.mem_flatMap.mp ho
    cases List.mem_singleton.mp h'
    exact current
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ho
    have eq := (hc.fixed p.2 ((List.of_mem_zip (List.mem_filter.mp hp).1).2)).2.2
    exact eq.symm ▸ current
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ho
    exact current

theorem image (h : Initial vk n b cs) :
    (references vk b cs).map Prod.snd ⊆ exponents vk b := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hi
  rcases List.mem_append.mp hx with he|he
  · obtain ⟨o,ho,rfl⟩ := List.mem_map.mp he
    exact of_opening h ho
  · cases List.mem_singleton.mp he
    exact current

end Rotation


#assert_axioms Rotation.current [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.next [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.last [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.of_perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.of_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.of_opening [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.image [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
