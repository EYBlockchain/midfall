import Midfall.Compiler.Coverage.Rotation.Image
import Midfall.Compiler.Coverage.Payload.Bound

/-! A repeated native commitment gives the required collision at zero and the exact static KZG width. -/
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

def origin (o : Opening) := (logical o).1

theorem of_single_perm (h : ((permSlots (permCount vk) b).map origin).Nodup) :
    ¬0 < products vk := by
  intro hp
  rw [permSlots,List.map_append] at h
  have hx := h.of_append_left
  rw [List.map_flatMap] at hx
  have ht := (List.nodup_flatMap.mp hx).1 0 (List.mem_range.mpr hp)
  exact (List.nodup_cons.mp ht).1 List.mem_cons_self

theorem of_single_lookup (h : ((lookupSlots cs.toList).map origin).Nodup) :
    ¬0 < cs.size := by
  intro hp
  rw [lookupSlots,List.map_flatMap] at h
  have hl : 0 < ((List.range cs.toList.length).zip cs.toList).length := by simpa
  obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hl)
  have hx := (List.nodup_flatMap.mp h).1 e he
  simp only [lookupRow,List.map_append,Function.comp_apply] at hx
  exact (List.nodup_cons.mp hx.of_append_right).1 List.mem_cons_self

theorem of_single_advice (h : ((adviceSlots vk.cs).map origin).Nodup) :
    (vk.cs.adviceQueries.toList.map fun a => a.1.index).Nodup := by
  let f := fun q : Column × Halo2.Rotation => [(show Opening from (.advice 0 q.1.index,q.2))]
  have he : adviceSlots vk.cs = vk.cs.adviceQueries.toList.flatMap f := Pcs.across _ f
  rw [he] at h
  unfold f at h
  rw [Pcs.flat_single,List.map_map] at h
  exact List.Nodup.of_map (fun j => origin (.advice 0 j,.cur)) (by rw [List.map_map]; exact h)

theorem repeat_slot (hm : Multi vk) (hi : Initial vk n b cs) :
    ¬((references vk b cs).map Prod.fst).Nodup := by
  intro hx
  rw [references,List.map_append,List.map_map] at hx
  have hd : ((openings vk b (permCount vk) cs.toList).map origin).Nodup := hx.of_append_left
  simp only [openings,List.map_append] at hd
  have hl := hd.of_append_left.of_append_left.of_append_left
  have hp := hl.of_append_left
  rcases hm with he|he|he
  · exact of_single_perm hp.of_append_right he
  · exact of_single_lookup hl.of_append_right (hi.length.symm ▸ he)
  · exact he (of_single_advice hp.of_append_left.of_append_left)

theorem sites (h : Initial vk n b cs) (hg : Geometry vk) :
    Payload.Sites vk b cs := by
  have hr := (geometry_iff h.dimensions.blind.1).mp hg
  exact ⟨distinct h.key.domain (fun _ hx _ hy => hr.2 _ (image h hx) _ (image h hy)),
    repeat_slot hr.1 h⟩

theorem check (h : Initial vk n b cs) (hg : Geometry vk) (pc : Nat) :
    let s := schedule vk b cs
    NativeSchedule.check vk (WirePlan.offsets s pc s.evals.length (Pcs.needed s)) = true :=
  Pcs.native_check h (sites h hg).distinct (sites h hg).multi pc

end Rotation


#assert_axioms Rotation.of_single_perm [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.of_single_lookup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.of_single_advice [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.repeat_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.sites [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.check [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
