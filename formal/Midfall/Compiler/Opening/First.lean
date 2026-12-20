import Midfall.Compiler.Opening.Rename

/-! Preserve native duplicate detection, point numbering and set allocation. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions
open Midfall.LoweringV3 (findIdx?_congr listReplaceAt_map except_bind_ok)
open Midfall.CheckedGenerator.NativeSchedule (key)

open NativeSchedule (locate)
open constructIntermediateSets (pass1 pass2 pass3)

variable {G : Type} {u : Rename G} {eqC : Ref G → Ref G → Bool}
variable {qs : List (Query Nat)} {pts points : List (Fr r)}
  {cms rows : List (Data Nat)} {sets : List (List Nat × Nat)}
  {index : List (Ref Nat × List Nat)}


theorem pass1_cons (f : Ref G → Ref G → Bool) (q : Query G) (qs : List (Query G))
    (pts : List (Fr r)) (cms : List (Data G)) :
    pass1 f (q::qs) pts cms =
      match cms.findIdx? (fun cd => f cd.commitment q.commitment) with
      | some i =>
        match listAt cms i with
        | none => .error (.panic "proofs/src/poly/kzg/utils.rs:55")
        | some cd =>
          if cd.pointIndices.toList.contains (locate pts q.point).1 then
            .error (.error .opening)
          else
            pass1 f qs (locate pts q.point).2 (listReplaceAt cms i
              {cd with pointIndices := cd.pointIndices.push (locate pts q.point).1})
      | none =>
        let tmp := CommitmentData.new q.commitment q.commitmentLabel
        pass1 f qs (locate pts q.point).2
          (cms ++ [{tmp with pointIndices := #[(locate pts q.point).1]}]) := by
  rw [pass1.eq_2]
  cases hp : pts.findIdx? (fun z => z == q.point) <;> simp only [locate,hp] <;>
    cases cms.findIdx? (fun cd => f cd.commitment q.commitment) with
    | none => rfl
    | some i => dsimp only; cases listAt cms i <;> rfl

theorem Rename.locate (hx : u.x ≠ 0) (ps : List (Fr r)) (p : Fr r) :
    NativeSchedule.locate (ps.map u.scale) (u.scale p) =
      ((NativeSchedule.locate ps p).1,(NativeSchedule.locate ps p).2.map u.scale) :=
  NativeSchedule.locate_map (fun _ _ he => mul_left_cancel₀ hx he) _ _

theorem Rename.first (hx : u.x ≠ 0) (hc : u.Respects eqC)
    (h : pass1 slotEq qs pts cms = .ok (points,rows)) :
    pass1 eqC (qs.map u.query) (pts.map u.scale) (cms.map u.data) =
      .ok (points.map u.scale, rows.map u.data) := by
  induction qs generalizing pts cms with
  | nil =>
    rw [pass1.eq_1] at h
    cases h
    rfl
  | cons q qs ih =>
    rw [pass1_cons] at h
    rw [List.map_cons,pass1_cons,List.findIdx?_map]
    have he :
        (fun cd : Data Nat => eqC (u.data cd).commitment (u.query q).commitment) =
          (fun cd : Data Nat => slotEq cd.commitment q.commitment) :=
      funext (fun _ => hc _ _)
    simp only [Function.comp_def,he]
    cases hpos : cms.findIdx? (fun cd => slotEq cd.commitment q.commitment) with
    | none =>
      rw [hpos] at h
      dsimp only at h ⊢
      have hs := ih h
      rw [List.map_append,List.map_singleton] at hs
      simp only [query,Rename.locate hx]
      simpa only [Rename.data,CommitmentData.new,Array.map_empty] using hs
    | some i =>
      rw [hpos] at h
      dsimp only at h ⊢
      rw [map_at]
      cases hd : listAt cms i with
      | none =>
        rw [hd] at h
        contradiction
      | some cd =>
        rw [hd] at h
        dsimp only at h ⊢
        split at h
        · contradiction
        rename_i hdup
        have hs := ih h
        rw [listReplaceAt_map] at hs
        simp only [query,Rename.locate hx,Option.map_some,Rename.data,ite_eq_right hdup]
        exact hs

theorem Rename.second (u : Rename G) (cms : List (Data Nat))
    (sets : List (List Nat × Nat)) (index : List (Ref Nat × List Nat)) :
    pass2 (cms.map u.data) sets (index.map u.index) =
      ((pass2 cms sets index).1.map u.index,(pass2 cms sets index).2) := by
  induction cms generalizing sets index with
  | nil => simp [pass2]
  | cons cd cms ih =>
    rw [List.map_cons,pass2.eq_2,pass2.eq_2]
    let set := natSort cd.pointIndices.toList
    have he : (u.data cd).pointIndices = cd.pointIndices := rfl
    rw [he]
    exact ih _ ((cd.commitment,set)::index)

end Midfall.CheckedGenerator.Opening
