import Midfall.Compiler.Opening.First

/-! Pass 3 writes the correct evaluation into the slot chosen in Pass 2. -/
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


theorem Rename.writes (hc : u.Respects eqC) (q : Query Nat) (cms : List (Data Nat))
    (i j : Nat) :
    (cms.map u.data).map (fun cd => if eqC cd.commitment (u.query q).commitment then
      {cd with setIndex := i, evals := arraySetD cd.evals j (u.query q).eval} else cd) =
    (cms.map (fun cd => if slotEq cd.commitment q.commitment then
      {cd with setIndex := i, evals := arraySetD cd.evals j q.eval} else cd)).map u.data := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro cd _
  simp only [Function.comp_def,Rename.data,Rename.query,hc _ _]
  split <;> simp [map_setD]

theorem Rename.third (hx : u.x ≠ 0) (hc : u.Respects eqC)
    (h : pass3 slotEq qs pts sets index cms = .ok rows) :
    pass3 eqC (qs.map u.query) (pts.map u.scale) sets (index.map u.index) (cms.map u.data) =
      .ok (rows.map u.data) := by
  induction qs generalizing cms with
  | nil =>
    rw [pass3] at h
    cases h
    rfl
  | cons q qs ih =>
    rw [pass3] at h
    rw [List.map_cons,pass3]
    have hf : (index.map u.index).find? (fun p => eqC p.1 (u.query q).commitment) =
        (index.find? (fun p => slotEq p.1 q.commitment)).map u.index := by
      rw [List.find?_map]
      congr 2
      exact funext (fun _ => hc _ _)
    have hp : (pts.map u.scale).findIdx? (fun p => p == (u.query q).point) =
        pts.findIdx? (fun p => p == q.point) := u.find hx pts q.point
    rw [hp]
    cases hi : pts.findIdx? (fun p => p == q.point) with
    | none => rw [hi] at h; contradiction
    | some i =>
      rw [hi] at h
      dsimp only at h ⊢
      rw [hf]
      cases hu : index.find? (fun p => slotEq p.1 q.commitment) with
      | none => rw [hu] at h; contradiction
      | some e =>
        obtain ⟨ref,keys⟩ := e
        rw [hu] at h
        simp only [Option.map_some,Rename.index] at h ⊢
        split at h
        · contradiction
        rename_i hk
        rw [ite_eq_right hk]
        cases hv : sets.find? (fun e => e.1 == keys) with
        | none => rw [hv] at h; contradiction
        | some v =>
          obtain ⟨set,id⟩ := v
          rw [hv] at h
          dsimp only at h ⊢
          cases hj : set.findIdx? (fun j => j == i) with
          | none => rw [hj] at h; contradiction
          | some j =>
            rw [hj] at h
            dsimp only at h ⊢
            rw [Rename.writes hc]
            exact ih h

theorem Rename.allocate (u : Rename G) (cms : List (Data Nat)) :
    (cms.map u.data).map (fun cd =>
      {cd with evals := arrayReplicate cd.pointIndices.size (0 : Fr r)}) =
    (cms.map (fun cd =>
      {cd with evals := arrayReplicate cd.pointIndices.size (0 : Fr r)})).map u.data := by
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  intro cd _
  simp only [Function.comp_def,Rename.data,map_replicate,u.zero]

theorem Rename.groups (u : Rename G) (sets : List (List Nat × Nat)) (pts : List (Fr r)) :
    (sets.map (fun e => (e.1.filterMap (fun i => listAt (pts.map u.scale) i)).toArray)).toArray =
    (sets.map (fun e => (e.1.filterMap (fun i => listAt pts i)).toArray)).toArray.map
      (Array.map u.scale) := by
  simp only [List.map_toArray,List.map_map,Function.comp_def,List.map_filterMap,map_at]

theorem Rename.construct (hx : u.x ≠ 0) (hc : u.Respects eqC)
    {queries : Array (Query Nat)} {cm : Array (Data Nat)} {ps : Array (Array (Fr r))}
    (h : constructIntermediateSets slotEq queries = .ok (cm,ps)) :
    constructIntermediateSets eqC (queries.map u.query) =
      .ok (cm.map u.data,ps.map (Array.map u.scale)) := by
  unfold constructIntermediateSets at h ⊢
  obtain ⟨⟨pts,cms⟩,hfirst,hrest⟩ := except_bind_ok h
  dsimp only at hrest
  have hr := Rename.first hx hc hfirst
  rw [Array.toList_map]
  simp only [List.map_nil] at hr
  rw [hr]
  have hh := Rename.second u cms [] []
  simp only [List.map_nil] at hh
  cases hsecond : pass2 cms [] [] with
  | mk index sets =>
    rw [hsecond] at hrest hh
    dsimp only at hrest hh
    obtain ⟨rows,hthird,hend⟩ := except_bind_ok hrest
    cases hend
    simp only [Bind.bind, Except.bind,hh,Rename.allocate,Rename.third hx hc hthird,
      List.map_toArray,Rename.groups u sets pts]
    rfl

#assert_axioms Rename.construct [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
