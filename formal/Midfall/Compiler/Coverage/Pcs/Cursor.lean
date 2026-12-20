import Midfall.Compiler.Coverage.Pcs.PassCode

/-! Exact MSM cursor accounting, including omitted identities and expanded linearization terms. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
namespace Render

variable {s : IntermediateSets} {m : ConstraintSystemMeta} {d : Data}
  {w : VerifierMemoryLayout} {bs : Grouping} {cs : List CommitmentEntry}
  {i j : Nat} {r : Int} {ps : List Int} {p : Pass} {a : Cursor} {tr : Bool}

private theorem counted {α : Type} {f : Cursor → α → Cursor}
    (hs : ∀ a x, (f a x).1 = a.1 + 1) (xs : List α) (a : Cursor) :
    (xs.foldl f a).1 = a.1 + xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,ih,hs,List.length_cons]
    omega

def cost (m : ConstraintSystemMeta) (d : Data) (e : CommitmentEntry) : Nat :=
  if ecPointBeq e.comm g1Identity then 0
  else if ecPointBeq e.comm (linearizationComm d) then linearizationTermCount m
  else 1

theorem step_cursor (m : ConstraintSystemMeta) (d : Data) (p : Pass) (j : Nat)
    (a : Cursor) (c : Nat × CommitmentEntry) :
    (step m d p j a c).1 = a.1 + cost m d c.2 := by
  unfold step cost
  split
  · rfl
  dsimp only
  split
  · rw [counted (f := selected d p _) (fun _ _ => rfl),
      counted (f := limb m p _) (by intro a i; unfold limb; dsimp only; split <;> rfl)]
    simp [linearizationTermCount,enumIdx,Nat.add_assoc]
  · rfl

private theorem count_enum {α : Type} {f : Cursor → Nat × α → Cursor}
    {g : Nat → α → Nat} (hs : ∀ a i x, (f a (i,x)).1 = g a.1 x)
    (xs : List (Nat × α)) (a : Cursor) :
    (xs.foldl f a).1 = (xs.map Prod.snd).foldl g a.1 := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨i,x⟩ := x
    rw [List.foldl_cons,ih,hs]
    rfl

theorem group_count (m : ConstraintSystemMeta) (d : Data) (p : Pass)
    (a : Cursor) (t : Nat × List CommitmentEntry) :
    (group m d p a t).1 = (t.2.map (cost m d)).foldl (· + ·) a.1 := by
  rw [List.foldl_map,← enum t.2]
  exact count_enum (f := step m d p t.1) (fun a i c => step_cursor _ _ _ _ a (i,c))
    (enumIdx t.2) a

theorem group_cursor (m : ConstraintSystemMeta) (d : Data) (p : Pass)
    (j : Nat) (cs : List CommitmentEntry) :
    (group m d p (0,[]) (j,cs)).1 = qComTermsForSet m d cs :=
  group_count _ _ _ _ _

def terms (m : ConstraintSystemMeta) (d : Data) (e : CommitmentEntry) : Option Nat :=
  if ecPointBeq e.comm g1Identity then none
  else some (if ecPointBeq e.comm (linearizationComm d) then linearizationTermCount m else 1)

theorem count_filter (m : ConstraintSystemMeta) (d : Data) (cs : List CommitmentEntry) (k : Nat) :
    (cs.map (cost m d)).foldl (· + ·) k = (cs.filterMap (terms m d)).foldl (· + ·) k := by
  induction cs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldl_cons,ih,List.filterMap_cons]
    unfold terms cost
    split <;> rfl

theorem groups_count (m : ConstraintSystemMeta) (d : Data) (p : Pass)
    (ls : List (Nat × List CommitmentEntry)) (a : Cursor) :
    (ls.foldl (group m d p) a).1 =
      (((ls.map Prod.snd).flatMap id).filterMap (terms m d)).foldl (· + ·) a.1 := by
  induction ls generalizing a with
  | nil => rfl
  | cons z zs ih =>
    rw [List.foldl_cons,ih,group_count,count_filter,List.map_cons,List.flatMap_cons,
      List.filterMap_append,List.foldl_append]
    rfl

theorem materialize_cursor (m : ConstraintSystemMeta) (d : Data)
    (w : VerifierMemoryLayout) (bs : Grouping) :
    (materialize m d w bs).1 + 1 = (finalMsmShape m d bs).terms := by
  rw [materialize,groups_count,enum]
  rfl

end Render

end Pcs


#assert_axioms Pcs.Render.step_cursor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.group_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.group_cursor [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.count_filter [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.groups_count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.materialize_cursor [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
