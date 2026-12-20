import Midfall.Compiler.Opening.Basis

/-!
Static bucket population in native `buildQ` order. Every push and each
out-of-range no-op agrees with `arraySetD`. The panic guard compares
maxima of identical bucket lengths.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)


abbrev Bucket := Array (Data Nat)
abbrev Buckets := Array Bucket
abbrev Tables (G : Type) := Array (Array (Msm G)) × Array (Array (Array FrR))

def appendAt {α : Type} (xs : Array (Array α)) (i : Nat) (x : α) : Array (Array α) :=
  arraySetD xs i ((xs.getD i #[]).push x)

def pushData (bs : Buckets) (d : Data Nat) : Buckets := appendAt bs d.setIndex d

def buckets (cm : Array (Data Nat)) (n : Nat) :=
  cm.toList.foldl pushData (arrayReplicate n (#[] : Bucket))

def most {α : Type} (xs : Array (Array α)) : Nat :=
  (xs.toList.map (·.size)).foldl max 0

theorem map_default {α β : Type} (f : α → β) (xs : Array α) (i : Nat) (x : α) :
    (xs.map f).getD i (f x) = f (xs.getD i x) := by
  rw [Array.getD_eq_getD_getElem?,Array.getD_eq_getD_getElem?,Array.getElem?_map]
  cases xs[i]? <;> rfl

theorem map_appendAt {α β : Type} (f : α → β) (xs : Array (Array α)) (i : Nat) (x : α) :
    (appendAt xs i x).map (Array.map f) = appendAt (xs.map (Array.map f)) i (f x) := by
  have hh := map_default (Array.map f) xs i #[]
  rw [Array.map_empty] at hh
  rw [appendAt,appendAt,map_setD,hh,Array.map_push]

theorem most_map {α β : Type} (f : α → β) (xs : Array (Array α)) :
    most (xs.map (Array.map f)) = most xs := by
  simp only [most,Array.toList_map,List.map_map,Function.comp_def,Array.size_map]

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {ι : Inputs G} {u : Rename G} {lin : Point}

def asMsm (u : Rename G) (d : Data Nat) : Msm G :=
  (materialize (u.data d)).toOption.getD MSMKZG.init

def asEvals (u : Rename G) (d : Data Nat) : Array FrR := (u.data d).evals

def tables (u : Rename G) (bs : Buckets) : Tables G :=
  (bs.map (Array.map (asMsm u)), bs.map (Array.map (asEvals u)))

def nativePush (st : Tables G) (cd : Data G) : Except Fault (Tables G) := do
  let ts ← cd.commitment.asTerms
  let m := assemble MSMKZG.init ts.toList (termLabels cd ts.size).toList
  pure (appendAt st.1 cd.setIndex m,appendAt st.2 cd.setIndex cd.evals)

theorem Basis.asMsm (hb : Basis ι u lin) (d : Data Nat) :
    Denotes (Opening.asMsm u d) (sumPoint ι (pointOf lin d.commitment)) := by
  obtain ⟨_,hm,he⟩ := hb.materialize d
  rw [Opening.asMsm,hm]
  exact he

theorem Basis.push (hb : Basis ι u lin) (bs : Buckets) (d : Data Nat) :
    nativePush (tables u bs) (u.data d) = .ok (tables u (pushData bs d)) := by
  obtain ⟨m,hm,_⟩ := hb.materialize d
  unfold Opening.materialize at hm
  obtain ⟨ts,ht,hend⟩ := LoweringV3.except_bind_ok hm
  cases hend
  have hp : Opening.asMsm u d =
      assemble MSMKZG.init ts.toList (termLabels (u.data d) ts.size).toList := by
    rw [Opening.asMsm,Opening.materialize,hm]; rfl
  rw [nativePush,ht,tables,tables,pushData,map_appendAt,map_appendAt,hp]
  rfl

theorem Basis.fold (hb : Basis ι u lin) (bs : Buckets) (ds : List (Data Nat)) :
    (ds.map u.data).foldlM nativePush (tables u bs) =
      .ok (tables u (ds.foldl pushData bs)) := by
  induction ds generalizing bs with
  | nil => rfl
  | cons d ds ih =>
    rw [List.map_cons,List.foldlM_cons,hb.push,List.foldl_cons]
    exact ih _

theorem Basis.populate (hb : Basis ι u lin) (cm : Array (Data Nat)) (n : Nat) :
    (cm.map u.data).toList.foldlM nativePush (arrayReplicate n #[],arrayReplicate n #[]) =
      .ok (tables u (buckets cm n)) := by
  have h := hb.fold (arrayReplicate n #[]) cm.toList
  rw [tables,map_replicate,map_replicate,Array.map_empty,Array.map_empty] at h
  rw [Array.toList_map]
  exact h

theorem Basis.each (hb : Basis ι u lin) (ds : List (Data Nat)) :
    List.Forall₂ (fun m p => Denotes m (sumPoint ι p))
      (ds.map (Opening.asMsm u)) (ds.map (fun d => pointOf lin d.commitment)) := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih => exact .cons (hb.asMsm _) ih

#assert_axioms Basis.populate [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
