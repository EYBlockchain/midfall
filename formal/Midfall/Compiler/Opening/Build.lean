import Midfall.Compiler.Opening.EvalSets

/-!
Symbolic `buildQ` uses exactly the native cardinality sort, including
the original index as tie-breaker. The output records both the point
sets and their weighted evaluations.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)


abbrev Sets := Array (Array FrR)

def order (ps : Sets) : List Nat :=
  MultiPrepare.sortById (fun i => ((ps.getD i #[]).size,i)) (List.range ps.size)

def select {α : Type} (ids : List Nat) (xs : Array α) : Array α :=
  (ids.filterMap (fun i => xs[i]?)).toArray

theorem select_map {α β : Type} (ids : List Nat) (xs : Array α) (f : α → β) :
    select ids (xs.map f) = (select ids xs).map f := by
  simp only [select,List.map_toArray,List.map_filterMap,Array.getElem?_map]

theorem order_map (ps : Sets) (f : FrR → FrR) :
    order (ps.map (Array.map f)) = order ps := by
  unfold order
  rw [Array.size_map]
  congr 1
  funext i
  have hh := map_default (Array.map f) ps i #[]
  rw [Array.map_empty] at hh
  rw [hh,Array.size_map]

def commitment (lin : Point) (w : List Term) (b : Bucket) : Point :=
  combinePoints (b.toList.map (fun d => pointOf lin d.commitment)) w

structure Joint where
  commitments : Array Point
  evaluations : Array (Array Term)
  sets : Sets

def build (lin : Point) (w : List Term) (bs : Buckets) (ps : Sets) : Option Joint := do
  let ys ← bs.toList.mapM (evalsProduct w)
  let ids := order ps
  pure ⟨(select ids bs).map (commitment lin w), select ids ys.toArray, select ids ps⟩

variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
variable {ι : Inputs G} {u : Rename G} {lin : Point} {w : List Term}
  {bs : Buckets} {ps : Sets} {cm : Array (Data Nat)} {z : Joint}

def represents (ι : Inputs G) (u : Rename G) (w : List Term) (b : Bucket) : Msm G :=
  msmInnerProduct (b.map (asMsm u)) (w.map (Term.eval ι.scalar)).toArray

theorem Basis.represents (hb : Basis ι u lin) (b : Bucket) (w : List Term) :
    Denotes (Opening.represents ι u w b) (sumPoint ι (commitment lin w b)) := by
  apply inner_msm
  rw [Array.toList_map]
  exact hb.each b.toList

def Relates (ι : Inputs G) (ms : Array (Msm G)) (xs : Array Point) : Prop :=
  List.Forall₂ (fun m p => Denotes m (sumPoint ι p)) ms.toList xs.toList

theorem Basis.relates (hb : Basis ι u lin) (bs : Buckets) (w : List Term) :
    Relates ι (bs.map (Opening.represents ι u w)) (bs.map (commitment lin w)) := by
  rw [Relates,Array.toList_map,Array.toList_map]
  generalize bs.toList = xs
  induction xs with
  | nil => exact .nil
  | cons b bs ih => exact .cons (hb.represents b w) ih

theorem push_step {α : Type} {n : Nat}
    {step : Tables G → Data G → Except Fault (Tables G)}
    {f : Tables G → Except Fault α} {z : Except Fault α}
    (h : (cm.map u.data).toList.foldlM nativePush
      (arrayReplicate n #[],arrayReplicate n #[]) = .ok (tables u bs))
    (e : ∀ st cd, step st cd = nativePush st cd)
    (k : f (tables u bs) = z) :
    ((cm.map u.data).toList.foldlM step
      (arrayReplicate n #[],arrayReplicate n #[]) >>= f) = z := by
  rw [show step = nativePush from funext (fun st => funext (e st)),h]
  exact k

section Kzg

variable {G₂ Gₜ : Type} [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₂)] [Module (ZMod r) (Additive Gₜ)]
  [P : AdmissiblePairing G G₂ Gₜ]

set_option maxHeartbeats 1000000 in
theorem Basis.build (hb : Basis ι u lin)
    (fc : FieldConsts FrR) (x1 : FrR) (hbs : bs = buckets cm ps.size)
    (hw : truncatedPowers fc.numBits x1 (most bs) = w.map (Term.eval ι.scalar))
    (hz : Opening.build lin w bs ps = some z) :
    ∃ ms, MultiPrepare.buildQ (P := P) Features.solidity fc x1 (cm.map u.data)
          (ps.map (Array.map u.scale)) =
        .ok (ms,z.evaluations.map (fieldArray ι.scalar),z.sets.map (Array.map u.scale)) ∧
      Relates ι ms z.commitments := by
  obtain ⟨ys,hy,hout⟩ := Option.bind_eq_some_iff.mp hz
  cases hout
  refine ⟨_,?_,hb.relates (select (order ps) bs) w⟩
  have hp := hb.populate cm ps.size
  rw [← hbs] at hp
  have he := hb.all_evals hy
  unfold MultiPrepare.buildQ
  simp only [Array.size_map]
  refine push_step hp ?_ ?_
  · intro st cd
    obtain ⟨l,c,i,ids,es⟩ := cd
    cases c <;> rfl
  dsimp only [tables]
  have hm {α : Type} (f : Data Nat → α) :
      ((bs.map (Array.map f)).toList.map (·.size)).foldl max 0 = most bs := most_map _ _
  have hs := order_map ps u.scale
  unfold order at hs
  rw [Array.size_map] at hs
  simp only [hm,ge_iff_le,le_refl,ite_true,show Features.solidity.truncatedChallenges = true
    from rfl, hw,hs]
  rw [Array.toList_map,he]
  dsimp only [Bind.bind,Except.bind,Pure.pure,Except.pure]
  rw [← select_map,← select_map,← select_map,Array.map_map,List.map_toArray (l := ys)]
  rfl

#assert_axioms Basis.build [propext, Classical.choice, Quot.sound] native []

end Kzg

end Midfall.CheckedGenerator.Opening
