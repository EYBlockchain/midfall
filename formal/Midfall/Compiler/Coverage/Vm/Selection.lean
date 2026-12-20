import Midfall.Compiler.Coverage.Vm.Manifest

/-! Model the optimizer's two enumerations. For an arbitrary selected subset of gates, every callback index is valid, points to the original gate, and expands in source order, irrespective of the knapsack heuristic. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Trace

variable {q : QuotientProgramPlan} {items : List QuotientProgramItem}
  {p : QuotientProgramItem} {i : QuotientIdentity} {ids : List QuotientIdentity}
  {n k j : Nat}


abbrev Numbered := QuotientIdentity × Nat

def picked (ids : List QuotientIdentity) (sel : List Nat) :=
  ids.zipIdx.filter (fun p => sel.contains p.2)

def table (ids : List QuotientIdentity) (sel : List Nat) :=
  (picked ids sel).zipIdx.map (fun p => (p.1.2, p.2))

def callbacks (ids : List QuotientIdentity) (sel : List Nat) :=
  (picked ids sel).map Prod.fst

def decideItem (ids : List QuotientIdentity) (sel : List Nat) (p : Numbered) :
    QuotientProgramItem :=
  match (table ids sel).lookup p.2 with
  | some n => .nativeIdentity n
  | none => .identity p.1

def gates (ids : List QuotientIdentity) (sel : List Nat) :=
  ids.zipIdx.map (decideItem ids sel)

variable {sel : List Nat} {z : Numbered}

theorem count (ids : List QuotientIdentity) (sel : List Nat) :
    (callbacks ids sel).length ≤ ids.length := by
  rw [callbacks,List.length_map,picked]
  exact (List.length_filter_le ..).trans (by simp)

theorem selected (hz : z ∈ ids.zipIdx) (h : (table ids sel).lookup z.2 = some n) :
    (callbacks ids sel)[n]? = some z.1 := by
  obtain ⟨⟨a,k⟩,ha,he⟩ := List.mem_map.mp (Vm.Execution.lookup_mem h)
  obtain ⟨hk,hn⟩ := Prod.mk.inj he
  change k = n at hn
  subst k
  obtain ⟨_,hb,hx⟩ := List.mem_zipIdx ha
  rw [Nat.zero_add] at hb
  have hs : a = (picked ids sel)[n] := by simpa using hx
  have hm : a ∈ ids.zipIdx := (List.mem_filter.mp
    (show a ∈ picked ids sel by rw [hs]; exact List.getElem_mem _)).1
  have hd : (ids.zipIdx.map Prod.snd).Nodup := by
    rw [List.zipIdx_map_snd,← List.range_eq_range']
    exact List.nodup_range
  cases List.inj_on_of_nodup_map hd hm hz hk
  rw [callbacks,List.getElem?_map,List.getElem?_eq_getElem hb,← hs]
  rfl

theorem callback (h : q.nativeIdentities = callbacks ids sel) (hz : z ∈ ids.zipIdx) :
    legal q (decideItem ids sel z) ∧ Vm.expandItem q (decideItem ids sel z) = [z.1] := by
  rw [decideItem]
  cases he : (table ids sel).lookup z.2 with
  | none => exact ⟨trivial,rfl⟩
  | some n =>
    have hg := selected hz he
    rw [← h] at hg
    exact ⟨(List.getElem?_eq_some_iff.mp hg).choose,by simp [Vm.expandItem,hg]⟩

theorem singletons {A B : Type} (f : A → B) (xs : List A) :
    xs.flatMap (fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,List.map_cons,ih]; rfl

theorem expanded (h : q.nativeIdentities = callbacks ids sel) :
    (∀ p ∈ gates ids sel, legal q p) ∧
    (gates ids sel).flatMap (Vm.expandItem q) = ids := by
  constructor
  · intro p hp
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
    exact (callback h hz).1
  · rw [gates,List.flatMap_map]
    have he : ids.zipIdx.flatMap (fun a => Vm.expandItem q (decideItem ids sel a)) =
        ids.zipIdx.flatMap (fun z => [z.1]) := by
      apply List.flatMap_congr
      intro z hz
      exact (callback h hz).2
    rw [he,singletons Prod.fst]
    exact List.zipIdx_map_fst _ _

theorem numbered_position (ids : List QuotientIdentity) (sel : List Nat)
    (hp : p ∈ gates ids sel) :
    ∃ z ∈ ids.zipIdx, p = decideItem ids sel z := by
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
  exact ⟨q,hq,rfl⟩

end Trace

end Qvm

#assert_axioms Qvm.Trace.count [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.selected [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.callback [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.singletons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.expanded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Trace.numbered_position [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

