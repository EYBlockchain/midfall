import Midfall.Compiler.Coverage.WriteMap
import Midfall.Compiler.Coverage.LowerStreams

/-! The four query tables are brought into evaluation order without collisions. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
namespace Allocation

variable {f : Nat → Cell} {start : Nat} {s : Streams}
  {st out : DataEvalSlots} {xs ys : List EvalRead}

structure Fresh (s : Streams) : Prop where
  instances : (s.committed.map QueryKey.tuple).Nodup
  advice : (s.adviceQ.map QueryKey.tuple).Nodup
  fixed : (s.ordinary.map QueryKey.tuple).Nodup
  permutation : s.columns.Nodup

theorem fresh_queries {v : Key} {a n : Nat} {cs : Array Nat} (hc : Initial v n a cs) :
    Fresh (schedule v a cs) := by
  have h := hc.key.queries
  refine ⟨?_,?_,?_,List.Nodup.of_map _ h.distinct⟩
  · rw [hc.key.committed]; simp
  · simp only [schedule,List.map_map]
    exact h.unique
  · have hfix : ((schedule v a cs).fixedQ.map QueryKey.tuple).Nodup := by
      simp only [schedule,List.map_map]; exact h.separate
    exact hfix.sublist ((List.filter_sublist).map _)

def queries (s : Streams) :=
  s.committed.map EvalRead.committedInstance ++ s.adviceQ.map EvalRead.advice ++
    s.ordinary.map EvalRead.fixed ++ s.columns.map EvalRead.permutationCommon

def tables (s : Streams) (f : Nat → Cell) : DataEvalSlots :=
  { committedInstanceEvals := assign f 0 (s.committed.map QueryKey.tuple)
    adviceEvals := assign f s.committed.length (s.adviceQ.map QueryKey.tuple)
    fixedEvals := assign f (s.committed.length+s.adviceQ.length) (s.ordinary.map QueryKey.tuple)
    permutationEvals :=
      assign f (s.committed.length+s.adviceQ.length+s.ordinary.length) s.columns
    permutationZSlots := List.replicate s.sets (none,none,none)
    lookupSlots := s.chunks.map fun n => (none,List.replicate n none,none,none)
    trashcanSlots := List.replicate s.trash none }

def empty (s : Streams) : DataEvalSlots :=
  ⟨[],[],[],[],List.replicate s.sets (none,none,none),
    s.chunks.map fun n => (none,List.replicate n none,none,none),List.replicate s.trash none⟩

theorem query_walk (h : Fresh s) (f : Nat → Cell) :
    walk f 0 (empty s) (queries s) = .ok (tables s f) := by
  let t := tables s f
  have h1 := write_map (f := f) (start := 0) EvalRead.committedInstance QueryKey.tuple
    (fun xs => { empty s with committedInstanceEvals := xs }) (fun _ _ _ => rfl) _ h.instances
  have h2 := write_map (f := f) (start := s.committed.length) EvalRead.advice QueryKey.tuple
    (fun xs => { empty s with committedInstanceEvals := t.committedInstanceEvals, adviceEvals := xs })
    (fun _ _ _ => rfl) _ h.advice
  have h3 := write_map (f := f) (start := s.committed.length+s.adviceQ.length)
    EvalRead.fixed QueryKey.tuple (fun xs => {t with fixedEvals := xs,permutationEvals := []})
    (fun _ _ _ => rfl) _ h.fixed
  let _ := columns_lawful
  have h4 := write_map (f := f) (start := s.committed.length+s.adviceQ.length+s.ordinary.length)
    EvalRead.permutationCommon id (fun xs => {t with permutationEvals := xs}) (fun _ _ _ => rfl)
    s.columns (by simpa using h.permutation)
  rw [List.map_id] at h4
  rw [queries,List.append_assoc,List.append_assoc]
  change walk f 0 ({empty s with committedInstanceEvals := []}) _ = _
  rw [walk_append h1,List.length_map,Nat.zero_add]
  erw [walk_append (show walk f s.committed.length _ _ = .ok _ from h2),List.length_map]
  erw [walk_append (show walk f (s.committed.length+s.adviceQ.length) _ _ = .ok _ from h3),
    List.length_map]
  exact h4

end Allocation


#assert_axioms Allocation.fresh_queries [propext, Classical.choice, Quot.sound] native []
#assert_axioms Allocation.query_walk [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
