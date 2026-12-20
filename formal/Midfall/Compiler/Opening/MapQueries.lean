import Midfall.Compiler.Opening.Arguments

/-!
Transport the complete native query collector, including the filtered
fixed columns and the final linear query. There is exactly one proof,
so the seven-way outer zip has one row.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)

open Midfall.LoweringV3 (adviceQueryFn fixedQueryFn instanceQueryFn perProofQueries
  perProofQueries_parts except_bind_ok)
variable {G : Type} {u : Rename G}

def Collector.proof (c : Collector G) : Except Fault (List (Query G)) :=
  perProofQueries 1 c.vk c.x 0 c.committed c.inst c.advice c.adv c.perm c.lookup c.trash

def Collector.fixedQs (c : Collector G) :=
  (List.zip (List.range c.vk.cs.fixedQueries.size)
    c.vk.cs.fixedQueries.toList).filter (fun q => !c.vk.cs.hasSimpleSelectorCol q.2.1.index)

def Collector.fixedRows (c : Collector G) : Except Fault (List (Query G)) :=
  c.fixedQs.mapM (fixedQueryFn c.vk c.x c.fixed)

def Collector.common (c : Collector G) := c.sigma.queries c.vk.permutation c.x

theorem Collector.queries_eq (c : Collector G) :
    c.queries = (do
      let p ← c.proof
      let f ← c.fixedRows
      pure (p ++ f ++ c.common.toList ++ [c.lin]).toArray) := by
  unfold queries Verifier.collectQueries
  dsimp only
  simp only [List.zip_cons_cons,List.zip_nil_right,List.length_cons,List.length_nil,
    Nat.zero_add,List.range_one,List.mapM_cons,List.mapM_nil,pure_bind]
  rw [bind_assoc]
  simp only [pure_bind,List.flatten_cons,List.flatten_nil,List.append_nil]
  rfl

theorem Rename.queries (hl : u.label = sourceLabel) {c : Collector Nat} {qs : Array (Query Nat)}
    (h : c.queries = .ok qs) : (u.collector c).queries = .ok (qs.map u.query) := by
  rw [Collector.queries_eq] at h ⊢
  obtain ⟨p,hp,h1⟩ := except_bind_ok h
  obtain ⟨f,hf,h2⟩ := except_bind_ok h1
  cases h2
  refine ok_bind (u.proof hl c hp) ?_
  refine ok_bind (map_run u.query hf (fun _ _ h => u.fixed hl h)) ?_
  have he : (u.collector c).common = c.common.map u.query :=
    u.sigma hl c.sigma c.vk.permutation c.x
  rw [he,Array.toList_map,List.map_toArray,List.map_append,List.map_append,List.map_append,
    List.map_singleton]
  rfl

#assert_axioms Rename.queries [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
