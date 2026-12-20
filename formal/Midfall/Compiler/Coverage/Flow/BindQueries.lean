import Midfall.Compiler.Coverage.Flow.BindWords

/-! Total and ordered query resolution for a one-instance plan. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000

open PlanNew (pn)
open Vm (Term)
open Direct (Slot)
open Direct.Structured (Inputs Bindings querySlots queryLayout load image bindings Bound)
open Allocation (tables)


namespace Bind
variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig}

structure Seated (v : Key) (n a : Nat) (cs : Array Nat) (k : Nat) (l : Vm.Plan) : Prop where
  init : Initial v n a cs
  placed : Vk.Relative.Located l.memory
  metadata : l.meta_ = (schedule v a cs).metadata.setNumPointSets k
  allocated : l.data = Allocation.result (schedule v a cs) l.vk l.memory

theorem Seated.frame (h : Seated v n a cs k l) :
    Vm.frame l = Qvm.input (schedule v a cs) l.vk l.memory k := by
  rw [Vm.frame,h.metadata,h.allocated]
  rfl

theorem Seated.resolved (h : Seated v n a cs k l) :
    ∀ u ∈ querySlots v.cs, (queryLayout l).resolve u = some ((queryLayout l).ptr u) := by
  intro u hu
  rw [queryLayout,h.frame,Direct.Layout.ptr]
  rcases Qvm.index h.init hu with ⟨j,hj⟩ | rfl
  · rw [Qvm.index_resolve hj]
    change Direct.wordAddress (Allocation.cells l.memory j) = some
      ((Direct.wordAddress (Allocation.cells l.memory j)).getD 0)
    rw [cell_addr h.placed]; rfl
  · rfl

def slotAt (l : Vm.Plan) (k : Nat → Int → Direct.Slot) (p : Nat × Int) : Vm.Term :=
  load ((queryLayout l).ptr (k p.1 p.2))

theorem segment_term {xs : List (Nat × Int)} (k : Nat → Int → Direct.Slot) {i : Nat}
    (h : xs.Nodup) (hm : Vk.Relative.Located l.memory)
    (ha : ∀ p : Nat × Int, (queryLayout l).resolve (k p.1 p.2) =
      (hashMapGet (Allocation.assign (Allocation.cells l.memory) i xs) p).bind Direct.wordAddress) :
    xs.map (slotAt l k) = run (term l.memory) i xs.length := by
  have hs := congrArg (List.map fun p => load (p.getD 0)) (segment h (cell_addr hm) i)
  rw [List.map_map,List.map_map,run_map] at hs
  simp only [Function.comp_def,Option.getD_some] at hs
  unfold slotAt Direct.Layout.ptr
  simp only [ha]
  exact hs

theorem ordinary (hi : Initial v n a cs) :
    (schedule v a cs).ordinary.map QueryKey.tuple =
      (v.cs.fixedQueries.toList.filter (Weights.ordinary v.cs)).map columnSite := by
  simp only [Streams.ordinary,schedule,List.filter_map,List.map_map]
  congr 1
  apply List.filter_congr
  intro q hq
  have hb := (hi.key.queries.fixed _ hq).2.1
  simp [Weights.ordinary,Coverage.site,QueryKey.new,hb]

theorem Seated.advice (h : Seated v n a cs k l) :
    v.cs.adviceQueries.toList.map (fun q => slotAt l Direct.Slot.advice (columnSite q)) =
      run (term l.memory) (schedule v a cs).committed.length (schedule v a cs).adviceQ.length := by
  have he := segment_term (l := l) Direct.Slot.advice (i := (schedule v a cs).committed.length)
    (Allocation.fresh_queries h.init).advice h.placed (by
      intro p; rw [queryLayout,h.frame]; rfl)
  rw [List.length_map,List.map_map] at he
  rw [show (schedule v a cs).adviceQ = v.cs.adviceQueries.toList.map Coverage.site from rfl,
    List.map_map] at he
  exact he

theorem Seated.fixed (h : Seated v n a cs k l) :
    (v.cs.fixedQueries.toList.filter (Weights.ordinary v.cs)).map
      (fun q => slotAt l Direct.Slot.fixed (columnSite q)) =
      run (term l.memory) ((schedule v a cs).committed.length+(schedule v a cs).adviceQ.length)
        (schedule v a cs).ordinary.length := by
  have he := segment_term (l := l) Direct.Slot.fixed
    (i := (schedule v a cs).committed.length+(schedule v a cs).adviceQ.length)
    (Allocation.fresh_queries h.init).fixed h.placed (by
      intro p; rw [queryLayout,h.frame]; rfl)
  rw [List.length_map,ordinary h.init,List.map_map] at he
  exact he

theorem Seated.committed (h : Seated v n a cs k l) :
    slotAt l Direct.Slot.instanceCol (0,0) = term l.memory 0 := by
  have he : (queryLayout l).resolve (.instanceCol 0 0) =
      (hashMapGet (Allocation.assign (Allocation.cells l.memory) 0
        ((schedule v a cs).committed.map QueryKey.tuple)) (0,0)).bind Direct.wordAddress := by
    rw [queryLayout,h.frame]
    rfl
  rw [h.init.key.committed] at he
  change (queryLayout l).resolve (.instanceCol 0 0) =
    Direct.wordAddress (Allocation.cells l.memory 0) at he
  unfold slotAt Direct.Layout.ptr
  rw [he,cell_addr h.placed]
  rfl

theorem Seated.public (h : Seated v n a cs k l) :
    slotAt l Direct.Slot.instanceCol (1,0) = load (pn l.memory.instanceEvalMptr) := by
  rw [slotAt,queryLayout,h.frame]
  rfl

#assert_axioms Seated.resolved [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seated.fixed [propext, Classical.choice, Quot.sound] native []

end Bind

end Midfall.CheckedGenerator.Coverage.Flow
