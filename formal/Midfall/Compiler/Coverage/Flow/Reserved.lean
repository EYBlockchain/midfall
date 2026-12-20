import Midfall.Compiler.Coverage.Flow.Cells

/-! Reorder the writes by physical address and prove pairwise separation. -/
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

theorem Reserved.prepend {a b n : Nat} {xs : List Cell} (h : Reserved (a+n) b xs)
    (hb : a+n ≤ b) : Reserved a b ((a,n)::xs) :=
  (Reserved.unit a n).join h (by omega) hb

namespace Site
variable (z : Site)

def low : List Cell :=
  [ (z.t,32),(z.t+32,32),(z.t+64,32),(z.t+96,32),(z.t+128,32)
  , (z.t+160,32),(z.t+192,32),(z.t+224,32),(z.t+256,32),(z.t+288,32)
  , (z.t+320,128),(z.t+448,128),(z.t+6432,32) ]

def high : List Cell :=
  cells (pointSlots z.a z.s.adv) ++ cells (pointSlots z.mult z.s.chunks.length) ++
    cells (pointSlots z.perm z.s.sets) ++ cells (groupSlots z.helper z.prod z.s.chunks) ++
    cells (pointSlots z.trash z.s.trash) ++ cells (pointSlots z.quotient z.s.quotient)

def packed := z.low ++ cells (fieldSlots .eval z.evals z.s.evals.length) ++ z.high

theorem low_ok : Reserved z.t z.evals z.low := by
  unfold low evals
  iterate 12
    refine Reserved.prepend ?_ (by omega)
  exact (Reserved.unit (z.t+6432) 32).expand (by omega) (by omega)

theorem high_ok : Reserved z.a z.edge z.high := by
  rw [← z.edge_eq]
  unfold high quotient trash prod helper perm mult
  refine Reserved.join ?_ (points_free _ _) (by omega) (by omega)
  refine Reserved.join ?_ (points_free _ _) (by omega) (by omega)
  refine Reserved.join ?_ (groups_free _ _) (by omega) (by omega)
  refine Reserved.join ?_ (points_free _ _) (by omega) (by omega)
  exact (points_free _ _).join (points_free _ _) (by omega) (by omega)

theorem packed_ok : Reserved z.t z.edge z.packed := by
  have he : z.evals + 32*z.s.evals.length ≤ z.a := z.evals_le
  have h1 := z.low_ok
  have h2 := (fields_free z.evals z.s.evals.length).expand le_rfl he
  have h3 := z.high_ok
  have hx : z.t ≤ z.evals := by unfold evals; omega
  exact (h1.join h2 hx (by omega)).join h3 (by omega) (by unfold edge; omega)

theorem packed_perm : z.packed.Perm (cells z.all) := by
  apply List.perm_iff_count.mpr
  intro x
  simp only [all,trace,algebra,pcs,packed,low,high,cells_append,cells_cons,q_empty,owned,
    show cells [] = [] from rfl,List.count_append,List.count_cons,List.count_nil]
  omega

theorem reserve : Reserved (z.v+z.bytes) z.edge (cells z.all) :=
  (z.packed_ok.perm z.packed_perm).expand z.v_le le_rfl

end Site

#assert_axioms Site.reserve [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
