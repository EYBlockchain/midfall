import Midfall.Compiler.Coverage.Flow.PcsWrites

/-! Recover the generator's zipped write sequence from each filtered native row. -/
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

namespace PcsProof

open PlanNew (pn)
open Vm.Execution (selectorSlot resultSlot)
open Direct.Structured (Bindings load)
open Midfall.LoweringV3 (readAlgebraQuotientCount)
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {l : Vm.Plan} {a n k : Nat} {v : Key} {cs : Array Nat} {s : Streams}
  {cfg : VerifierMemoryLayoutConfig} {B : Bindings} {δ : Fr r} {o : CertOut}
  {z : Site} {e : Weights.Openings (Fr r)} {i p : Nat}


attribute [local instance] Pcs.ecTest Pcs.ecLaw Allocation.columns_lawful
open Pcs (ref go consume)
open Midfall.LoweringV3 (adviceQueryFn fixedQueryFn instanceQueryFn)
variable {src : PcsQuerySource} {d : Data} {q : Column × Rotation} {j : Nat}


open Pcs (firsts pos keys rows row rot onKey)
open Midfall.LoweringV3 (findIdx?_congr listAt_eq_getElem listReplaceAt_eq_take_append_drop)
open constructIntermediateSets (pass1 pass2 pass3)
open Opening (slotEq)
variable {qs pre : List Generator.Query} {u : Generator.Query} {c c' : EcPoint}
    {rs : List Pcs.Row} {b : Pcs.Row}
noncomputable section


def prepare (d : Data) (b : Pcs.Row) : Opening.Data Nat :=
  {emptyCD d b with evals := arrayReplicate b.2.1.length 0}

def result (l : Vm.Plan) (rs : List Pcs.Row) (b : Pcs.Row) :=
  (b.2.1.zip b.2.2).foldl (applyPair l rs b) (prepare l.data b)

theorem pair_loop (l : Vm.Plan) (qs pre : List Generator.Query) (b : Pcs.Row)
    (cd : Opening.Data Nat) :
    pre.foldl (copy l qs b) cd =
    ((onKey pre b.1).map fun q => (pos (rot qs) q.rotation,q.eval)).foldl
      (applyPair l (rows qs) b) cd := by
  induction pre generalizing cd with
  | nil => rfl
  | cons u us ih =>
    rw [List.foldl_cons,ih,copy]
    by_cases he : b.1 = u.comm
    · simp only [onKey,he,List.filter_cons,BEq.rfl,↓reduceIte,List.map_cons,List.foldl_cons]
    · simp only [onKey,List.filter_cons,ite_eq_right (mt eq_of_beq he),
        ite_eq_right (mt eq_of_beq (Ne.symm he))]

theorem pair_result (l : Vm.Plan) (hb : b ∈ rows qs) :
    qs.foldl (copy l qs b) (prepare l.data b) = result l (rows qs) b := by
  rw [pair_loop]
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
  rw [result]
  simp only [row,List.zip_map']

theorem Stream.third (h : Stream v l qs) :
    pass3 slotEq (qs.map (back v l)) (pts v qs) (numbering (rows qs))
      ((rows qs).map (record l.data)) (((rows qs).map (emptyCD l.data)).map fun cd =>
        {cd with evals := arrayReplicate cd.pointIndices.size 0}) =
      .ok ((rows qs).map (result l (rows qs))) := by
  rw [List.map_map]
  have hf : Tagged l qs (prepare l.data) := fun _ _ => rfl
  refine Eq.trans ?_ (congrArg (Except.ok (ε := Fault))
    (List.map_congr_left fun b hb => pair_result l hb))
  exact h.updates hf (List.Subset.refl _)

theorem key_perm (hd : b.2.1.Nodup) : (Pcs.key b).Perm b.2.1 := by
  have hd' : (Pcs.key b).Nodup :=
    (Midfall.LoweringV3.btreeSetFromList_pairwise_lt_of_nodup _ hd).imp (fun h => Nat.ne_of_lt h)
  exact (List.perm_ext_iff_of_nodup hd' hd).mpr (fun _ => tree_mem _ _)

#assert_axioms Stream.third [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
