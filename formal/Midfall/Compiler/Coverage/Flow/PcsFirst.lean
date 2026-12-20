import Midfall.Compiler.Coverage.Flow.PcsLocate

/-! The native first pass yields exactly the compiler's first-seen commitment rows and rotations. -/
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


theorem Stream.update (h : Stream v l qs) (hpre : pre ⊆ qs) (hu : u ∈ qs)
    (hn : Pcs.site u ∉ pre.map Pcs.site) (tail : List (Opening.Query Nat)) :
    pass1 slotEq (back v l u :: tail) (pts v pre) ((rows pre).map (emptyCD l.data)) =
    pass1 slotEq tail (pts v (pre ++ [u])) ((rows (pre ++ [u])).map (emptyCD l.data)) := by
  rw [Opening.pass1_cons,h.seek hpre hu,h.locate hpre hu]
  by_cases hc : u.comm ∈ keys pre
  · rw [Pcs.pos_find hc,Pcs.rows_old hc,List.map_set]
    have hi : pos (keys pre) u.comm < ((rows pre).map (emptyCD l.data)).length := by
      rw [List.length_map,rows,List.length_map]; exact Pcs.pos_lt hc
    have hx : (row pre u.comm).2.1.contains (pos (rot pre) u.rotation) = false :=
      Bool.eq_false_iff.mpr fun he => Pcs.fresh_index hn (List.contains_iff_mem.mp he)
    simp only [rowAt _ hc,replace_eq_set _ _ hi,emptyCD,hx,
      Bool.false_eq_true,↓reduceIte,List.push_toArray]
    rfl
  · rw [(Pcs.pos_absent hc).1,Pcs.rows_new hc,List.map_append]
    rfl

theorem Stream.replay (h : Stream v l qs) (hpre : pre ⊆ qs) (hn : Pcs.Unique pre)
    (tail : List (Opening.Query Nat)) :
    pass1 slotEq (pre.map (back v l) ++ tail) [] [] =
    pass1 slotEq tail (pts v pre) ((rows pre).map (emptyCD l.data)) := by
  induction pre using List.reverseRecOn generalizing tail with
  | nil => rfl
  | append_singleton pre u ih =>
    rw [List.append_subset] at hpre
    rw [Pcs.Unique,List.map_append,List.map_singleton,List.nodup_append] at hn
    have hm : Pcs.site u ∉ pre.map Pcs.site := fun hc => hn.2.2 _ hc _ List.mem_cons_self rfl
    rw [List.map_append,List.map_singleton,List.append_assoc,List.singleton_append,ih hpre.1 hn.1]
    exact h.update hpre.1 (hpre.2 List.mem_cons_self) hm _

theorem Stream.first (h : Stream v l qs) :
    pass1 slotEq (qs.map (back v l)) [] [] = .ok (pts v qs,(rows qs).map (emptyCD l.data)) := by
  simpa [pass1] using h.replay (List.Subset.refl _) h.unique []

#assert_axioms Stream.first [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
