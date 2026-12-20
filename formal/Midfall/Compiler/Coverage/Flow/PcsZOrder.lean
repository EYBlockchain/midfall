import Midfall.Compiler.Coverage.Flow.PcsZRows

/-! Native permutation query construction and upstream permutation order. -/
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


variable (δ : Fr r)

theorem late {n i : Nat} (hi : i ∈ (List.range n).reverse.drop 1) : i+1 < n := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.drop_succ_cons,List.drop_zero,List.mem_reverse,List.mem_range] at hi
    omega

theorem Frame.z_agrees (h : Frame v n a cs k cfg l) :
    let s := schedule v a cs
    let c := collector v s l δ
    c.perm.queries v.domain a 1 0 =
      .ok (((Pcs.swept s (List.range s.sets)).map (emit v s l)).toArray) := by
  intro s c
  let f := emit v s l
  have hc : c.perm.sets.toList = l.data.permutationZEvals.map (zEval l) := h.z_sets δ
  have hs : c.perm.sets.size = s.sets := by
    rw [← Array.length_toList,hc,List.length_map,h.z_size]
  rw [Permutation.Evaluated.queries]
  dsimp only
  rw [hs]
  refine consume (over_indices (fun i => (Pcs.pair i).map f)
    (Array.length_toList.trans hs) ?_) ?_
  · intro i x hi
    have hlt : i < c.perm.sets.toList.length := (List.getElem?_eq_some_iff.mp hi).choose
    rw [Array.length_toList,hs] at hlt
    obtain ⟨p,hp⟩ := Pcs.bound (xs := l.data.permutationZComms) (hlt.trans_eq h.available.size.symm)
    rw [hc,List.getElem?_map] at hi
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp hi
    refine consume (at_mapped (h.z_comms δ) hp _) (consume (at_mapped (h.z_comms δ) hp _) ?_)
    rw [show (Pcs.pair i).map f = _ from z_pair s hp hz]
    rfl
  · refine consume (Pcs.mapped (f := fun i => [f (.permutationZ i .last)]) ?_) ?_
    · intro i hi
      have hlate := late hi
      have hlt : i < (schedule v a cs).sets := Nat.lt_of_succ_lt hlate
      obtain ⟨p,hp⟩ := Pcs.bound (xs := l.data.permutationZComms)
        (hlt.trans_eq h.available.size.symm)
      obtain ⟨z,hz⟩ := Pcs.bound (xs := l.data.permutationZEvals) (hlt.trans_eq h.z_size.symm)
      obtain ⟨w,hw⟩ := h.z_extra hlate hz
      refine consume (at_mapped hc hz _) (consume (at_mapped (h.z_comms δ) hp _) ?_)
      have eq := h.z_last hw hp hz
      simp only [zEval,hw,Option.map_some,f,s,eq]
      rfl
    · rw [Pcs.swept,Pcs.last_block,List.map_append,List.map_flatMap]
      simp only [← List.flatMap_def,Pcs.flat_single,List.map_map,Function.comp_def,
        f]
      apply congrArg Except.ok
      apply Array.toList_inj.mp
      simp

#assert_axioms Frame.z_agrees [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
