import Midfall.Compiler.Coverage.Flow.PcsRotations
import Midfall.Compiler.Coverage.Pcs.RotationMem

/-! Signed support of emitted rotations and strict ordering of the compiler set. -/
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


open Opening (Bucket Buckets)
variable {bs bs' : List (List CommitmentEntry)} {es : List CommitmentEntry} {e₀ : CommitmentEntry}
    {init : List (List CommitmentEntry)} {srcSets out : Generator.IntermediateSets}
    {ps : List (List Int)} {ord m : List Nat}

open Vm.Execution (plus times)
open Opening (Point)
variable {lin : Point} {weights : List Vm.Term} {cols : List ColumnData}

open Pcs.Render (rotations rotations_mem insert_mem)
variable {rot₀ : Int} {rotList : List Int}

abbrev Small (i : Int) : Prop := -(2^31 : Int) ≤ i ∧ i ≤ 32767

theorem active_small (h : Initial v n a cs) (hm : rot₀ ∈ active (schedule v a cs)) :
    Small rot₀ := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hm
  rw [slot_rotation]
  simp only [Streams.pcs,List.mem_append,List.mem_map,List.mem_flatten,List.mem_singleton] at hz
  rcases hz with ((((((⟨q,hq,rfl⟩|⟨q,hq,rfl⟩)|⟨_,⟨i,_,rfl⟩,hx⟩)|⟨_,⟨⟨i,j⟩,_,rfl⟩,hx⟩)|
    ⟨_,_,rfl⟩)|⟨q,hq,rfl⟩)|⟨_,_,rfl⟩)|rfl
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hq
    have hq := h.dimensions.rotations x hx
    change Small x.2.int
    unfold Small
    omega
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    have hh : columnSite x ∈ v.cs.instanceQueries.toList.map columnSite := List.mem_map_of_mem hx
    rw [h.key.queries.inputs] at hh
    simp only [List.mem_cons,List.not_mem_nil,or_false,columnSite,Prod.mk.injEq] at hh
    change Small x.2.int
    unfold Small
    omega
  · simp only [Streams.zSources,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with (rfl|rfl)|hx
    · exact show Small 0 by decide
    · exact show Small 1 by decide
    split at hx
    · rw [List.mem_singleton] at hx
      subst z
      have hb := h.dimensions.blind.2
      change Small (-((a:Int)+1))
      unfold Small
      omega
    · contradiction
  · simp only [Streams.lSources,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,
      List.mem_map] at hx
    rcases hx with (rfl|⟨_,_,rfl⟩)|rfl|rfl <;> simp only [PcsQuerySource.rotation] <;> decide
  · exact show Small 0 by decide
  · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hq).1
    change Small x.2.int
    rw [(h.key.queries.fixed x hx).2.2]
    decide
  · exact show Small 0 by decide
  · exact show Small 0 by decide

theorem Specs.small (h : Specs v n a cs k cfg l)
    (hp : Pcs.Planned l.meta_ l.data out bs)
    (hr : rot₀ ∈ rotations out) : Small rot₀ := by
  obtain ⟨_,hw,ht⟩ := rotations_mem.mp hr
  exact active_small h.initial (h.active_rotation hp hw ht)

theorem insert_ordered (a : Int) (h : rotList.Pairwise (· < ·)) :
    (btreeSetInsert intCmp a rotList).Pairwise (· < ·) := by
  induction rotList with
  | nil => simp [btreeSetInsert]
  | cons b bs ih =>
    rw [btreeSetInsert.eq_2,intCmp]
    by_cases hab : a < b
    · rw [ite_eq_left hab]
      refine List.pairwise_cons.mpr ⟨?_,h⟩
      intro c hc
      rcases List.mem_cons.mp hc with rfl|hc
      · exact hab
      · exact hab.trans ((List.pairwise_cons.mp h).1 _ hc)
    · rw [ite_eq_right hab]
      by_cases hne : (a == b) = true
      · rw [ite_eq_left hne];exact h
      · rw [ite_eq_right hne]
        obtain ⟨ht,hs⟩ := List.pairwise_cons.mp h
        refine List.pairwise_cons.mpr ⟨?_,ih hs⟩
        intro c hc
        rcases (Pcs.Render.insert_mem ..).mp hc with rfl|hc
        · have : c ≠ b := fun he => hne (beq_iff_eq.mpr he)
          omega
        · exact ht c hc

theorem rot_ordered (out : Generator.IntermediateSets) : (rotations out).Pairwise (· < ·) := by
  suffices ∀ xs ys : List Int, ys.Pairwise (· < ·) →
      (xs.foldl (fun t x => btreeSetInsert intCmp x t) ys).Pairwise (· < ·) from
    this _ [] .nil
  intro xs
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih => exact fun _ h => ih _ (insert_ordered a h)

theorem rotations_nd (out : Generator.IntermediateSets) : (rotations out).Nodup :=
  (rot_ordered out).imp (fun hh => ne_of_lt hh)

#assert_axioms Specs.small [propext, Classical.choice, Quot.sound] native []
#assert_axioms rotations_nd [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
