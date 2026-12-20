import Midfall.Compiler.Coverage.Flow.PcsRetrieval

/-! Every row is collision-free and the checked zero challenge forces a multi-point set. -/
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


variable {ps : List (List Int)} {xs : List Int}

theorem Frame.repeat (h : Frame v n a cs k cfg l) :
    ¬ (keys (runRows (schedule v a cs) l)).Nodup := by
  intro hd
  apply h.multiple
  rw [← Pcs.logical_order h.initial,Pcs.order,List.map_map]
  rw [keys,runRows,List.map_map] at hd
  exact Pcs.sub_inj _ hd (fun _ hx _ hy he => (Pcs.tags_equal h.available hx hy).mpr he)

theorem duplicate (hd : ¬(keys qs).Nodup) :
    ∃ c ∈ keys qs, 1 < (onKey qs c).length := by
  induction qs with
  | nil => exact (hd List.nodup_nil).elim
  | cons u us ih =>
    by_cases hm : u.comm ∈ keys us
    · refine ⟨u.comm,List.mem_cons_self,?_⟩
      have hw : 0 < (onKey us u.comm).length := by
        obtain ⟨p,hp,he⟩ := List.mem_map.mp hm
        exact List.length_pos_of_mem (Pcs.onKey_mem.mpr ⟨hp,he⟩)
      rw [onKey,List.filter_cons,ite_eq_left BEq.rfl,List.length_cons]
      exact Nat.succ_lt_succ hw
    · obtain ⟨c,hc,hn⟩ := ih (fun hx => hd (List.nodup_cons.mpr ⟨hm,hx⟩))
      refine ⟨c,List.mem_cons_of_mem _ hc,?_⟩
      have he : (u.comm == c) ≠ true := fun he => hm ((eq_of_beq he).symm ▸ hc)
      rw [onKey,List.filter_cons,ite_eq_right he]
      exact hn

theorem Stream.real (h : Stream v l qs) {p : List Nat × Nat} (hp : p ∈ Pcs.build (rows qs)) :
    ∃ b ∈ rows qs, Pcs.key b = p.1 := by
  have hh := Pcs.table (t := []) (rows qs) ⟨by simp⟩ (Pcs.fits h.unique).bounded
  have hm := (hh.2.2 _).mp (List.mem_map_of_mem (f := Prod.fst) hp)
  exact List.mem_map.mp (hm.resolve_right (by simp))

theorem Stream.noCollisions (h : Stream v l qs) (hm : Matches qs ps) (hx : xs ∈ ps) :
    (xs.map (Pcs.point v)).Nodup := by
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨a,ha⟩ := (Pcs.catalog _).all (k := i) (hm.size ▸ hi)
  obtain ⟨b,hb,hk⟩ := h.real ha
  obtain ⟨_,hr,hat⟩ := hm.get _ ha
  rw [List.getElem?_eq_getElem hi] at hat
  rw [Option.some.inj hat]
  apply h.retrieved hr
  rw [← hk]
  have hd := (Pcs.fits h.unique).distinct b hb
  exact (key_perm hd).nodup_iff.mpr hd

theorem Stream.nontrivial (h : Stream v l qs) (hm : Matches qs ps) (hd : ¬(keys qs).Nodup) :
    ∃ xs ∈ ps, 1 < xs.length := by
  obtain ⟨c,hc,hl⟩ := duplicate hd
  have hb : row qs c ∈ rows qs := List.mem_map_of_mem ((Pcs.first_mem _ _).mpr hc)
  have hn := (h.indexed hb).2
  obtain ⟨xs,hr,hx⟩ := hm.get _ (((numbered _).same _).mp hn)
  refine ⟨xs,List.mem_of_getElem? hx,?_⟩
  rw [← List.Forall₂.length_eq hr,(key_perm ((Pcs.fits h.unique).distinct _ hb)).length_eq]
  simp only [row,List.length_map]
  exact hl

#assert_axioms Stream.nontrivial [propext, Classical.choice, Quot.sound] native []
#assert_axioms Stream.noCollisions [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
