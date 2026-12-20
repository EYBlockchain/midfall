import Midfall.Compiler.Coverage.Flow.PcsBuckets

/-! Lock the compiler's reindexing to the native permutation, preserving full row contents. -/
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

def content (c : CommitmentEntry) := (c.comm,c.evals)

structure Reindex (srcSets out : Generator.IntermediateSets) : Prop where
  size : out.pointSets.length = srcSets.pointSets.length
  rows : ∀ j i : Nat, (sorting srcSets.pointSets)[j]? = some i → out.pointSets[j]? = srcSets.pointSets[i]?
  buckets : ∀ j i : Nat, (sorting srcSets.pointSets)[j]? = some i →
    (Pcs.atSet out.commitments j).map content =
      (Pcs.atSet srcSets.commitments i).map content

theorem same_bucket {cs : List CommitmentEntry}
    (h : List.Forall₂ (fun c c' => Pcs.update m c = .ok c') es cs)
    (hi : ∀ c ∈ es, ∃ k, m[c.setIndex]? = some k ∧ (k = j ↔ c.setIndex = i)) :
    (Pcs.atSet cs j).map content = (Pcs.atSet es i).map content := by
  induction h with
  | nil => rfl
  | @cons c c' es cs he _ ih =>
    obtain ⟨k,hk,hki⟩ := hi _ List.mem_cons_self
    cases Except.ok.inj (he.symm.trans (Pcs.update_ok hk))
    specialize ih (fun _ hx => hi _ (List.mem_cons_of_mem _ hx))
    have hb : (k == j) = (c.setIndex == i) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [beq_iff_eq] using hki
    unfold Pcs.atSet at ih ⊢
    rw [List.filter_cons,List.filter_cons,Pcs.replace,hb]
    split
    · rw [List.map_cons,List.map_cons,ih]; rfl
    · exact ih

theorem sort_matches (hb : Pcs.Bounded srcSets) (hs : sortSets srcSets = .ok out) :
    Reindex srcSets out := by
  let ord := sorting srcSets.pointSets
  have hp := permutation srcSets.pointSets
  obtain ⟨m,p,hm,hl,hr⟩ := Pcs.reordered (s := srcSets) hp
  obtain ⟨m',hm',_,he⟩ := Pcs.remapped hp
  cases Except.ok.inj (hm.symm.trans hm')
  have ok (u : CommitmentEntry) (hu : u ∈ srcSets.commitments) :
      ∃ c, Pcs.update m u = .ok c := by
    obtain ⟨j,hj,_⟩ := hr.index _ (hb u hu)
    exact ⟨_,Pcs.update_ok hj⟩
  obtain ⟨cs,hcs,_⟩ := Pcs.traverse ok
  have hx : sortSets srcSets = .ok ⟨cs,p⟩ := by
    unfold sortSets
    exact consume hm (consume hl (consume hcs rfl))
  cases Except.ok.inj (hs.symm.trans hx)
  refine ⟨hr.size,?_,?_⟩
  · intro j i hij
    have hi : i < srcSets.pointSets.length := List.mem_range.mp
      (hp.mem_iff.mp (List.mem_of_getElem? hij))
    obtain ⟨k,hk,hki⟩ := hr.index i hi
    cases Option.some.inj ((he j i hij).symm.trans hk)
    exact hki
  · intro j i hij
    refine same_bucket (Pcs.mapped_pairs hcs) ?_
    intro c hc
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp
      (hp.mem_iff.mpr (List.mem_range.mpr (hb c hc)))
    refine ⟨k,he k _ hk,?_⟩
    constructor
    · rintro rfl
      exact Option.some.inj (hk.symm.trans hij)
    · intro hci
      rw [hci] at hk
      exact Option.some.inj ((he k i hk).symm.trans (he j i hij))

#assert_axioms sort_matches [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
