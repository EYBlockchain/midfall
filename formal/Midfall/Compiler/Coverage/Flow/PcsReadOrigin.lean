import Midfall.Compiler.Coverage.Flow.PcsReadQuery

/-! Each scalar and commitment in the final sorted partition originates in the actual query stream. -/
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



open PcsText (Readable)
open Allocation (ZResult LookupResult)
variable {bs bs' : List (List CommitmentEntry)} {es : List CommitmentEntry}
  {srcSets out : Generator.IntermediateSets} {e₀ : CommitmentEntry}
  {f : Nat → Allocation.Cell} {w : Allocation.Cell} {R : Allocation.Cell → Prop}

theorem sourceOf {α β : Type} {xs : List α} {ys : List β}
    {f : α → Except Fault β} (h : xs.mapM f = .ok ys) {y : β} (hy : y ∈ ys) :
    ∃ x ∈ xs, f x = .ok y := by
  have hs := Pcs.mapped_pairs h
  clear h
  induction hs with
  | nil => contradiction
  | @cons a b xs ys he _ ih =>
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨a,List.mem_cons_self,he⟩
    · obtain ⟨x,hx,hfx⟩ := ih hy
      exact ⟨x,List.mem_cons_of_mem _ hx,hfx⟩

theorem copyOrigin {ix : List Nat} {ps : List (Nat × Generator.Word)}
    {xs ys : List (Option Generator.Word)}
    (hm : ∀ p ∈ ps, p.1 ∈ ix) (hl : xs.length = ix.length)
    (he : ps.foldlM (Pcs.align ix) xs = .ok ys) (hy : some w ∈ ys) :
    some w ∈ xs ∨ w ∈ ps.map Prod.snd := by
  induction ps generalizing xs with
  | nil => cases he; exact .inl hy
  | cons p ps ih =>
    rcases p with ⟨i,u⟩
    have hi : i ∈ ix := hm _ List.mem_cons_self
    have hk : ix.idxOf i < xs.length := hl.symm ▸ List.idxOf_lt_length_of_mem hi
    have hp : Pcs.align ix xs (i,u) = .ok (xs.set (ix.idxOf i) (some u)) := by
      simp only [Pcs.align,index_at hi]
      exact Pcs.put _ _ _ _ hk
    rw [List.foldlM_cons,hp] at he
    have hi' := ih (fun _ hx => hm _ (List.mem_cons_of_mem _ hx))
      ((List.length_set ..).trans hl) he
    rcases hi' with h|h
    · rcases List.mem_or_eq_of_mem_set h with h|h
      · exact .inl h
      · exact .inr (List.mem_cons.mpr (.inl (Option.some.inj h)))
    · exact .inr (List.mem_cons_of_mem _ h)

def Originates (qs : List Generator.Query) (e : CommitmentEntry) :=
  e.comm ∈ keys qs ∧ ∀ w ∈ e.evals, ∃ u ∈ qs, u.eval = w

theorem Stream.originates (h : Stream v l qs) (hb : b ∈ rows qs)
    (he : Pcs.entry (Pcs.build (rows qs)) b = .ok e₀) : Originates qs e₀ := by
  have hf := Pcs.fits h.unique
  have hs := hf.sizes b hb
  have hd := hf.distinct b hb
  obtain ⟨a,ev,ha,hv,_⟩ := Pcs.aligned _ _ hs hd
  have hid := (h.indexed hb).1
  cases Except.ok.inj (he.symm.trans (make_entry hid ha hv))
  have hm (p : Nat × Generator.Word) (hp : p ∈ b.2.1.zip b.2.2) : p.1 ∈ Pcs.key b := by
    apply (tree_mem _ _).mpr
    rw [← List.map_fst_zip hs.le]
    exact List.mem_map_of_mem hp
  constructor
  · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    exact (Pcs.first_mem _ _).mp hc
  intro w hw
  obtain ⟨x,hx,hy⟩ := sourceOf hv hw
  cases x with
  | none => cases hy
  | some w' =>
    cases hy
    have hp := copyOrigin hm (List.length_replicate ..) ha hx
    rw [List.map_snd_zip hs.symm.le] at hp
    rcases hp with hp|hp
    · simp at hp
    · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
      obtain ⟨q,hq,heq⟩ := List.mem_map.mp hp
      exact ⟨_,(Pcs.onKey_mem.mp hq).1,heq⟩

theorem Reindex.originates (h : Reindex srcSets out) (hb : Pcs.Bounded out)
    (ho : ∀ e ∈ srcSets.commitments, Originates qs e) :
    ∀ e ∈ out.commitments, Originates qs e := by
  intro e he
  have hj := hb _ he
  have hp := permutation srcSets.pointSets
  have hu : e.setIndex < (sorting srcSets.pointSets).length :=
    by rw [hp.length_eq,List.length_range,← h.size]; exact hj
  obtain ⟨i,hi⟩ : ∃ i, (sorting srcSets.pointSets)[e.setIndex]? = some i :=
    ⟨_,List.getElem?_eq_getElem hu⟩
  have hm : content e ∈ (Pcs.atSet out.commitments e.setIndex).map content :=
    List.mem_map_of_mem (List.mem_filter.mpr ⟨he,beq_self_eq_true _⟩)
  rw [h.buckets _ _ hi] at hm
  obtain ⟨e',he',hx⟩ := List.mem_map.mp hm
  have hg := ho _ (List.mem_filter.mp he').1
  have ht := Prod.mk.inj (show (e'.comm,e'.evals) = (e.comm,e.evals) from hx)
  rw [Originates,← ht.1,← ht.2]
  exact hg

theorem Specs.originates (h : Specs v n a cs k cfg l) (hp : Pcs.Planned l.meta_ l.data out bs) :
    ∀ e ∈ out.commitments, Originates (runRows (schedule v a cs) l) e := by
  obtain ⟨src,ha⟩ := h.stream.align
  have hr := sort_matches ha.indexed.bounded ((h.compilerPartition ha).symm.trans hp.generated)
  apply hr.originates hp.indexed.bounded
  intro e he
  obtain ⟨b,hb,hb'⟩ := sourceOf ha.entries he
  exact h.stream.originates hb hb'

#assert_axioms Specs.originates [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
