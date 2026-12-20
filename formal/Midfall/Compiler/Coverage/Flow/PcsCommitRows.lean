import Midfall.Compiler.Coverage.Flow.PcsValues

/-! The native commitment vector realizes the exact compiler records, aligned evaluations included. -/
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


variable {x : CommitmentEntry} {es : List CommitmentEntry}

def encodeCD (l : Vm.Plan) (qs : List Generator.Query) (x : CommitmentEntry) : Opening.Data Nat :=
  ⟨Opening.sourceLabel (tagged l.data x.comm),tagged l.data x.comm,x.setIndex,
    (row qs x.comm).2.1.toArray,(x.evals.map (value l)).toArray⟩

theorem rebuilt (hb : b ∈ rows qs) : row qs b.1 = b := by
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hb
  rfl

theorem make_entry {t : Pcs.Index} {i : Nat} {ys : List (Option Generator.Word)}
    {ws : List Generator.Word} (hi : btreeMapGet t (Pcs.key b) = some i)
    (ha : (b.2.1.zip b.2.2).foldlM (Pcs.align (Pcs.key b))
      (List.replicate (Pcs.key b).length none) = .ok ys)
    (he : ys.mapM Pcs.unwrap = .ok ws) :
    Pcs.entry t b = .ok ⟨i,b.1,ws⟩ := by
  rcases b with ⟨c,is,vs⟩
  simp only [Pcs.key] at hi
  simp only [Pcs.entry,hi]
  exact consume (v := i) rfl (consume ha (consume he rfl))

theorem Stream.entry (h : Stream v l qs) (hb : b ∈ rows qs)
    (he : Pcs.entry (Pcs.build (rows qs)) b = .ok x) :
    result l (rows qs) b = encodeCD l qs x := by
  have hf := Pcs.fits h.unique
  have hs := hf.sizes b hb
  have hd := hf.distinct b hb
  obtain ⟨a,ev,ha,hv,_⟩ := Pcs.aligned _ _ hs hd
  have hid := (h.indexed hb).1
  cases Except.ok.inj (he.symm.trans (make_entry hid ha hv))
  have hn : (b.2.1.zip b.2.2).isEmpty = false := by
    apply List.isEmpty_eq_false_iff.mpr
    apply List.length_pos_iff.mp
    rw [List.length_zip,← hs,min_self,← (key_perm hd).length_eq]
    exact (Pcs.key_size h.unique hb).1
  have hm (p : Nat × Generator.Word) (hp : p ∈ b.2.1.zip b.2.2) : p.1 ∈ Pcs.key b := by
    apply (tree_mem _ _).mpr
    rw [← List.map_fst_zip hs.le]
    exact List.mem_map_of_mem hp
  rw [result,copy_aligned _ hm (List.length_replicate ..) (zeros l b hd) ha,
    payload_eq l hv,encodeCD]
  simp only [hn,Bool.false_eq_true,↓reduceIte,rebuilt hb]
  rfl

theorem pair_map {α β γ : Type} {xs : List α} {ys : List β}
    {p : α → β → Prop} {f : α → γ} {g : β → γ}
    (hp : List.Forall₂ p xs ys) (h : ∀ x ∈ xs, ∀ y, p x y → f x = g y) :
    xs.map f = ys.map g := by
  induction hp with
  | nil => rfl
  | cons e _ ih =>
    rw [List.map_cons,List.map_cons,h _ List.mem_cons_self _ e,
      ih (fun x hx => h _ (List.mem_cons_of_mem _ hx))]

theorem Stream.commitments (h : Stream v l qs)
    (he : (rows qs).mapM (Pcs.entry (Pcs.build (rows qs))) = .ok es) :
    (rows qs).map (result l (rows qs)) = es.map (encodeCD l qs) :=
  pair_map (Pcs.mapped_pairs he) (fun _ hb _ => h.entry hb)

#assert_axioms Stream.commitments [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
