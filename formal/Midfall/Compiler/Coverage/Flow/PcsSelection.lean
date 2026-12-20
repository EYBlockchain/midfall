import Midfall.Compiler.Coverage.Flow.PcsRemap

/-! Selecting native arrays via the compiler's index permutation. -/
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

variable {α β : Type} {xs ys : List α}

structure Selection (ord : List Nat) (xs ys : List α) : Prop where
  order : ord.Perm (List.range xs.length)
  size : ys.length = xs.length
  atIndex : ∀ j i : Nat, ord[j]? = some i → ys[j]? = xs[i]?

theorem Selection.map (h : Selection ord xs ys) (f : α → β) :
    Selection ord (xs.map f) (ys.map f) := by
  constructor
  · rw [List.length_map]; exact h.order
  · rw [List.length_map,List.length_map,h.size]
  · intro j i hij
    rw [List.getElem?_map,List.getElem?_map,h.atIndex j i hij]

theorem Selection.eq (h : Selection ord xs ys) :
    ord.filterMap (fun i => xs[i]?) = ys := by
  have he : ord.map (fun i => xs[i]?) = ys.map some := by
    apply List.ext_getElem (by rw [List.length_map,List.length_map,h.size,h.order.length_eq,List.length_range])
    intro j hj hk
    rw [List.getElem_map,List.getElem_map]
    rw [← h.atIndex j _ (List.getElem?_eq_getElem _),List.getElem?_eq_getElem]
  have hf := congrArg (List.filterMap id) he
  simpa only [List.filterMap_map,Function.id_comp,List.filterMap_some] using hf

theorem Selection.select (h : Selection ord xs ys) : Opening.select ord xs.toArray = ys.toArray := by
  rw [Opening.select]
  simp only [List.getElem?_toArray,h.eq]

theorem Selection.perm (h : Selection ord xs ys) : xs.Perm ys := by
  have hr : Selection (List.range xs.length) xs xs :=
    ⟨.refl _,rfl,fun _ _ hi => by rw [range_at hi]⟩
  have he := h.order.filterMap (fun i => xs[i]?)
  rw [hr.eq,h.eq] at he
  exact he.symm

theorem Reindex.points (h : Reindex srcSets out) :
    Selection (sorting srcSets.pointSets) srcSets.pointSets out.pointSets :=
  ⟨permutation _,h.size,h.rows⟩

def fields (bs : List (List CommitmentEntry)) := bs.map (List.map content)

theorem Reindex.fields (h : Reindex srcSets out)
    (hg : Pcs.Groups srcSets bs) (hg' : Pcs.Groups out bs') :
    Selection (sorting srcSets.pointSets) (fields bs) (fields bs') := by
  constructor
  · rw [Flow.PcsProof.fields,List.length_map,hg.size]
    exact permutation _
  · simp only [Flow.PcsProof.fields,List.length_map,hg.size,hg'.size,h.size]
  · intro j i hij
    have hi := List.mem_range.mp ((permutation _).mem_iff.mp (List.mem_of_getElem? hij))
    have hj := (List.getElem?_eq_some_iff.mp hij).choose
    rw [(permutation _).length_eq,List.length_range,← h.size] at hj
    rw [Flow.PcsProof.fields,Flow.PcsProof.fields,List.getElem?_map,List.getElem?_map,hg.set i hi,
      hg'.set j hj,Option.map_some,Option.map_some,h.buckets _ _ hij]

theorem Reindex.lengths (h : Reindex srcSets out)
    (hg : Pcs.Groups srcSets bs) (hg' : Pcs.Groups out bs') :
    (bs.map List.length).Perm (bs'.map List.length) := by
  have he := (h.fields hg hg').perm.map List.length
  simpa only [Flow.PcsProof.fields,List.map_map,Function.comp_def,List.length_map] using he

theorem Reindex.maximum (h : Reindex srcSets out)
    (hg : Pcs.Groups srcSets bs) (hg' : Pcs.Groups out bs') :
    (bs.map List.length).foldl max 0 = (bs'.map List.length).foldl max 0 := by
  apply (h.lengths hg hg').foldl_eq'
  intros
  omega

#assert_axioms Reindex.maximum [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
