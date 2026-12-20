import Midfall.Compiler.Coverage.Flow.PcsSource

/-! Shared indexed query projections from symbolic arrays to generator cells. -/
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

variable {α β : Type} {xs : List α} {ys : Array β} {x : α} {y : β}
  {f : α → β} {g : Nat × α → Except Fault β} {u : Direct.Slot}

theorem index_zip (h : (i,x) ∈ (List.range n).zip xs) : xs[i]? = some x := by
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp h
  obtain ⟨hj,hx⟩ := List.getElem?_zip_eq_some.mp hj
  obtain ⟨hb,hj⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.getElem_range] at hj
  change j = i at hj
  subst j
  exact hx

theorem atIndex {xs : Array α} (h : xs.toList[i]? = some x) (msg : String) :
    Permutation.atIndex xs i msg = .ok x := by
  rw [Array.getElem?_toList] at h
  rw [Permutation.atIndex,h]

theorem at_mapped (hm : ys.toList = xs.map f) (h : xs[i]? = some x) (msg : String) :
    Permutation.atIndex ys i msg = .ok (f x) := by
  apply atIndex
  rw [hm,List.getElem?_map,h,Option.map_some]

theorem traverse (f : α → β) (hn : xs.length = n)
    (h : ∀ i x, xs[i]? = some x → g (i,x) = .ok (f x)) :
    ((List.range n).zip xs).mapM g = .ok (xs.map f) := by
  have he : xs.map f = ((List.range n).zip xs).map (f ∘ Prod.snd) := by
    rw [← List.map_map,List.map_snd_zip (by simp [hn])]
  rw [he]
  apply Pcs.mapped
  rintro ⟨i,x⟩ hi
  exact h i x (index_zip hi)

def field (l : Vm.Plan) (u : Direct.Slot) := Opening.language l
  ((Direct.Structured.queryLayout l).ptr u)

theorem resolve (h : Frame v n a cs k cfg l)
    (hu : u ∈ Direct.Structured.querySlots v.cs) {x : Option Generator.Word}
    (hx : (Direct.Structured.queryLayout l).resolve u = x.bind Direct.wordAddress) :
    ∃ w, x = some w ∧ value l w = field l u := by
  have hr := hx.symm.trans (h.seated.resolved _ hu)
  obtain ⟨w,hw,he⟩ := Option.bind_eq_some_iff.mp hr
  exact ⟨w,hw,by rw [value,evalAddr,he]; rfl⟩

theorem advice_array (v : Key) (s : Streams) (l : Vm.Plan) (δ : Fr r) :
    (collector v s l δ).adv.toList = v.cs.adviceQueries.toList.map fun q =>
      field l (.advice q.1.index q.2.int) := by
  simp only [collector,Opening.image,model,Opening.symbols,Weights.evaluate,Weights.atImage,
    Direct.Structured.Inputs.queries,Direct.inputs,Array.toList_map,List.map_map]
  rfl

theorem inst_array (v : Key) (s : Streams) (l : Vm.Plan) (δ : Fr r) :
    (collector v s l δ).inst.toList = v.cs.instanceQueries.toList.map fun q =>
      field l (.instanceCol q.1.index q.2.int) := by
  simp only [collector,Opening.image,model,Opening.symbols,Weights.evaluate,Weights.atImage,
    Direct.Structured.Inputs.queries,Direct.inputs,Array.toList_map,List.map_map]
  rfl

def fixedAt (v : Key) (l : Vm.Plan) (q : Column × Rotation) : Fr r :=
  if v.cs.hasSimpleSelectorCol q.1.index then 1 else field l (.fixed q.1.index q.2.int)

theorem fixed_array (v : Key) (s : Streams) (l : Vm.Plan) (δ : Fr r) :
    (collector v s l δ).fixed.toList = v.cs.fixedQueries.toList.map (fixedAt v l) := by
  simp only [collector,Opening.image,model,Opening.symbols,Weights.evaluate,Weights.atImage,
    Direct.Structured.Inputs.queries,Direct.inputs,Array.toList_map,List.map_map]
  apply List.map_congr_left
  intro q _
  simp only [Function.comp_def,fixedAt]
  split <;> rfl

#assert_axioms resolve [propext, Classical.choice, Quot.sound] native []

end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
