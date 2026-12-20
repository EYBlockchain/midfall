import Midfall.Compiler.Coverage.Flow.PcsPrinted
import Midfall.Compiler.Coverage.Flow.PcsWalkBounds

/-! Successful PCS evaluation reads can only reference a reversed evaluation word or the quotient result. -/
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

structure CellDomain (R : Allocation.Cell → Prop) (d : Data) : Prop where
  committed : ∀ x ∈ d.committedInstanceEvals, R x.2
  advice : ∀ x ∈ d.adviceEvals, R x.2
  fixed : ∀ x ∈ d.fixedEvals, R x.2
  common : ∀ x ∈ d.permutationEvals, R x.2
  sets : ∀ z ∈ d.permutationZEvals, R z.1 ∧ R z.2.1 ∧ ∀ w, z.2.2 = some w → R w
  lookups : ∀ q ∈ d.lookupEvals, R q.1 ∧ (∀ w ∈ q.2.1, R w) ∧ R q.2.2.1 ∧ R q.2.2.2
  trash : ∀ w ∈ d.trashcanEvals, R w
  result : R d.computedQuotientEval

theorem assigned_from {α : Type} {xs : List α} (h : ∀ j, i ≤ j → j < i + xs.length → R (f j)) :
    ∀ x ∈ Allocation.assign f i xs, R x.2 := by
  induction xs generalizing i with
  | nil => simp [Allocation.assign]
  | cons a xs ih =>
    rw [List.length_cons] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact h i (Nat.le_refl _) (by omega)
    · exact ih (i := i+1) (fun j hj hj' => h j (by omega) (by omega)) x hx

theorem span_from (h : ∀ j, i ≤ j → j < i + n → R (f j)) :
    ∀ x ∈ Allocation.span f i n, R x := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  exact h _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (List.mem_range.mp hj) _)

theorem lookup_from {ns : List Nat}
    (h : ∀ j, i ≤ j → j < i + (ns.sum + 3 * ns.length) → R (f j)) :
    ∀ q ∈ Allocation.results f i ns, R q.1 ∧ (∀ w ∈ q.2.1, R w) ∧ R q.2.2.1 ∧ R q.2.2.2 := by
  induction ns generalizing i with
  | nil => simp [Allocation.results]
  | cons n ns ih =>
    rw [List.sum_cons,List.length_cons] at h
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨h _ (Nat.le_refl _) (by omega),span_from (i := i+1) (n := n)
        (fun j hj hj' => h j (by omega) (by omega)),
        h (i+(1+n)) (by omega) (by omega),h (i+(1+n)+1) (by omega) (by omega)⟩
    · exact ih (i := i+(n+3)) (fun j hj hj' => h j (by omega) (by omega)) q hq

theorem z_from (h : ∀ j, i ≤ j → j < i + Streams.zCount s.sets → R (f j)) :
    ∀ x ∈ (List.range s.sets).map (Allocation.zAt s f i),
      R x.1 ∧ R x.2.1 ∧ ∀ w, x.2.2 = some w → R w := by
  intro x hx
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hx
  have hl := List.mem_range.mp hj
  rw [Streams.zCount,ite_eq_right (mt beq_iff_eq.mp (by omega))] at h
  refine ⟨h (i+3*j) (by omega) (by omega),h (i+3*j+1) (by omega) (by omega),?_⟩
  intro w hw
  simp only [Allocation.zAt,Allocation.zResult,bne_iff_ne] at hw
  split at hw
  · cases hw; exact h _ (by omega) (by omega)
  · contradiction

theorem allocatedDomain (s : Streams) (vk : Halo2VerifyingKey) (m : VerifierMemoryLayout)
    (h : ∀ j, j < s.evals.length → R (Allocation.cells m j))
    (hq : R (Generator.Word.fromPtr (ptrMemory (valueFromStr "QUOTIENT_EVAL_MPTR")))) :
    CellDomain R (Allocation.result s vk m) := by
  rw [Streams.length_evals] at h
  refine ⟨assigned_from ?_,assigned_from ?_,assigned_from ?_,assigned_from ?_,
    z_from ?_,lookup_from ?_,span_from ?_,hq⟩
  all_goals
    intro j _ hj
    try simp only [Allocation.tStart,Allocation.lStart,Allocation.queries,
      List.length_append,List.length_map] at hj
    exact h j (by omega)

#assert_axioms allocatedDomain [propext, Classical.choice, Quot.sound] native []

end
end PcsProof

end Midfall.CheckedGenerator.Coverage.Flow
