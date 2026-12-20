import Midfall.Compiler.Coverage.Vm.RuntimeTail

/-! All selector-tail writes, skipping zero exponents. The proof indexes the actual zipped update list and retains the previous buckets. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)
open Direct.Structured (Bindings Output)
open Direct (Tree Write)
open Midfall.Generator (PlannedQuotient QuotientProgram QuotientSelectorTail SelectorFoldPlan)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Midfall.Generator.QuotientBlocks (QuotientIdentityParts)
open Midfall.Generator.QuotientFoldCompute (selectorTailUpdates)
open Midfall.Lowering.GenAst (yop ylit yvar ylet yset yfor yblock yif yexpr)
open Syntax.Qvm (Replies)
variable {l : Vm.Plan} {g : PlannedQuotient} {n i j k d : Nat} {ctx : PartialCtx}
  {c : Context} {xs ys ws : Cells} {vy top x : Value} {ns : Locals}
  {M : Formal.Algebra} {A A' : Nat → Formal.Algebra}
  {B : Bindings} {O : Output} {vk : Key} {table : Source.Table}
  {frame : Vm.Frame} {rows : Direct.Gates} {parts : QuotientIdentityParts}
  {o : CertOut} {s : Machine}

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

def updates (l : Vm.Plan) (g : PlannedQuotient) (j : Nat) (ts : List Nat) : Source.Body :=
  ((ts.zipIdx j).filterMap fun p =>
    if p.1 != 0 then some (updateAt l g p.2 p.1) else none)

theorem updates_cons (l : Vm.Plan) (g : PlannedQuotient) (j k : Nat) (ts : List Nat) :
    updates l g j (k :: ts) =
      if k = 0 then updates l g (j+1) ts
      else updateAt l g j k :: updates l g (j+1) ts := by
  by_cases hk : k = 0 <;> simp [updates,hk]

theorem tail_map (l : Vm.Plan) (g : PlannedQuotient) :
    (selectorTailUpdates g.plan.selectorFold).map
      (tail g.program (ylit l.memory.selectorAccMptr) (yvar "r")) =
    updates l g 0 g.plan.selectorFold.tailExponents := by
  rw [selectorTailUpdates,List.map_filterMap,List.filterMap_map,updates]
  apply congrArg (fun f => g.plan.selectorFold.tailExponents.zipIdx.filterMap f)
  funext p
  rcases p with ⟨k,j⟩
  by_cases hk : k = 0 <;> simp [hk,updateAt,
    show Generator.wordBytes = 32 from rfl, Nat.mul_comm j 32, Nat.mul_comm k 32]

variable {ts : List Nat}

structure Updates (l : Vm.Plan) (A A' : Nat → Formal.Algebra) (j : Nat)
    (ts : List Nat) : Prop where
  earlier : ∀ i, i < j → A' i = A i
  scaled : ∀ i k, ts[i]? = some k → A' (j+i) = A (j+i) * batch l ^ k

theorem Updates.cons (h : Updates l (replace A j (A j * batch l ^ k)) A' (j+1) ts) :
    Updates l A A' j (k :: ts) := by
  constructor
  · intro i hi
    rw [h.earlier i (by omega),replace,ite_eq_right (by omega)]
  · rintro (_|i) t ht
    · obtain rfl : k = t := Option.some.inj ht
      rw [Nat.add_zero,h.earlier j (by omega),replace,ite_eq_left rfl]
    · have h' := h.scaled i t ht
      rw [replace,ite_eq_right (by omega),show j+1+i = j+(i+1) by omega] at h'
      exact h'

theorem updates_run (h : Board l g B c) (hs : Core l g xs M A)
    (hk : ∀ k ∈ ts, k ≤ g.program.selectorMaxPower) (hj : j + ts.length ≤ l.sortedSimple.length)
    (vy top : Value) :
    ∃ ys A', Core l g ys M A' ∧ Updates l A A' j ts ∧
      Exec c (stopped l g vy top xs) (.stmts (updates l g j ts))
        (stopped l g vy top ys) (ts.length+9) := by
  induction ts generalizing j xs A with
  | nil => exact ⟨xs,A,hs,⟨by simp,by simp⟩,Exec.nil.mono (by decide)⟩
  | cons k ts ih =>
    rw [updates_cons,List.length_cons]
    rw [List.length_cons] at hj
    obtain ⟨hu,hw⟩ := List.forall_mem_cons.mp hk
    have first : ∃ ws, Core l g ws M (replace A j (A j * batch l ^ k)) ∧
        Exec c (stopped l g vy top xs)
          (.stmts (if k = 0 then [] else [updateAt l g j k]))
          (stopped l g vy top ws) 10 := by
      by_cases hp : k = 0
      · have hh : replace A j (A j * batch l ^ k) = A := by
          funext i
          by_cases he : i = j <;> simp [replace,he,hp]
        rw [hh,ite_eq_left hp]
        exact ⟨xs,hs,Exec.nil.mono (by decide)⟩
      · obtain ⟨ws,ha,he⟩ := update_runs (j := j) h hs (by omega) hu (by omega) vy top
        exact ⟨ws,ha,by rw [ite_eq_right hp]; exact he.single⟩
    obtain ⟨ws,ha,he⟩ := first
    obtain ⟨ys,A',hc,hd,hr⟩ := ih (j := j+1) ha hw (by omega)
    refine ⟨ys,A',hc,hd.cons,?_⟩
    by_cases hz : k = 0
    · rw [ite_eq_left hz] at he ⊢
      exact (he.append hr).mono (by rw [List.length_nil]; omega)
    · rw [ite_eq_right hz] at he ⊢
      exact (he.append hr).mono (by rw [List.length_singleton]; omega)

#assert_axioms updates_cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms tail_map [propext, Classical.choice, Quot.sound] native []
#assert_axioms Updates.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms updates_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret
