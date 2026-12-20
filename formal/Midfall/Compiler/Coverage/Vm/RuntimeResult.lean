import Midfall.Compiler.Coverage.Vm.RuntimeTailsRun
import Midfall.Compiler.Coverage.Vm.Sparse

/-! Closing the main and selector assertions on the exact final stores, including the negated linearization scalar. -/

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

variable {row : Stream}

theorem Written.matchesAt {p : Nat} {t : Vm.Term}
    (h : Written xs p (form t)) : Vm.Execution.matchesAt xs p t = true := by
  obtain ⟨_,hx,he⟩ := h
  rw [Vm.Execution.matchesAt,hx]
  exact Formal.complete he

theorem read_all (hb : Board l g B c) (hs : Core l g xs (total l none row) A)
    (hc : Complete l row A) {X : Vm.Term} (hn : form X = -total l none row) :
    checkResults l row ((resultSlot l,X)::xs) = true := by
  have hh := hb.storage.top
  have hr := hb.storage.result
  simp only [checkResults,Bool.and_eq_true,List.all_eq_true]
  refine ⟨⟨?_,?_⟩,?_⟩
  · exact (hs.main.frame (by omega)).matchesAt
  · exact (Written.push hn).matchesAt
  · intro k hk
    have hu := hs.buckets _ (List.idxOf_lt_length_of_mem hk)
    have hv := hc _ k (List.getElem?_idxOf hk)
    exact ((hu.rewrite hv).frame (by unfold bucket; omega)).matchesAt

def returned (l : Vm.Plan) (g : PlannedQuotient) (vy top x : Value) (ws : Cells) :=
  state l g vy g.program.len 0 top false [("linearization_expected_eval",x)] ws

theorem return_run (hb : Board l g B c) (hs : Core l g xs (total l none row) A)
    (hc : Complete l row A) (vy top : Value) :
    ∃ ys x, Room l ys ∧ checkResults l row ys = true ∧
      Exec c (stopped l g vy top xs)
        (.stmts (writeResult g.program (ylit (resultSlot l)) (yvar "r")))
        (returned l g vy top x ys) 10 := by
  have hn : quiet [] := rfl
  obtain ⟨x,hx,hv⟩ := (hs.mainAt (s := stopped l g vy top xs) hb).neg
    (hn.mod.mono (by decide))
  have hr := hb.storage.dest
  have he : Eval c (returned l g vy top x xs) (yvar "linearization_expected_eval") x 1 :=
    Eval.at_local rfl
  have hw := Exec.mstore le_rfl he hv.1 hr.2 hr.1.2
  have hy : Eval c (returned l g vy top x ((resultSlot l,x.reduce)::xs))
      (yvar "y") vy 1 := Eval.at_local rfl
  exact ⟨_,x,hs.room.push (Or.inl rfl),read_all hb hs hc hv.2,
    ((Exec.letVal hx "linearization_expected_eval").cons
      (hw.cons (Exec.pop hy).single)).mono (by decide)⟩

#assert_axioms Written.matchesAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms read_all [propext, Classical.choice, Quot.sound] native []
#assert_axioms return_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret
