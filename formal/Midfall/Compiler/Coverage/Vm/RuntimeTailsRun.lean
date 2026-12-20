import Midfall.Compiler.Coverage.Vm.RuntimeDelayed

/-! After the bytecode loop, exhaust the three guards, the trashcan callback, and every pending selector gap. -/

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

theorem guard_runs (h : Board l g B c) (xs : Cells) (vy top : Value) :
    Exec c (stopped l g vy top xs) (.stmts (Syntax.Qvm.tests g.program))
      (stopped l g vy top xs) 8 := by
  have hn : quiet [] := rfl
  rw [Syntax.Qvm.tests,h.addr.stack]
  have hs : Eval c (stopped l g vy top xs) (yvar "q_sp")
      (.lit (word l.memory.quotientStackMptr)) 1 := hn.sp
  exact ((Exec.skip (hn.pc.eqOn hn.endPC).nonzero fail).cons
    ((Exec.skip (hn.hasTop (flag := false)) fail).cons
      (Exec.skip (hs.eqOn (Eval.literal _)).nonzero fail).single)).mono (by decide)

theorem tail_length (h : Script vk l g frame B O rows parts) :
    g.plan.selectorFold.tailExponents.length = l.sortedSimple.length := by
  rw [h.route.schedule,Qvm.Selector.tails_length]

theorem tail_program (h : Script vk l g frame B O rows parts) (hb : Board l g B c) :
    tails l g.program = updates l g 0 g.plan.selectorFold.tailExponents := by
  rw [tails,hb.addr.tails,tail_map]
  split
  · rfl
  · rename_i hn
    rw [List.length_eq_zero_iff.mp (show g.plan.selectorFold.tailExponents.length = 0 from
      by rw [tail_length h]; omega)]
    rfl

theorem tails_size (h : Script vk l g frame B O rows parts) (hb : Board l g B c) :
    (tails l g.program).length ≤ 128 := by
  rw [tail_program h hb,updates]
  exact (List.length_filterMap_le _ _).trans (by rw [List.length_zipIdx,tail_length h]; exact hb.count)

def Complete (l : Vm.Plan) (r : Stream) (A : Nat → Formal.Algebra) : Prop :=
  ∀ j k, l.sortedSimple[j]? = some k → A j = total l (some k) r

theorem tail_runs (h : Script vk l g frame B O rows parts) (hb : Board l g B c)
    (hs : Core l g xs M A) (hf : Tracks l g A (nativeRows B.input rows O) [] [])
    (vy top : Value) :
    ∃ ys A', Core l g ys M A' ∧ Complete l (nativeRows B.input rows O) A' ∧
      Exec c (stopped l g vy top xs) (.stmts (tails l g.program))
        (stopped l g vy top ys) 137 := by
  have hk : ∀ k ∈ g.plan.selectorFold.tailExponents, k ≤ g.program.selectorMaxPower := by
    rw [hb.addr.power,h.route.schedule]
    exact fun _ ht => Qvm.Selector.tail_le ht
  obtain ⟨ys,A',hc,hd,hr⟩ := updates_run (j := 0) hb hs hk (by rw [tail_length h,Nat.zero_add]) vy top
  rw [tail_program h hb]
  refine ⟨ys,A',hc,?_,hr.mono (by rw [tail_length h]; have := hb.count; omega)⟩
  intro j k hj
  have hj' : j < g.plan.selectorFold.tailExponents.length := by
    rw [tail_length h]; exact (List.getElem?_eq_some_iff.mp hj).choose
  have ht := List.getElem?_eq_getElem hj'
  have hu := hd.scaled _ _ ht
  rw [Nat.zero_add] at hu
  exact hu.trans (hf.finish hj ht).symm

#assert_axioms guard_runs [propext, Classical.choice, Quot.sound] native []
#assert_axioms tail_length [propext, Classical.choice, Quot.sound] native []
#assert_axioms tail_program [propext, Classical.choice, Quot.sound] native []
#assert_axioms tails_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms tail_runs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret
