import Midfall.Compiler.Coverage.Vm.RuntimeBegin

/-! Execution of one delayed selector multiplication, with the original memory addresses and local scope. -/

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

def updateAt (l : Vm.Plan) (g : PlannedQuotient) (j k : Nat) :=
  tail g.program (ylit l.memory.selectorAccMptr) (yvar "r") ⟨32*j,32*k⟩

abbrev stopped (l : Vm.Plan) (g : PlannedQuotient) (vy top : Value) (ws : Cells) :=
  state l g vy g.program.len 0 top false [] ws

theorem update_runs (h : Board l g B c) (hs : Core l g xs M A)
    (hj : j < l.sortedSimple.length) (hk : k ≤ g.program.selectorMaxPower) (hp : 0 < k)
    (vy top : Value) :
    ∃ ys, Core l g ys M (replace A j (A j * batch l ^ k)) ∧
      Exec c (stopped l g vy top xs) (.stmt (updateAt l g j k))
        (stopped l g vy top ys) 9 := by
  let ns := [("q_sel_ptr",Value.lit (word (bucket l j)))]
  let σ := state l g vy g.program.len 0 top false ns xs
  have hn : quiet ns := rfl
  have he : Eval c (stopped l g vy top xs)
      (yop .add [ylit l.memory.selectorAccMptr,ylit (32*j)])
      (.lit (word (bucket l j))) 2 :=
    Eval.addNat (Eval.literal _) (Eval.literal _)
  have hc : Eval c σ (yvar "q_sel_ptr") (.lit (word (bucket l j))) 2 :=
    Eval.var rfl (by decide)
  have ht : Eval c σ (yop .add [ylit g.program.selectorPowerMptr,ylit (32*k)])
      (.lit (word (powerAt l k))) 2 := by
    rw [h.addr.powers]
    exact Eval.addNat (Eval.literal _) (Eval.literal _)
  have ha := hs.bucketAt (s := σ) h hj hc
  have hw := hs.powerAtExpr (s := σ) h hk hp ht
  obtain ⟨ys,hy,hu⟩ := hs.writeSelector (s := σ) h hj (hc.mono (k := 4) (by decide))
    (ha.times hw (hn.mod.mono (by decide)))
  exact ⟨ys,hy,(state_scope (ns := []) (es := ns)
    ((Exec.letVal he "q_sel_ptr").cons hu.single) rfl).mono (by decide)⟩

#assert_axioms update_runs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret
