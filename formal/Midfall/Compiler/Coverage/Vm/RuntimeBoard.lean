import Midfall.Compiler.Coverage.Vm.RuntimeArithmetic
import Midfall.Compiler.Coverage.Vm.RuntimeLayout
import Midfall.Compiler.Coverage.Vm.RuntimeAccess

/-! A complete concrete memory and operand interface for both inline and external QVM execution. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Midfall.Lowering (FrR)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

open Direct.Structured (Bindings Output asTree covered)
open Direct (Tree Write)
variable {α β γ : Formal.Algebra} {X Y : Vm.Term} {B : Bindings} {O : Output}

open Midfall.Generator (PlannedQuotient QuotientProgram Halo2VerifyingKey)
open Midfall.Generator.Certified (CertOut)
open Midfall.Generator (PartialCtx)
open Writes (Storage)
open Evaluator (offset spanWords stream)
variable {l : Vm.Plan} {g : PlannedQuotient} {m : Nat}

open Midfall.Lowering.GenAst (yop ylit yvar ylet yset yfor yblock yif yexpr qvmLoopPre)
open Midfall.Generator.PlanNew (pn)
open YulSemantics.EVM (b2w)
open Syntax.Qvm (Replies)
variable {table : Source.Table} {ctx : PartialCtx}
  {prog : QuotientProgram} {replies : Replies}
  {block pre post : Source.Body} {ix j ix' j' : Nat} {vy top top' : Value}
  {op : Vm.Execution.Arithmetic} {ops : List Arithmetic.Op}
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Qvm.Emit.Check (Addresses)
open Midfall.Generator.QuotientFoldCompute (quotientStateWords selectorPowerWords)
open Midfall.Generator.QuotientFold (quotientFixedStateWords)

def bucket (l : Vm.Plan) (j : Nat) := l.memory.selectorAccMptr+32*j
def powerAt (l : Vm.Plan) (j : Nat) := mainSlot l + 64 + 32*j
def wordAt (l : Vm.Plan) (j : Nat) := l.memory.quotientStackMptr + 32*j
noncomputable def batch (l : Vm.Plan) := form (witnessY l)

structure Board (l : Vm.Plan) (g : PlannedQuotient) (B : Bindings) (c : Context) : Prop where
  addr : Addresses l g
  storage : Storage l B (quotientStateWords g.plan.selectorFold)
  access : Access l g B c
  code : Contents l g
  capacity : wordAt l g.build.maxStack ≤ l.memory.quotientStackHi
  count : l.sortedSimple.length ≤ 128
  width : g.program.selectorMaxPower ≤ 833

namespace Board

theorem fixedWords (_h : Board l g B c) : 2 ≤ quotientStateWords g.plan.selectorFold := by
  rw [quotientStateWords,quotientFixedStateWords]
  omega

theorem stateBound (h : Board l g B c) : mainSlot l + 64 ≤ l.memory.quotientStackMptr := by
  have := h.storage.state
  have := h.fixedWords
  omega

theorem main (h : Board l g B c) : Writes.Slot (mainSlot l) :=
  h.storage.main (by have := h.fixedWords; omega)

theorem bucketBefore (h : Board l g B c) (hj : j < l.sortedSimple.length) :
    bucket l j + 32 ≤ mainSlot l := by
  have := h.storage.selectors
  unfold bucket
  omega

theorem powerBefore (h : Board l g B c) (hj : j ≤ g.program.selectorMaxPower)
    (hg : 0 < j) : powerAt l j + 32 ≤ l.memory.quotientStackMptr := by
  have hh := h.storage.state
  rw [h.addr.power] at hj
  rw [quotientStateWords,quotientFixedStateWords,selectorPowerWords] at hh
  simp only [beq_iff_eq] at hh
  unfold powerAt
  split at hh <;> omega

theorem stackBefore (h : Board l g B c) (hj : j < g.build.maxStack) :
    wordAt l j + 32 ≤ l.memory.quotientStackHi := by
  have hh := h.capacity
  unfold wordAt at *
  omega

theorem selector (h : Board l g B c) (hj : j < l.sortedSimple.length) :
    Writes.Slot (bucket l j) := by
  have := h.bucketBefore hj
  have := h.storage.table
  have := h.storage.result
  have := h.storage.dest.1.1
  have := h.main.1.2
  unfold bucket at *
  refine ⟨⟨?_,?_⟩,?_⟩ <;> omega

theorem power (h : Board l g B c) (hj : j ≤ g.program.selectorMaxPower)
    (hg : 0 < j) : Writes.Slot (powerAt l j) := by
  have := h.powerBefore hj hg
  have := h.storage.stack
  have := h.storage.bound
  have := h.main.1.1
  have := h.main.2
  unfold powerAt at *
  refine ⟨⟨?_,?_⟩,?_⟩ <;> omega

theorem stack (h : Board l g B c) (hj : j < g.build.maxStack) :
    Writes.Slot (wordAt l j) := by
  have := h.stackBefore hj
  have := h.storage.start
  have := h.storage.bound
  have := h.main.1.1
  have := h.stateBound
  unfold wordAt at *
  refine ⟨⟨?_,?_⟩,?_⟩ <;> omega

theorem allowMain (h : Board l g B c) : CanWrite l (mainSlot l) :=
  .inr ⟨h.storage.top.2.2.1,(by have := h.stateBound; have := h.storage.stack; omega)⟩

theorem allowBucket (h : Board l g B c) (hj : j < l.sortedSimple.length) :
    CanWrite l (bucket l j) :=
  .inr ⟨Nat.le_add_right ..,(h.bucketBefore hj).trans (by
    have := h.stateBound
    have := h.storage.stack
    omega)⟩

theorem allowPower (h : Board l g B c) (hj : j ≤ g.program.selectorMaxPower) (hg : 0 < j) :
    CanWrite l (powerAt l j) :=
  .inr ⟨by unfold powerAt; have := h.storage.top.2.2.1; omega,
    (h.powerBefore hj hg).trans h.storage.stack⟩

theorem allowStack (h : Board l g B c) (hj : j < g.build.maxStack) :
    CanWrite l (wordAt l j) :=
  .inr ⟨by unfold wordAt; have := h.storage.top.2.2.1; have := h.stateBound; omega,
    h.stackBefore hj⟩

theorem endPC (h : Board l g B c) : startPC l+g.program.len < 2^256 := by
  have hv := h.access.region.span
  have := h.storage.first
  have := h.storage.batch.1.2
  rw [spanWords] at hv
  unfold startPC
  omega

theorem chipAt (h : Board l g B c) (hr : Room l s.writes)
    (ha : Eval c s e (.lit (word (startPC l+ix))) d) (hi : ix < g.program.len) :
    Eval c s (yop .mload [e]) (.lit (chip l ix)) (d+1) :=
  ha.loadNat (by have := h.endPC; omega) (h.access.fetch h.storage hr hi)

theorem safe (h : Board l g B c) (hr : Room l xs) : Safe l B xs :=
  h.storage.safe (by have := h.fixedWords; omega) hr

end Board

#assert_axioms Board.fixedWords [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.stateBound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.main [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.bucketBefore [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.powerBefore [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.stackBefore [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.power [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.stack [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.allowMain [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.allowBucket [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.allowPower [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.allowStack [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.endPC [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.chipAt [propext, Classical.choice, Quot.sound] native []
#assert_axioms Board.safe [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

