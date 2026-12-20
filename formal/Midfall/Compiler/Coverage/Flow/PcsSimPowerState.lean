import Midfall.Compiler.Coverage.Flow.PcsSimMasks

/-! The x₁ loop invariant distinguishes the full accumulator from each truncated stored word. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Names)
open Source (Body)
open GenAst GenAstPcs
open Coverage.Syntax
open Syntax.Budget (count)
open Permissions (boundary)
open Opening (Context)

namespace PcsSim

set_option maxRecDepth 16384
set_option maxHeartbeats 900000


open Typing (mapRaw mapExpr mapStmt Supply atom)
open PcsCode (numbered)
variable {cs : Source.Table} {D : Nat}

open PlanNew (pn)
open Opening (header wordAt)
variable {l : Vm.Plan}


namespace Powers

open Opening (fullPower powTerm x1At)
open Vm.Execution (times)
variable {α : Opening.Heap}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

def addr (l : Vm.Plan) := pn l.memory.x1PowersMptr

def acc (l : Vm.Plan) : Nat → Reading
  | 0 => .literal 1
  | i+1 => .field (fullPower (x1At l) (i+1))

def item : Nat → Vm.Execution.Value
  | 0 => .lit (tag 1)
  | i+1 => .field (powTerm 2 (i+1))

def history (p : Nat) (α : Opening.Heap) : Nat → Opening.Heap
  | 0 => Opening.insert α p (.word (item 0))
  | i+1 => Opening.insert (history p α i) (cellAt p (i+1)) (.word (item (i+1)))

theorem history_writes (hi : i < n) :
    Writes α (history p α i) p (n*32) := by
  induction i with
  | zero => exact Writes.word.widen (cell_bound (by exact hi))
  | succ i ih =>
    rw [history]
    exact (ih (by omega)).trans (Writes.word.widen (cell_bound hi))

theorem history_at (hj : j ≤ i) :
    Opening.load (history p α i) (cellAt p j) = some (item j) := by
  induction i with
  | zero => cases Nat.eq_zero_of_le_zero hj; exact load_insert
  | succ i ih =>
    rw [history]
    rcases Nat.eq_or_lt_of_le hj with rfl|h
    · exact load_insert
    · exact (cell_keep h.ne).load (ih (by omega))

def inv (l : Vm.Plan) (s : State) (i : Nat) : State :=
  ⟨[("p",.known (cellAt (addr l) i)),("acc",acc l i),("x1",.field (x1At l))],
    history (addr l) s.heap i,s.guards,[]⟩

structure Input (cs : Source.Table) (ctx : Context) (l : Vm.Plan) (n : Nat) (s : State) : Prop where
  refs : Literals cs l
  vars : s.vars = []
  table : s.table = []
  x : InputWord s.heap (pn l.memory.x1Mptr)
  safe : Safe (addr l) (n*32)
  masks : Masked ctx (x1At l) 2 n
  pos : 0 < n
  limit : n ≤ 2000

def body : Body :=
  [ yset "p" (yop .add [yvar "p",ylit wordBytes])
  , yset "acc" (yop .mulmod [yvar "acc",yvar "x1",yvar "r"])
  , yexpr (yop .mstore [yvar "p",yop .and [yvar "acc",truncMaskExpr]]) ]

def afterP (l : Vm.Plan) (s : State) (i : Nat) : State :=
  {(inv l s i) with vars := [("i",.known i),("p",.known (cellAt (addr l) (i+1))),
    ("acc",acc l i),("x1",.field (x1At l))]}

def afterAcc (l : Vm.Plan) (s : State) (i : Nat) : State :=
  {(afterP l s i) with vars := (counter (inv l s (i+1)) i).vars}

theorem accum (h : Input cs ctx l n s) :
    Scalar ctx 1 (afterP l s i) (slot cs 63 (yvar "acc")) (fullPower (x1At l) i) := by
  refine ⟨acc l i,Read.localAt (by decide) (by decide) h.refs.supply (by decide +kernel) rfl,?_⟩
  cases i
  · kernel_rfl
  · rfl

#assert_axioms history_at [propext, Classical.choice, Quot.sound] native []

end Powers

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
