import Midfall.Compiler.Coverage.Flow.PcsSimPowerBody

/-! The power block always writes the unit and stores the exact remaining truncated powers. -/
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

def opened (l : Vm.Plan) (s : State) : State :=
  (s.push "x1" (.field (x1At l))).write (addr l) (.known 1)

theorem start (h : Input cs ctx l n s) :
    Raw cs ctx 62 2600 s
      [ylet "x1" (yop .mload [yvar "X1_MPTR"]),yexpr (yop .mstore [yvar "X1_POWERS_MPTR",ylit 1])]
      (opened l s) :=
  Raw.cons (Raw.init (by decide) (Read.input (by decide) (by decide) h.refs.x1 h.x))
    (Raw.store (by decide) (Read.const (by decide) (by decide) h.refs.powers)
      (Read.number (by decide) 1) (cell_safe h.safe h.pos))

theorem beginLoop (h : Input cs ctx l n s) :
    Raw cs ctx 62 2600 (opened l s)
      [ylet "acc" (ylit 1),ylet "p" (yvar "X1_POWERS_MPTR")] (inv l s 0) := by
  have he : inv l s 0 = ((opened l s).push "acc" (.literal 1)).push "p" (.known (addr l)) := by
    simp only [inv,opened,State.write,State.effect,State.push,h.vars]
    rfl
  rw [he]
  exact Raw.cons (Raw.init (by decide) (Read.lit (by decide) 1))
    (Raw.init (by decide) (Read.const (by decide) (by decide) h.refs.powers))

def Values (l : Vm.Plan) (n : Nat) (α : Opening.Heap) :=
  ∀ i, 0 < i → i < n → Opening.load α (cellAt (addr l) i) = some (.field (powTerm 2 i))

def Output (l : Vm.Plan) (n : Nat) (s t : State) :=
  t.guards = s.guards ∧ Writes s.heap t.heap (addr l) (n*32) ∧ Values l n t.heap

theorem run (h : Input cs ctx l n s) :
    Reaches cs ctx 62 2600 s (pcsBlock2Ast n true) (Output l n s) := by
  have hn := h.pos
  rw [pcsBlock2Ast]
  split
  · have hh := Raw.walk h.refs.supply (n := n-1) (by have := h.limit; omega)
      (Nat.zero_le _) rfl (walk h)
    have hr := (start h).append ((beginLoop h).append hh)
    refine ⟨_,hr, rfl,history_writes (by omega),?_⟩
    intro i hi hi'
    cases i with
    | zero => omega
    | succ i =>
      exact history_at (j := i+1) (i := n-1) (by omega)
  · rw [List.append_nil]
    refine ⟨_,start h,rfl,Writes.word.widen (cell_bound h.pos),?_⟩
    intro i hi hi'
    omega

theorem complete (h : Input cs ctx l n s) :
    ∃ t, Series cs ctx s [pcsBlock2Ast n true] t ∧ t.vars = [] ∧ t.table = [] ∧
      Output l n s t := by
  obtain ⟨t,ht,hg,hf,hp⟩ := run h
  exact ⟨t.clear,.single ht h.vars h.table,rfl,rfl,hg,hf,hp⟩

#assert_axioms complete [propext, Classical.choice, Quot.sound] native []

end Powers

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
