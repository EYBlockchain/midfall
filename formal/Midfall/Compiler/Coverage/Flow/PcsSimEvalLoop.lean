import Midfall.Compiler.Coverage.Flow.PcsSimEvalCursor

/-! Rolled evaluations advance the power cursor by one and the source cursor by the row width. -/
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


namespace Evaluations

open Opening (weights powTerm)
open Vm.Execution (plus times)
open PcsProof (scalar vector combineRow content matrix evalAddr)
open PcsCode (evaluationName block3 foldAt seed persist staged stage advance cursor)
variable {es : List CommitmentEntry} {entry : CommitmentEntry} {wd : Generator.Word}
  {α β : Opening.Heap} {as₀ bs₀ : List Vm.Term} {a₀ b₀ : Vm.Term}


variable {s t u : State} {xs ys : Permissions.Vars} {h : Permissions.Heap}
    {a b c : Body} {x y z : String} {i j k n m p q d : Nat} {ctx : Context}
    {v w r₀ : Reading} {ls ks : Locals} {base : Names}
    {v₀ : Permissions.Value} {amb : Ambient} {raw : BitVec 256}
    {e f g : E} {st : S} {gs : List Vm.Term}

def progressed (l : Vm.Plan) (p n i : Nat) : Locals :=
  [("pow",.field (powTerm 2 i)),("i",.known i),("eval_p",.known (cellAt p (i*n))),
   ("pow_p",.known (cellAt (Powers.addr l) (i+1)))]

theorem next_power (href : Supply Typing.common cs) :
    Raw cs ctx 61 320 (registers s (locals l p n i) as₀)
      [advance "pow_p" wordBytes] (registers s (progressed l p n i) as₀) := by
  have hrd : Read ctx 1 (registers s (locals l p n i) as₀) (slot cs 63 (yvar "pow_p"))
      (.known (cellAt (Powers.addr l) i)) :=
    Read.localAt (by decide) (by decide) href (by decide +kernel) rfl
  have hu := Read.add (d := 0) (by decide) hrd (Read.number (by decide) 32)
  rw [← cell_next] at hu
  exact Raw.assign (by decide) hu rfl

def advanced (l : Vm.Plan) (p n i : Nat) : Locals :=
  [("pow",.field (powTerm 2 i)),("i",.known i)] ++ cursors l p n (i+1)

theorem next_source (href : Supply Typing.common cs) :
    Raw cs ctx 61 320 (registers s (progressed l p n i) as₀)
      [advance "eval_p" (n * wordBytes)] (registers s (advanced l p n i) as₀) := by
  have hrd : Read ctx 1 (registers s (progressed l p n i) as₀) (slot cs 63 (yvar "eval_p"))
      (.known (cellAt p (i*n))) :=
    Read.localAt (by decide) (by decide) href (by decide +kernel) rfl
  have hu := Read.add (d := 0) (by decide) hrd (Read.number (by decide) (n*wordBytes))
  have hh : cellAt p (i*n)+n*wordBytes = cellAt p ((i+1)*n) := by
    rw [Nat.succ_mul,←cell_add]; rfl
  rw [hh] at hu
  exact Raw.assign (by decide) hu rfl

theorem Rolled.read_power (h : Rolled cs l n m p es s) (hi : 0 < i) (he : i < es.length) :
    Raw cs ctx 61 320 (counter (current l p n m es s i) i)
      [ylet "pow" (yop .mload [yvar "pow_p"])]
      (registers s (locals l p n i) (prefixRows l n m es i)) := by
  have hj := lt_of_lt_of_le he h.count
  have hr : Read ctx 1 (counter (current l p n m es s i) i) (slot cs 63 (yvar "pow_p"))
      (.known (cellAt (Powers.addr l) i)) :=
    Read.localAt (by decide) (by decide) h.refs.supply (by decide +kernel) rfl
  exact Raw.init (by decide) (Read.load (by decide) hr (cell_safe h.safe hj) (h.powers i hi hj))

theorem Rolled.walk (h : Rolled cs l n m p es s) :
    RawWalk cs ctx 61 (current l p n m es s) (PcsCode.rollBody n) 1 es.length := by
  intro i hi he
  refine ⟨_,((h.read_power hi he).append
    (h.apply_row (List.getElem?_eq_getElem he))).append
      ((next_power h.refs.supply).cons (next_source h.refs.supply)),?_⟩
  have hh : (registers s (advanced l p n i) (prefixRows l n m es (i+1))).vars.length -
      (counter (current l p n m es s i) i).vars.length = 1 := by
    simp only [registers,counter,State.push,current,List.length_cons,List.length_append,
      vals_length,h.toAssets.length he.le,h.toAssets.length he]
    change 4+n-(2+n+1) = 1
    omega
  rw [State.pop,hh]
  rfl

#assert_axioms Rolled.walk [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
