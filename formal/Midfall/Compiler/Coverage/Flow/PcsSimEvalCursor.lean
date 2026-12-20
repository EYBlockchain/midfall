import Midfall.Compiler.Coverage.Flow.PcsSimEvalStage

/-! The rolled evaluation double dereference follows its exact staged pointer. -/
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

theorem read_cursor (href : Supply Typing.common cs) :
    Read ctx 4 (registers s (locals l p n i) as₀) (slot cs 60 (cursor j))
      (.known (cellAt p (i*n+j))) := by
  rw [← cell_add]
  cases j with
  | zero => exact Read.localAt (by decide) (by decide) href (by decide +kernel) rfl
  | succ j =>
    exact Read.add (by decide)
      (Read.localAt (by decide) (D := 59) (by decide) href (x := "eval_p") (by decide +kernel) rfl)
      (Read.number (by decide) ((j+1)*wordBytes))

theorem Rolled.source (ha : Rolled cs l n m p es s) (hx : Index n es (i*n+j) wd) :
    Read ctx 2 (registers s (locals l p n i) as₀)
      (slot cs 62 (yop .mload [yop .mload [cursor j]])) (.field (scalar l wd)) := by
  have hr := ha.records _ _ hx
  have hu := hx.cell ha.toAssets
  exact Read.load (by decide) (Read.address (by decide)
    (read_cursor ha.refs.supply) (cell_safe ha.table (hx.bound ha.toAssets)) hr.1 hr.2)
    hu.safe hu.load

theorem Rolled.apply_row (h : Rolled cs l n m p es s) (hc : es[i]? = some entry) :
    Raw cs ctx 61 320 (registers s (locals l p n i) (prefixRows l n m es i))
      ((List.range n).map staged)
      (registers s (locals l p n i) (prefixRows l n m es (i+1))) := by
  have hi := (List.getElem?_eq_some_iff.mp hc).choose
  have hj := lt_of_lt_of_le hi h.count
  have hw := h.width entry (List.mem_of_getElem? hc)
  have hl := h.toAssets.length hi.le
  let state := mixing s (locals l p n i) (prefixRows l n m es i) (row l entry) (powTerm 2 i)
  have ht : Raw cs ctx 61 320 (state 0) ((List.range n).map staged) (state n) := by
    apply Raw.map state (by decide)
    intro j h'
    have hk := List.getElem?_eq_getElem (show j < entry.evals.length by omega)
    have hx : Index n es (i*n+j) entry.evals[j] := ⟨i,j,entry,hc,hk,rfl⟩
    exact mix_step h.refs.supply (by decide) fresh_locals (show j < (prefixRows l n m es i).length by omega)
      (row_at hk) (h.source hx)
      (Read.localAt (by decide) (D := 62) (by decide) h.refs.supply (by decide +kernel) rfl)
  have hend : state n = registers s (locals l p n i)
      (combineRow (prefixRows l n m es i) (row l entry,powTerm 2 i)) := by
    have hh := mix_end (s := s) (ls := locals l p n i) (w₀ := powTerm 2 i)
      ((row_size (l := l)).trans (hw.trans hl.symm))
    rw [hl] at hh
    exact hh
  rw [hend,show state 0 = registers s (locals l p n i) (prefixRows l n m es i) from mix_zero] at ht
  rw [successor hc hj]
  exact ht

#assert_axioms Rolled.apply_row [propext, Classical.choice, Quot.sound] native []

end Evaluations

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
