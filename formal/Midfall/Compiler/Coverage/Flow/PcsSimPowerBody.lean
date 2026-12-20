import Midfall.Compiler.Coverage.Flow.PcsSimPowerState

/-! One exact x₁ iteration, including both updates, the mask and the output address. -/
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

theorem move (h : Input cs ctx l n s) :
    Raw cs ctx 61 320 (counter (inv l s i) i)
      [yset "p" (yop .add [yvar "p",ylit wordBytes])] (afterP l s i) := by
  have hx : get "p" (counter (inv l s i) i).vars = some (.known (cellAt (addr l) i)) := rfl
  have he : set "p" (.known (cellAt (addr l) i + wordBytes)) (counter (inv l s i) i).vars =
      some (afterP l s i).vars := by rw [show wordBytes = 32 by rfl,← cell_next]; rfl
  exact Raw.assign (by decide) (Read.add (by decide)
    (Read.localAt (by decide) (D := 63) (by decide) h.refs.supply (by decide +kernel) hx)
    (Read.number (by decide) wordBytes)) he

theorem multiply (h : Input cs ctx l n s) :
    Raw cs ctx 61 320 (afterP l s i)
      [yset "acc" (yop .mulmod [yvar "acc",yvar "x1",yvar "r"])] (afterAcc l s i) := by
  have hx : get "x1" (afterP l s i).vars = some (.field (x1At l)) := rfl
  have hr : get "r" (afterP l s i).vars = some R := rfl
  exact Raw.assign (ls := (afterAcc l s i).vars) (by decide) (Read.mul (by decide)
    (accum h)
    (Read.localAt (by decide) (D := 63) (by decide) h.refs.supply (by decide +kernel) hx).scalar
    (Read.localAt (by decide) (D := 63) (by decide) h.refs.supply (by decide +kernel) hr)) rfl

theorem masked (h : Input cs ctx l n s) (hi : i+1 < n) :
    Raw cs ctx 61 320 (afterAcc l s i)
      [yexpr (yop .mstore [yvar "p",yop .and [yvar "acc",truncMaskExpr]])]
      (counter (inv l s (i+1)) i) := by
  have hp : get "p" (afterAcc l s i).vars = some (.known (cellAt (addr l) (i+1))) := rfl
  have ha : get "acc" (afterAcc l s i).vars = some (.field (fullPower (x1At l) (i+1))) := rfl
  rw [PcsText.mask_eq]
  exact Raw.store (d := 60) (k := 320) (v := .field (powTerm 2 (i+1))) (by decide) (Read.localAt (by decide) (by decide)
    h.refs.supply (by decide +kernel) hp) (Read.mask (by decide)
      (Read.localAt (by decide) (D := 62) (by decide) h.refs.supply (by decide +kernel) ha).scalar
      (Read.number (by decide) _) (h.masks i (by omega))) (cell_safe h.safe hi)

theorem walk (h : Input cs ctx l n s) :
    RawWalk cs ctx 61 (inv l s) body 0 (n-1) := by
  intro i _ hi
  refine ⟨counter (inv l s (i+1)) i,
    (move h).cons ((multiply h).cons (masked h (by omega))),?_⟩
  rfl

#assert_axioms walk [propext, Classical.choice, Quot.sound] native []

end Powers

end PcsSim

end Midfall.CheckedGenerator.Coverage.Flow
