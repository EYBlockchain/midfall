import Midfall.Compiler.DirectFamilies.Guard
import Midfall.Compiler.DirectSyntax

/-! Cut the constant-substituted Direct block at the two typed write
boundaries. Literal-only arithmetic is stable under the inliner for any
constant table and shadow list. The middle families are evaluated after
the actual substitution with exactly the available descent depth. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct.Structured

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)

open Midfall.Lowering.Inline
open Source (Body Table)

theorem tree_closed (t : Tree) (fuel : Nat) (cs : Table) (sh : List String) :
    inExpr fuel t.emit cs sh = t.emit := by
  induction t generalizing fuel with
  | lit => cases fuel <;> rfl
  | load =>
    cases fuel with
    | zero => rfl
    | succ n => cases n <;> rfl
  | plus x y ix iy | times x y ix iy =>
    cases fuel with
    | zero => rfl
    | succ n =>
      cases n <;> simp only [Tree.emit, inExpr, List.map_cons, List.map_nil, ix, iy, num]
  | neg x ih =>
    cases fuel with
    | zero => rfl
    | succ n =>
      cases n with
      | zero => rfl
      | succ k =>
        cases k <;> simp only [Tree.emit, inExpr, List.map_cons, List.map_nil, ih, num]

private theorem test_closed (x : Term) (cs : Table) (sh : List String) :
    (inlineScan 63 cs sh [test x]).blks = [test x] := by
  change ([.cond (.builtin .iszero [inExpr 63 (asTree x).emit cs sh]) reject] : Body) = _
  rw [tree_closed]
  rfl

private theorem tests_closed (xs : List Term) (cs : Table) (sh : List String) :
    (inlineScan 63 cs sh (xs.map test)).blks = xs.map test := by
  induction xs generalizing sh with
  | nil => rfl
  | cons x xs ih =>
    exact (inlineScan_append 62 cs sh [test x] (xs.map test)).trans
      (congrArg₂ (· ++ ·) (test_closed _ _ _) (ih _))

theorem guard_closed (cs : Table) (O : Output) :
    inlineContractConstants cs (guardBody O) = guardBody O := by
  change ([.block (inlineScan 63 cs [] (O.guards.map test)).blks] : Body) = _
  rw [tests_closed]
  rfl

private theorem write_closed (w : Write) (cs : Table) (sh : List String) :
    (inlineScan 63 cs sh [w.emit]).blks = [w.emit] := by
  change ([.exprStmt (.builtin .mstore [num w.dst, inExpr 63 w.rhs.emit cs sh])] : Body) = _
  rw [tree_closed]
  rfl

private theorem writes_closed (ws : List Write) (cs : Table) (sh : List String) :
    (inlineScan 63 cs sh (ws.map Write.emit)).blks = ws.map Write.emit := by
  induction ws generalizing sh with
  | nil => rfl
  | cons w ws ih =>
    exact (inlineScan_append 62 cs sh [w.emit] (ws.map Write.emit)).trans
      (congrArg₂ (· ++ ·) (write_closed _ _ _) (ih _))

private theorem writes_free (ws : List Write) :
    (ws.map Write.emit).flatMap boundOf = [] := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [ih, Write.emit, boundOf]

def closedFamilies (cs : Table) (fs : Body) : Body := (inlineScan 63 cs [] fs).blks

theorem terms_closed (cs : Table) (b : Build) (fs : Body) :
    inlineContractConstants cs [.block (terms b fs)] =
      [.block (terms b (closedFamilies cs fs))] := by
  change ([.block (inlineScan (62+1) cs [] (terms b fs)).blks] : Body) = _
  unfold terms closedFamilies
  rw [inlineScan_append, inlineScan_append, writes_closed, writes_free, List.append_nil, write_closed]

#assert_axioms guard_closed [propext, Classical.choice, Quot.sound] native []
#assert_axioms terms_closed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct.Structured

