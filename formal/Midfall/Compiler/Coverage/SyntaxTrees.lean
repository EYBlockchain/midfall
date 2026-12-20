import Midfall.Compiler.Coverage.SyntaxRead
import Midfall.Compiler.Coverage.Vm.Tree

/-! Depth and arity of typed arithmetic stores. These proofs use only
the numerical read bounds and do not depend on the surrounding scope. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Typing

open Midfall Midfall.Generator Midfall.Lowering
open Scope Backend
open Source (Table Body)
open YulSemantics.EVM
open Inline (inExpr inlineScan boundOf)

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

variable {u x : String} {a sh xs ys : Names} {γ δ : Ctx} {cs : Table} {b : Body} {s : S}

open Direct (Tree Write num)
open Midfall.Assumptions (r)
open Writes (Reads Shape Fits depth Valid)

variable {d : Nat} {t : Tree} {w : Write} {ws : List Write} {p : Nat}

theorem typed_num (a : Names) (γ : Ctx) (h : p < 2^256) (hd : 1 ≤ d) :
    expr d a γ 1 (num p) = true := by
  cases d with
  | zero => cases hd
  | succ d =>
    rw [num,expr,decide_eq_true_eq]
    exact ⟨rfl,h⟩

theorem typed_r (a : Names) (γ : Ctx) (hd : 1 ≤ d) : expr d a γ 1 (num r) = true :=
  typed_num _ _ (by decide +kernel) hd

theorem typed_two {n : Nat} {op : YulSemantics.EVM.Op} {x y : E}
    (ho : Scope.builtin op = some (2,n)) (hx : expr d a γ 1 x = true)
    (hy : expr d a γ 1 y = true) : expr (d+1) a γ n (.builtin op [x,y]) = true := by
  rw [expr,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨ho,Bool.and_eq_true_iff.mpr ⟨hx,Bool.and_eq_true_iff.mpr ⟨hy,rfl⟩⟩⟩

theorem typed_field {op : YulSemantics.EVM.Op} {x y : E} (hd : 1 ≤ d)
    (ho : Scope.builtin op = some (3,1)) (hx : expr d a γ 1 x = true)
    (hy : expr d a γ 1 y = true) : expr (d+1) a γ 1 (.builtin op [x,y,num r]) = true := by
  rw [expr,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨ho,Bool.and_eq_true_iff.mpr ⟨hx,Bool.and_eq_true_iff.mpr
    ⟨hy,Bool.and_eq_true_iff.mpr ⟨typed_r _ _ hd,rfl⟩⟩⟩⟩

theorem tree (a : Names) (γ : Ctx) (ht : Writes.Shape d t) :
    expr d a γ 1 t.emit = true := by
  induction t generalizing d with
  | lit w => exact typed_num _ _ w.isLt ht.2
  | load p =>
    obtain ⟨⟨_,hp⟩,hd⟩ := ht
    change 2 ≤ d at hd
    cases d with
    | zero => contradiction
    | succ d =>
      rw [Tree.emit,expr,Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨rfl,Bool.and_eq_true_iff.mpr ⟨typed_num _ _ (by omega) (by omega),rfl⟩⟩
  | plus x y ih jh | times x y ih jh =>
    obtain ⟨⟨hx,hy⟩,hd⟩ := ht
    change max (depth x) (depth y) + 1 ≤ d at hd
    have := Writes.positive x
    cases d with
    | zero => omega
    | succ d =>
      rw [Tree.emit]
      exact typed_field (by omega) rfl (ih ⟨hx,by omega⟩) (jh ⟨hy,by omega⟩)
  | neg x ih =>
    obtain ⟨hx,hd⟩ := ht
    change depth x + 2 ≤ d at hd
    have := Writes.positive x
    match d with
    | 0 | 1 => omega
    | d+2 =>
      rw [Tree.emit]
      exact typed_field (by omega) rfl (typed_num _ _ (by decide) (by omega))
        (typed_two rfl (typed_r _ _ (by omega)) (ih ⟨hx,by omega⟩))

theorem store (a : Names) (γ : Ctx) (hw : Fits d w) :
    expr (d+1) a γ 0 (.builtin .mstore [num w.dst,w.rhs.emit]) = true := by
  obtain ⟨⟨_,hp⟩,ht⟩ := hw
  exact typed_two rfl (typed_num _ _ (by omega) ((Writes.positive _).trans ht.2)) (tree _ _ ht)

#assert_axioms typed_num [propext, Classical.choice, Quot.sound] native []
#assert_axioms typed_two [propext, Classical.choice, Quot.sound] native []
#assert_axioms typed_field [propext, Classical.choice, Quot.sound] native []
#assert_axioms tree [propext, Classical.choice, Quot.sound] native []
#assert_axioms store [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Typing
