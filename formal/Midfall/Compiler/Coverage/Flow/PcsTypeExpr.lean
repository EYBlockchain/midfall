import Midfall.Compiler.Coverage.Flow.PcsTypeNames

/-! A depth-indexed typing algebra for the literal and call fragment used by the PCS emitter. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2
open YulSemantics.EVM
open Scope (S E Ctx Names prototypes expressionAllowance)
open Source (Body)
open GenAst GenAstPcs

namespace PcsTyping

set_option maxRecDepth 32768
set_option maxHeartbeats 590000

open Syntax.Typing (Name atom main common line expr seq region region_eq seq_append)
open PcsCode (numbered)
open PcsText (Readable stems stem)
variable {s t u : String} {b c : Body} {x y z : E} {γ : Ctx}
    {n i j k p d ar : Nat} {sets : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

variable {e f g : Env} {v : Pool}

def depth (d : Nat) := expressionAllowance - d

def Check (e : Env) (d ar : Nat) (x : E) : Prop :=
  ∀ ⦃γ : Ctx⦄, Fits e γ → expr (depth d) Syntax.Typing.common γ ar x = true

inductive Args (e : Env) (d : Nat) : List E → Prop where
  | nil : Args e d []
  | cons {x : E} {xs : List E} : Check e d 1 x → Args e d xs → Args e d (x::xs)

theorem shrinks (h : d < 64) : depth d = depth (d+1) + 1 := by
  unfold depth expressionAllowance
  omega

theorem Args.checked {xs : List E} (h : Args e d xs) (hg : Fits e γ) :
    xs.all (expr (depth d) Syntax.Typing.common γ 1) = true := by
  induction h with
  | nil => rfl
  | cons hc _ ih => rw [List.all_cons,hc hg,ih]; rfl

theorem number (hd : d < 64) (hn : n < 2^256) : Check e d 1 (ylit n) := by
  intro γ _
  rw [ylit,shrinks hd,expr,decide_eq_true_eq]
  exact ⟨rfl,hn⟩

theorem variableCheck (hd : d < 64) (hx : e.Var s) : Check e d 1 (yvar s) := by
  intro γ hg
  rw [yvar,shrinks hd,expr,decide_eq_true_eq]
  exact ⟨rfl,.inl ((hg.member _).mpr hx)⟩

theorem fixed (hd : d < 64) (hx : s ∈ e.fixed) : Check e d 1 (yvar s) :=
  variableCheck hd (.fix hx)

theorem outer (hd : d < 64) (hx : s ∈ main.vars) : Check e d 1 (yvar s) :=
  variableCheck hd (.outer hx)

theorem named (hd : d < 64) (hs : s ∈ stems) (hi : e.tags s i) :
    Check e d 1 (yvar (numbered s i)) :=
  variableCheck hd (.number hs hi)

theorem constant (hd : d < 64) (hx : s ∈ Syntax.Typing.common) : Check e d 1 (yvar s) := by
  intro γ _
  rw [yvar,shrinks hd,expr,decide_eq_true_eq]
  refine ⟨rfl,.inr ⟨?_,hx⟩⟩
  unfold Syntax.Typing.inlinerGap Inline.exprFuel depth expressionAllowance
  omega

theorem builtin (hd : d < 64) {op : YulSemantics.EVM.Op} {xs : List E}
    (hop : Scope.builtin op = some (xs.length,ar))
    (h : Args e (d+1) xs) : Check e d ar (yop op xs) := by
  intro γ hg
  rw [yop,shrinks hd,expr,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨hop,h.checked hg⟩

theorem invert (hd : d < 64) (hx : Check e (d+1) 1 x) :
    Check e d 1 (ycall "scalar_inv" [x]) := by
  intro γ hg
  rw [ycall,shrinks hd,expr,Bool.and_eq_true,decide_eq_true_eq,hg.functions]
  exact ⟨by rw [List.length_singleton]; decide +kernel,(Args.cons hx .nil).checked hg⟩

theorem op01 {op : YulSemantics.EVM.Op} (hd : d < 64)
    (hop : Scope.builtin op = some (0,1))

    : Check e d 1 (yop op []) :=
  builtin hd hop .nil

theorem op11 {op : YulSemantics.EVM.Op} {x0 : E} (hd : d < 64)
    (hop : Scope.builtin op = some (1,1))
    (hx0 : Check e (d+1) 1 x0)
    : Check e d 1 (yop op [x0]) :=
  builtin hd hop (.cons hx0 .nil)

theorem op21 {op : YulSemantics.EVM.Op} {x0 x1 : E} (hd : d < 64)
    (hop : Scope.builtin op = some (2,1))
    (hx0 : Check e (d+1) 1 x0)
    (hx1 : Check e (d+1) 1 x1)
    : Check e d 1 (yop op [x0,x1]) :=
  builtin hd hop (.cons hx0 (.cons hx1 .nil))

theorem op20 {op : YulSemantics.EVM.Op} {x0 x1 : E} (hd : d < 64)
    (hop : Scope.builtin op = some (2,0))
    (hx0 : Check e (d+1) 1 x0)
    (hx1 : Check e (d+1) 1 x1)
    : Check e d 0 (yop op [x0,x1]) :=
  builtin hd hop (.cons hx0 (.cons hx1 .nil))

theorem op31 {op : YulSemantics.EVM.Op} {x0 x1 x2 : E} (hd : d < 64)
    (hop : Scope.builtin op = some (3,1))
    (hx0 : Check e (d+1) 1 x0)
    (hx1 : Check e (d+1) 1 x1)
    (hx2 : Check e (d+1) 1 x2)
    : Check e d 1 (yop op [x0,x1,x2]) :=
  builtin hd hop (.cons hx0 (.cons hx1 (.cons hx2 .nil)))

theorem op30 {op : YulSemantics.EVM.Op} {x0 x1 x2 : E} (hd : d < 64)
    (hop : Scope.builtin op = some (3,0))
    (hx0 : Check e (d+1) 1 x0)
    (hx1 : Check e (d+1) 1 x1)
    (hx2 : Check e (d+1) 1 x2)
    : Check e d 0 (yop op [x0,x1,x2]) :=
  builtin hd hop (.cons hx0 (.cons hx1 (.cons hx2 .nil)))

theorem op61 {op : YulSemantics.EVM.Op} {x0 x1 x2 x3 x4 x5 : E} (hd : d < 64)
    (hop : Scope.builtin op = some (6,1))
    (hx0 : Check e (d+1) 1 x0)
    (hx1 : Check e (d+1) 1 x1)
    (hx2 : Check e (d+1) 1 x2)
    (hx3 : Check e (d+1) 1 x3)
    (hx4 : Check e (d+1) 1 x4)
    (hx5 : Check e (d+1) 1 x5)
    : Check e d 1 (yop op [x0,x1,x2,x3,x4,x5]) :=
  builtin hd hop (.cons hx0 (.cons hx1 (.cons hx2 (.cons hx3 (.cons hx4 (.cons hx5 .nil))))))

theorem pointer {v : Generator.Value} (hd : d < 64) (h : Readable v) :
    Check e d 1 (valueExpr v) := by
  cases h with
  | @number n hn =>
    simp only [valueExpr,Int.natCast_nonneg,ite_true,Int.toNat_natCast]
    exact number hd hn
  | named _ hc => exact constant hd hc

theorem word {w : Generator.Word} (hd : d + 1 < 64) (h : Readable w.ptr.value) :
    Check e d 1 (wordExpr w) := by
  unfold wordExpr
  split <;> exact op11 (by omega) rfl (pointer hd h)

#assert_axioms word [propext, Classical.choice, Quot.sound] native []
#assert_axioms invert [propext, Classical.choice, Quot.sound] native []
#assert_axioms op61 [propext, Classical.choice, Quot.sound] native []

end PcsTyping

end Midfall.CheckedGenerator.Coverage.Flow
