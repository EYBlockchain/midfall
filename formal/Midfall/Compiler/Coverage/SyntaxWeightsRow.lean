import Midfall.Compiler.Coverage.SyntaxWeightsSquare

/-! Both Lagrange passes share one monotone pointer loop. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
open Midfall Midfall.Yul
open Scope (S E Names)
open Source (Body)
open YulSemantics.EVM
open Permissions
open Budget (count)

set_option maxRecDepth 32768
set_option maxHeartbeats 1600000

variable {α β : Type} {key : Option (List UInt8)} {lim n m d : Nat} {fs : Funs}
  {xs ys : Vars} {h k : Heap} {v : Value} {vs : Values} {x : String}
  {e : E} {s : S} {b : Body}

open Direct (num word)
variable {a c f g t : E} {u w : Value} {p q i j z : Nat}
  {post : Vars → Heap → Prop} {ePost : Values → Heap → Prop}

open Weights.Config (omega first weight count stop zero limit publicStop start square squareTest
  squarePost squareBody sweep sweepInit sweepTest sweepBody sweepPost denomExpr weightExpr
  batchArgs conditional invert blind blindTest blindInit blindPost blindBody instanceInit
  instanceTest instancePost instanceBody evaluateInstance save failure)
open Keys (Active)
variable {cell : Cell} {W : Weights.Config} {gp xx xn root common flag suc base : Value}
  {cs : Source.Table} {zs : Vars}

variable {second : Bool}


def prefixVars (second : Bool) : Vars :=
  if second then [("l_i_common",.unknown),("x_n_minus_1",.unknown)] else []

def row (W : Weights.Config) (second : Bool) (root : Value) (xs : Vars) (i : Nat) :=
  prefixVars second ++ [("mptr_end",.number (word W.stop)),
    ("mptr",.number (word (W.d+32*i))),("omega",root)] ++ xs

def rowVars (W : Weights.Config) (second : Bool) (root gp : Value) (xs : Vars) (i : Nat) :=
  ("pow_of_omega",gp)::row W second root xs i

def rowExpr (second : Bool) := if second then weightExpr else denomExpr

def AtRow (cell : Cell) (W : Weights.Config) (second : Bool) (root : Value) (xs : Vars)
    (i : Nat) (ys : Vars) (k : Heap) : Prop :=
  (∃ gp, ys = rowVars W second root gp xs i) ∧ Saved cell k

theorem row_compare (hw : Valid cell W) (hi : i ≤ W.count) :
    Atom key boundary fs (rowVars W second root gp xs i) h sweepTest
      (.number (if i < W.count then 1 else 0)) 16 := by
  have hh := hw.bounds
  unfold stop at hh
  rw [show (if i < W.count then (1 : U256) else 0) =
    (if W.d+32*i < W.d+32*W.count then 1 else 0)
      by split <;> split <;> first | rfl | omega]
  exact Atom.lt (n := 2)
    (.var (v := .number (word (W.d+32*i))) (by cases second <;> rfl) (by decide))
    (.var (v := .number (word W.stop)) (by cases second <;> rfl) (by decide))
    (by decide) (by omega) (by omega) (by decide)

theorem row_value (hw : Valid cell W) (hi : i < W.count)
    (hx : get xs "x" = some xx) (hr : get xs "r" = some (.number Vm.Execution.modulus)) :
    Atom key boundary fs (rowVars W second root gp xs i) h (rowExpr second) .unknown 32 := by
  cases second with
  | false =>
    exact Free.modular (n := 16) (.inr rfl)
      (Atom.var (v := xx) (by exact hx) (by decide)).free
      (Free.two (n := 2) rfl (Atom.var (v := .number Vm.Execution.modulus)
        (by exact hr) (by decide)).free (Atom.var (v := gp) rfl (by decide)).free
        (by decide) (by decide))
      (Atom.var (v := .number Vm.Execution.modulus) (by exact hr) (by decide)).free
      (by decide) (by decide)
  | true =>
    obtain ⟨hl,hu,_⟩ := hw.slot hi.le
    exact Free.modular (n := 20) (.inl rfl)
      (Atom.var (v := .unknown) rfl (by decide)).free
      (Free.modular (n := 10) (.inl rfl)
        ((Atom.var (v := .number (word (W.d+32*i))) rfl (n := 2)
          (by decide)).wordLoad hl hu (by decide) (by decide)).free
        (Atom.var (v := gp) rfl (by decide)).free
        (Atom.var (v := .number Vm.Execution.modulus) (by exact hr) (by decide)).free
        (by decide) (by decide)).free
      (Atom.var (v := .number Vm.Execution.modulus) (by exact hr) (by decide)).free
      (by decide) (by decide)

#assert_axioms row_compare [propext, Classical.choice, Quot.sound] native []
#assert_axioms row_value [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
