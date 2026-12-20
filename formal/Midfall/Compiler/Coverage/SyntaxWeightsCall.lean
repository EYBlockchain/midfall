import Midfall.Compiler.Coverage.SyntaxWeightsStart
import Midfall.Compiler.Coverage.SyntaxWeightsSweep

/-! Pass the exact denominator window to the checked batch routine and rejoin its mutable flags. -/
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


def outer (xs : Vars) (flag : Value) := ("lagrange_precompile_failed",flag)::xs

def before (W : Weights.Config) (xx xn root flag : Value) (xs : Vars) :=
  ("x_n_minus_1",Value.unknown)::row W false root (values W xx xn (outer xs flag)) W.count

def header (W : Weights.Config) (xx xn root : Value) : Vars :=
  [("x_n_minus_1",.unknown),("mptr_end",.number (word W.stop)),
    ("mptr",.number (word W.stop)),("omega",root),("x_n",xn),("x",xx),
    ("k",.number (word W.k))]

theorem before_eq : before W xx xn root flag xs = header W xx xn root ++ outer xs flag := rfl

theorem call (hw : Valid cell W) (hb : Batch.Book fs) (hh : Saved cell h) (ha : Active xs) :
    Eval key boundary fs (before W xx xn root flag xs) h (.call "batch_invert" W.batchArgs)
      (Batch.Output cell) (W.count+216) := by
  obtain ⟨suc,hs⟩ := get_of_key ha.2
  have ht : Atom key boundary fs (before W xx xn root flag xs) h
      (.builtin .add [.var "mptr_end",num 32])
      (.number (word (W.d+32*(W.count-1+2)))) (W.count+210) := by
    have := hw.toFits.count_pos
    rw [show W.d+32*(W.count-1+2) = W.stop+32 by unfold stop; omega]
    exact Atom.plus (n := 2) (.var (v := .number (word W.stop)) rfl (by decide))
      (.num _ (by decide)) (by decide) (by omega)
  apply Eval.call (Args.exact (n := W.count+210) (by omega)
    (.cons (Atom.var (x := "success") (v := suc) (by exact hs) (by omega))
      (.cons (Atom.num W.d (by omega)) (.cons ht
        (.cons (Atom.num W.scratch (by omega))
          (.cons (Atom.var (x := "r") (v := .number Vm.Execution.modulus)
            (by exact ha.1) (by omega)) .nil))))))
  rintro d hd _ _ ⟨rfl,rfl⟩
  apply Batch.invoke hw.batch hh hb
  change W.count+210+5 ≤ d at hd
  omega

theorem join_before (u y : Value) :
    ∃ z, joinVars (before W xx xn root flag xs)
        (before W xx xn root u (Permissions.set xs "success" y)) =
      some (before W xx xn root (if flag = u then flag else .unknown)
        (Permissions.set xs "success" z)) := by
  obtain ⟨z,hz⟩ := join_set xs "success" y
  refine ⟨z,?_⟩
  rw [before_eq,before_eq,before_eq]
  apply join_prefix
  simp [outer,joinVars,hz]

#assert_axioms before_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms call [propext, Classical.choice, Quot.sound] native []
#assert_axioms join_before [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
