import Midfall.Compiler.Scope.Names

/-! Structural depth shared by the symbolic opening pass and the memory-access check.
Every sequential statement costs one unit. Nested statement blocks and both
directions of the rotation walk contribute their exact syntax size. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage.Syntax.Budget
open Scope (S)
open Source (Body)

def inside (size : Body → Nat) : S → Nat
  | .block b | .funDef _ _ _ b | .cond _ b => size b
  | .switch _ branches alt =>
    (branches.map fun b => size b.2).sum + size (alt.getD [])
  | .forLoop init _ post b => size init + size post + size b
  | _ => 0

def count : Nat → Body → Nat
  | 0,b => b.length
  | d+1,b => (b.map fun s => 1 + inside (count d) s).sum

theorem nil (d : Nat) : count d [] = 0 := by cases d <;> rfl

theorem cons (d : Nat) (s : S) (b : Body) :
    count (d+1) (s::b) = 1 + inside (count d) s + count (d+1) b := by
  rw [count,List.map_cons,List.sum_cons,count]

theorem append (d : Nat) (a b : Body) :
    count d (a ++ b) = count d a + count d b := by
  cases d with
  | zero => exact List.length_append
  | succ d => simp only [count,List.map_append,List.sum_append]

theorem singleton (d : Nat) (s : S) :
    count (d+1) [s] = 1 + inside (count d) s := by rw [cons,nil,Nat.add_zero]

theorem block (d : Nat) (b : Body) :
    count (d+1) [.block b] = 1 + count d b := by rw [singleton,inside]

theorem length (d : Nat) (b : Body) : b.length ≤ count d b := by
  cases d with
  | zero => exact Nat.le_refl _
  | succ d =>
    induction b with
    | nil => exact Nat.le_refl _
    | cons s b ih => rw [List.length_cons,cons]; omega

#assert_axioms append [propext] native []
#assert_axioms block [propext] native []
#assert_axioms length [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Budget
