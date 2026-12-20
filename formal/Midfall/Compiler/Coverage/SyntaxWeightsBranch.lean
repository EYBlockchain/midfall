import Midfall.Compiler.Coverage.SyntaxWeightsCall

/-! The optional inversion preserves the exact modulus and all outer names after joining both paths. -/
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


def Mutated (cell : Cell) (W : Weights.Config) (xx xn root : Value)
    (xs ys : Vars) (k : Heap) : Prop :=
  (∃ ret bad, ys = before W xx xn root bad (Permissions.set xs "success" ret)) ∧ Saved cell k

def Joined (cell : Cell) (W : Weights.Config) (xx xn root : Value)
    (xs ys : Vars) (k : Heap) : Prop :=
  (∃ zs bad, ys = before W xx xn root bad zs ∧ Active zs ∧ keys zs = keys xs) ∧ Saved cell k

theorem call_block (hw : Valid cell W) (hb : Batch.Book fs) (hh : Saved cell h)
    (ha : Active xs) :
    Exec key boundary fs (before W xx xn root flag xs) h
      (.block [.assign ["success","lagrange_precompile_failed"] (.call "batch_invert" W.batchArgs)])
      (Mutated cell W xx xn root xs) (W.count+219) := by
  apply Exec.block (after := Mutated cell W xx xn root xs)
  · apply Exec.one _ (by omega)
    apply Exec.assign (call hw hb.push hh ha)
    rintro _ _ ⟨⟨ret,bad,rfl⟩,hs⟩
    exact ⟨⟨ret,bad,rfl⟩,hs⟩
  · rintro _ _ ⟨⟨ret,bad,rfl⟩,hs⟩
    refine ⟨⟨ret,bad,?_⟩,hs⟩
    have hl := congrArg List.length (keys_set xs "success" ret)
    simp only [keys,List.length_map] at hl
    simp [restore,before_eq,outer,hl]

theorem conditional_run (hw : Valid cell W) (hb : Batch.Book fs) (hh : Saved cell h)
    (ha : Active xs) :
    Exec key boundary fs (before W xx xn root flag xs) h W.conditional
      (Joined cell W xx xn root xs) (W.count+220) := by
  apply Exec.conditional (Atom.var (x := "x_n_minus_1") rfl (by omega))
    (call_block hw hb hh ha) ⟨⟨xs,flag,rfl,ha,rfl⟩,hh⟩
  rintro _ _ ⟨⟨ret,bad,rfl⟩,hs⟩
  obtain ⟨z,hz⟩ := join_before (xs := xs) (W := W) (xx := xx) (xn := xn) (root := root)
    (flag := flag) bad ret
  exact ⟨_,hz,⟨_,_,rfl,active_set ha z,keys_set _ _ _⟩,hh.meet hs⟩

#assert_axioms call_block [propext, Classical.choice, Quot.sound] native []
#assert_axioms conditional_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
