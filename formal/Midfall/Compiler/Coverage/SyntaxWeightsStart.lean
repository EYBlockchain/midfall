import Midfall.Compiler.Coverage.SyntaxWeightsStep

/-! Initialize exact sweep pointers after the domain-squaring loop. -/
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


def started (W : Weights.Config) (xs : Vars) (h : Heap) (ys : Vars) (k : Heap) :=
  (∃ xx xn root, ys = row W false root (values W xx xn xs) 0) ∧ k = h

theorem start_run (hw : Valid cell W) (hr : get xs "r" = some (.number Vm.Execution.modulus)) :
    Runs key boundary fs xs h W.start (started W xs h) 144 := by
  obtain ⟨hl,hu⟩ := hw.read (i := 128) (by decide)
  have he : W.x+32 ≤ 2^256 := by
    have := hw.x
    have := hw.toFits.bounds
    omega
  apply Exec.thenExact (Exec.introOne (Atom.num W.k (by decide)))
  apply Exec.thenExact (Exec.introOne (Atom.wordLoad (n := 2)
    (.num W.x (by decide)) hw.xFloor he (by decide) (by decide)))
  apply Exec.thenExact (Exec.introOne
    (Atom.var (x := "x") (v := read key h W.x) rfl (by decide)))
  apply Exec.cons ((square_run (xx := read key h W.x) (xn := read key h W.x) hw hr).cost
    (by have := hw.k; omega))
  rintro _ m ⟨⟨y,rfl⟩,hm⟩
  subst m
  apply Exec.thenExact (Exec.introOne (Atom.wordLoad (n := 2)
    (.num W.omega (by decide)) hl hu (by decide) (by decide)))
  apply Exec.thenExact (Exec.introOne (Atom.num W.d (by decide)))
  apply Exec.thenExact (Exec.introOne (Atom.plus (n := 2)
    (.var (v := .number (word W.d)) rfl (by decide)) (.num _ (by decide))
    (by decide) (by decide)))
  apply Runs.cost (m := 1) _ (by decide)
  apply Runs.nil
  rw [show W.count * 32 = 32 * W.count from Nat.mul_comm _ _]
  exact ⟨⟨read key h W.x,y,read key h W.omega,rfl⟩,rfl⟩

#assert_axioms start_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
