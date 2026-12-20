import Midfall.Compiler.Coverage.SyntaxWeightsInstance

/-! The six result words fit, and each store preserves the loaded verification key. -/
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


def locals (W : Weights.Config) (xx xn root flag w v top bot middle : Value) (xs : Vars) : Vars :=
  [("l_0",middle),("l_last",bot),("x_n_minus_1_inv",top)] ++
    evaluated W (baseVars W xx xn root flag xs true W.count) w v

def Final (cell : Cell) (W : Weights.Config) (xs ys : Vars) (k : Heap) : Prop :=
  (∃ zs xx xn root bad w v top bot middle,
    ys = locals W xx xn root bad w v top bot middle zs ∧ Active zs ∧ keys zs = keys xs) ∧ Saved cell k

theorem save_run (hw : Valid cell W) (hs : Saved cell h) (ha : Active zs)
    (hk : keys zs = keys xs) :
    Runs key boundary fs (evaluated W (baseVars W xx xn root flag zs true W.count) w v)
      h W.save (Final cell W xs) 64 := by
  obtain ⟨hl,hu,_⟩ := hw.slot (i := W.count) le_rfl
  obtain ⟨bl,bu,_⟩ := hw.slot (i := 0) (by omega)
  obtain ⟨ml,mu,_⟩ := hw.slot (i := W.m) (by unfold Weights.Config.count Weights.nodeCount; omega)
  apply Exec.thenExact (Exec.introOne (Atom.wordLoad (n := 2)
    (.var (v := .number (word W.stop)) rfl (by decide)) hl hu (by decide) (by decide)))
  apply Exec.thenExact (Exec.introOne (Atom.wordLoad (n := 2)
    (.num W.d (by decide)) bl bu (by decide) (by decide)))
  apply Exec.thenExact (Exec.introOne (Atom.wordLoad (n := 6)
    (Atom.plus (n := 2) (.num W.d (by decide)) (.num (W.m*32) (by decide))
      (by decide) (by decide)) (by rw [Nat.mul_comm W.m 32]; exact ml)
      (by rw [Nat.mul_comm W.m 32]; exact mu) (by decide) (by decide)))
  rw [Nat.mul_comm W.m 32]
  obtain ⟨l0,u0,a0⟩ := hw.output (i := 0) (by decide)
  apply Exec.thenExact (Exec.store (n := 2)
    (.num W.out (by decide))
    (.var (v := xn) rfl (by decide)) l0 u0 (by decide) (by decide))
  obtain ⟨l1,u1,a1⟩ := hw.output (i := 32) (by decide)
  apply Exec.thenExact (Exec.store (n := 2)
    (.num (W.out+32) (by decide))
    (.var (v := read key h W.stop) rfl (by decide)) l1 u1 (by decide) (by decide))
  obtain ⟨l2,u2,a2⟩ := hw.output (i := 64) (by decide)
  apply Exec.thenExact (Exec.store (n := 2)
    (.num (W.out+64) (by decide))
    (.var (v := read key h W.d) rfl (by decide)) l2 u2 (by decide) (by decide))
  obtain ⟨l3,u3,a3⟩ := hw.output (i := 96) (by decide)
  apply Exec.thenExact (Exec.store (n := 2)
    (.num (W.out+96) (by decide))
    (.var (v := w) rfl (by decide)) l3 u3 (by decide) (by decide))
  obtain ⟨l4,u4,a4⟩ := hw.output (i := 128) (by decide)
  apply Exec.thenExact (Exec.store (n := 2)
    (.num (W.out+128) (by decide))
    (.var (v := read key h W.zero) rfl (by decide)) l4 u4 (by decide) (by decide))
  obtain ⟨l5,u5,a5⟩ := hw.output (i := 160) (by decide)
  apply Exec.thenExact (Exec.store (n := 2)
    (.num (W.out+160) (by decide))
    (.var (v := v) rfl (by decide)) l5 u5 (by decide) (by decide))
  apply Runs.cost (m := 1) _ (by decide)
  apply Runs.nil
  refine ⟨⟨zs,xx,xn,root,flag,w,v,read key h W.stop,read key h W.d,read key h W.zero,
    rfl,ha,hk⟩,?_⟩
  exact ((((((hs.store a0 _).store a1 _).store a2 _).store a3 _).store a4 _).store a5 _)

#assert_axioms save_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
