import Midfall.Compiler.Coverage.SyntaxWeightsRow

/-! A row writes one denominator or weight and advances one word. -/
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


theorem row_step (hw : Valid cell W) (hi : i < W.count)
    (hx : get xs "x" = some xx) (hr : get xs "r" = some (.number Vm.Execution.modulus)) :
    Exec key boundary fs (rowVars W second root gp xs i) h
      (.block (sweepBody (rowExpr second)))
      (Exact (rowVars W second root .unknown xs i) (forget h (W.d+32*i) 32)) 64 := by
  obtain ⟨hl,hu,_⟩ := hw.slot hi.le
  apply Exec.block (after := Exact (rowVars W second root .unknown xs i) (forget h (W.d+32*i) 32))
  · apply Exec.thenExact (Exec.store
      (Atom.var (v := .number (word (W.d+32*i))) (by cases second <;> rfl) (by decide))
      (row_value hw hi hx hr) hl hu (by decide) (by decide))
    exact (Exec.setOne (Free.modular (n := 2) (.inl rfl)
      (Atom.var (v := gp) rfl (by decide)).free
      (Atom.var (v := root) (by cases second <;> rfl) (by decide)).free
      (Atom.var (v := .number Vm.Execution.modulus) (by cases second <;> exact hr)
        (by decide)).free (by decide) (by decide))).one (by decide)
  · rintro _ _ ⟨rfl,rfl⟩
    simp [Exact,restore,rowVars]

theorem row_next :
    Exec key boundary fs (rowVars W second root gp xs i) h (.block sweepPost)
      (Exact (rowVars W second root gp xs (i+1)) h) 64 := by
  apply Exec.block (after := Exact (rowVars W second root gp xs (i+1)) h)
  · apply Exec.thenExact (Exec.setOne (Atom.plus (n := 2)
      (Atom.var (v := .number (word (W.d+32*i))) (by cases second <;> rfl) (by decide))
      (.num 32 (by decide)) (by decide) (by decide)))
    apply Runs.cost (m := 1) _ (by decide)
    apply Runs.nil
    dsimp only [rowVars,row]
    rw [show W.d+32*(i+1) = W.d+32*i+32 by omega]
    cases second <;> exact ⟨rfl,rfl⟩
  · rintro _ _ ⟨rfl,rfl⟩
    simp [Exact,restore,rowVars,row]

#assert_axioms row_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms row_next [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
