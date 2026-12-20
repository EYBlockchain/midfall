import Midfall.Compiler.Coverage.SyntaxWeightsFrame
import Midfall.Compiler.Coverage.SyntaxMerge

/-! The domain squaring loop consumes only locals at every supported exponent. -/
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


def values (W : Weights.Config) (xx xn : Value) (xs : Vars) : Vars :=
  [("x_n",xn),("x",xx),("k",.number (word W.k))] ++ xs

def sq (W : Weights.Config) (xx xn : Value) (xs : Vars) (i : Nat) :=
  ("idx",.number (word i))::values W xx xn xs

def AtSquare (W : Weights.Config) (xx : Value) (xs : Vars) (h : Heap)
    (i : Nat) (ys : Vars) (k : Heap) : Prop :=
  (∃ xn, ys = sq W xx xn xs i) ∧ k = h

theorem square_check (hw : Valid cell W) (hi : i ≤ W.k) :
    Atom key boundary fs (sq W xx xn xs i) h squareTest
      (.number (if i < W.k then 1 else 0)) 20 :=
  Atom.lt (n := 2) (.var (v := .number (word i)) rfl (by decide))
    (.var (v := .number (word W.k)) rfl (by decide)) (by decide)
    (by have := hw.k; omega) (by have := hw.k; omega) (by decide)

theorem square_step (hr : get xs "r" = some (.number Vm.Execution.modulus)) :
    Exec key boundary fs (sq W xx xn xs i) h (.block squareBody)
      (Exact (sq W xx .unknown xs i) h) 32 := by
  apply Exec.block (after := Exact (sq W xx .unknown xs i) h)
  · exact (Exec.setOne (Free.modular (n := 2) (.inl rfl)
      (Atom.var (v := xn) rfl (by decide)).free (Atom.var (v := xn) rfl (by decide)).free
      (Atom.var (v := .number Vm.Execution.modulus) (by exact hr) (by decide)).free
      (by decide) (by decide))).one (by decide)
  · rintro _ _ ⟨rfl,rfl⟩
    simp [Exact,restore,sq,values]

theorem square_next :
    Exec key boundary fs (sq W xx xn xs i) h (.block squarePost)
      (Exact (sq W xx xn xs (i+1)) h) 32 := by
  apply Exec.block (after := Exact (sq W xx xn xs (i+1)) h)
  · exact (Exec.setOne (Atom.plus (n := 2)
      (.var (v := .number (word i)) rfl (by decide)) (.num 1 (by decide))
      (by decide) (by decide))).one (by decide)
  · rintro _ _ ⟨rfl,rfl⟩
    simp [Exact,restore,sq,values]

theorem square_run (hw : Valid cell W) (hr : get xs "r" = some (.number Vm.Execution.modulus)) :
    Exec key boundary fs (values W xx xn xs) h square
      (fun ys k => (∃ y, ys = values W xx y xs) ∧ k = h) (32+W.k+2) := by
  apply Exec.loop (localPost := AtSquare W xx xs h W.k)
    (after := Exact (sq W xx xn xs 0) h)
  · exact ((Exec.introOne (Atom.num 0 (n := 2) (by decide))).one (by decide)).cost (by omega)
  · rintro _ k ⟨rfl,hk⟩
    subst k
    apply Iter.walk (AtSquare W xx xs h) (AtSquare W xx xs h)
    · rintro i hi _ k ⟨⟨y,rfl⟩,hk⟩
      subst k
      have hc := square_check (xx := xx) (xn := y) (xs := xs) (fs := []::fs)
        (key := key) (h := h) hw hi.le
      rw [ite_eq_left hi] at hc
      exact ⟨1,hc.cost (by decide),by decide⟩
    · rintro i _ _ _ ⟨⟨_,rfl⟩,rfl⟩
      exact (square_step hr).weaken (fun _ _ h' => ⟨⟨_,h'.1⟩,h'.2⟩) le_rfl
    · rintro i _ _ _ ⟨⟨_,rfl⟩,rfl⟩
      exact square_next.weaken (fun _ _ h' => ⟨⟨_,h'.1⟩,h'.2⟩) le_rfl
    · rintro _ k ⟨⟨y,rfl⟩,hk⟩
      subst k
      have hc := square_check (xx := xx) (xn := y) (xs := xs) (fs := []::fs)
        (key := key) (h := h) hw le_rfl
      rw [ite_eq_right (lt_irrefl _)] at hc
      exact ⟨hc.cost (by decide),⟨_,rfl⟩,rfl⟩
    · exact ⟨⟨_,rfl⟩,rfl⟩
  · rintro _ _ ⟨⟨y,rfl⟩,rfl⟩
    exact ⟨⟨y,by simp [restore,sq,values]⟩,rfl⟩

#assert_axioms square_check [propext, Classical.choice, Quot.sound] native []
#assert_axioms square_step [propext, Classical.choice, Quot.sound] native []
#assert_axioms square_next [propext, Classical.choice, Quot.sound] native []
#assert_axioms square_run [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Syntax.Access.Lagrange
