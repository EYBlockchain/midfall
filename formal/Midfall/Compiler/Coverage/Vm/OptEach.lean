import Midfall.Compiler.Coverage.Vm.OptCells

/-! A bounded rule for every generated word loop. The increment preserves the locals updated by the body, and the final loop scope removes its cursor. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Tuned.Script

open Midfall Midfall.Halo2 Midfall.Assumptions
open Midfall.Lowering (FrR)
open YulSemantics.EVM (U256 Op evm)
open Vm.Execution (Expr Stmt Block Value Values Locals Machine Cells Code Opcode modulus
  unary binary ternary read arguments plus times effect update popScope restore)
open Direct (num word Build Layout Tree Write)
open Direct.Structured (Bindings Output)
open Formal (form scalar)
open Optimized (Stack run step one evaluate testWord localValue bindOne assignOne discard invoke
  initial outputs find scopeFind)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {c : Optimized.Context} {sc inner : Stack} {s t u v : Machine}
  {d k n p : Nat} {a b e : Expr} {x y z w : Value} {f : Op} {q : U256}
  {i : String} {vs : Locals} {xs ys ws : Cells}
  {j : Stmt} {body pre post tail : Block} {code : Code} {r' : Vm.Term}
  {α β γ : Coeff} {B : Bindings} {O : Output} {db : Build} {L : Layout}

open Optimized.Emit (letOne assign load put add mul neg eachWord modulusAt)
open Interpret (nat_word)
variable {j' h : Nat} {X Y : Vm.Term}

def cursor (i : String) (j : Nat) (s : Machine) : Machine :=
  ⟨(i,.lit (word (32*j))) :: s.vars,s.writes⟩

def init (i : String) : Block := [letOne i (num 0)]
def advance (i : String) : Block := [assign i (add (.var i) (num 32))]
def test (i : String) (e : Expr) : Expr := .builtin .lt [.var i,e]

theorem cursor_var (i : String) (j : Nat) (s : Machine) :
    Eval c sc (cursor i j s) (.var i) (.lit (word (32*j))) 1 := by
  apply Eval.at_local
  simp [cursor,Optimized.localValue]

theorem advance_one (i : String) (j : Nat) (s : Machine) :
    Exec c sc (cursor i j s) (.stmt (.block (advance i))) (cursor i (j+1) s) 5 := by
  have hh := (cursor_var (c := c) (sc := advance i :: sc) i j s).addNat (Eval.literal 32)
  have he : 32*j+32 = 32*(j+1) := by omega
  rw [he] at hh
  have ha := Exec.assign hh (i := i) (vs := (cursor i (j+1) s).vars)
    (by simp [cursor,update])
  exact ha.single.same rfl

variable {P : Nat → Machine → Prop}

theorem iterations (hd : 5 ≤ d) (hb : 32*n < 2^256)
    (endAt : ∀ j ≤ n, ∀ s, P j s →
      Eval c sc (cursor i j s) e (.lit (word (32*n))) 1)
    (next : ∀ j < n, ∀ s, P j s → ∃ t, P (j+1) t ∧
      Exec c sc (cursor i j s) (.stmt (.block body)) (cursor i j t) d)
    (hstart : P j' s) (hcount : j'+k = n) :
    ∃ t, P n t ∧ Exec c sc (cursor i j' s) (.loop (test i e) (advance i) body)
      (cursor i n t) (d+k) := by
  induction k generalizing j' s with
  | zero =>
    rw [Nat.add_zero] at hcount
    subst j'
    have hlt := (cursor_var i n s).lessOff (endAt n le_rfl s hstart)
    exact ⟨s,hstart,(Exec.endLoop hlt _ _).mono (by omega)⟩
  | succ k ih =>
    obtain ⟨t,ht,hr⟩ := next j' (by omega) s hstart
    obtain ⟨u,hu,hu'⟩ := ih ht (by omega)
    have hlt := (cursor_var i j' s).less (endAt j' (by omega) s hstart) (by omega) hb
    exact ⟨u,hu,Exec.iterate (d := d+k) (hlt.mono (by omega)) (by decide)
      (hr.mono (by omega)) ((advance_one i j' t).mono (by omega)) hu'⟩

theorem each (hd : 5 ≤ d) (hb : 32*n < 2^256) (hstart : P 0 s)
    (endAt : ∀ j ≤ n, ∀ t, P j t →
      Eval c (init i :: sc) (cursor i j t) e (.lit (word (32*n))) 1)
    (next : ∀ j < n, ∀ t, P j t → ∃ u, P (j+1) u ∧
      Exec c (init i :: sc) (cursor i j t) (.stmt (.block body)) (cursor i j u) d)
    (hl : ∀ t, P n t → t.vars.length = s.vars.length) :
    ∃ t, P n t ∧ Exec c sc s (.stmt (eachWord i e body)) t (d+n+1) := by
  obtain ⟨t,ht,hr⟩ := iterations hd hb endAt next hstart (Nat.zero_add n)
  have hinit : Exec c (init i :: sc) s (.stmts (init i)) (cursor i 0 s) 3 :=
    (Exec.letVal (Eval.literal 0) i).single
  have he : popScope s (cursor i n t) = t := by
    simp [popScope,cursor,restore,hl t ht]
  have hloop := Exec.loop hinit hr
  rw [he] at hloop
  exact ⟨t,ht,hloop.mono (by omega)⟩

#assert_axioms cursor_var [propext, Classical.choice, Quot.sound] native []
#assert_axioms advance_one [propext, Classical.choice, Quot.sound] native []
#assert_axioms iterations [propext, Classical.choice, Quot.sound] native []
#assert_axioms each [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
