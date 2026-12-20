import Midfall.Compiler.Coverage.Vm.OptEval

/-! Composition, local bindings, assignments and stores for the actual optimized symbolic interpreter. -/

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
open Interpret (Represents)

set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

variable {c : Optimized.Context} {sc inner : Stack} {s t u v : Machine}
  {d k n p : Nat} {a b e : Expr} {x y z w : Value} {f : Op} {q : U256}
  {i : String} {vs : Locals} {xs ys ws : Cells}
  {j : Stmt} {body pre post tail : Block} {code : Code} {r' : Vm.Term}
  {α β γ : Coeff} {B : Bindings} {O : Output} {db : Build} {L : Layout}

def Exec (c : Optimized.Context) (sc : Stack) (s : Machine) (op : Code) (t : Machine) (d : Nat) : Prop :=
  ∀ n, d ≤ n → run c n sc s op = some t

namespace Exec

theorem mono (h : Exec c sc s code t d) (hd : d ≤ k) : Exec c sc s code t k :=
  fun n hn => h n (hd.trans hn)

theorem nil : Exec c sc s (.stmts []) s 1 := by
  intro n hn
  cases n with
  | zero => omega
  | succ => rfl

theorem cons (hj : Exec c sc s (.stmt j) t d) (hr : Exec c sc t (.stmts tail) u k) :
    Exec c sc s (.stmts (j :: tail)) u (max d k + 1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [run,step,hj n (by omega)]
    exact hr n (by omega)

theorem single (hj : Exec c sc s (.stmt j) t d) (hd : 1 ≤ d := by omega) :
    Exec c sc s (.stmts [j]) t (d+1) :=
  (hj.cons nil).mono (by omega)

theorem append (hp : Exec c sc s (.stmts pre) t d) (hr : Exec c sc t (.stmts tail) u k) :
    Exec c sc s (.stmts (pre ++ tail)) u (max d (pre.length+k)) := by
  intro n hn
  have he := hp n (by omega)
  clear hp
  induction pre generalizing n s d with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases he
      exact hr _ (by rw [List.length_nil] at hn; omega)
  | cons j pre ih =>
    rw [List.length_cons] at hn
    cases n with
    | zero => omega
    | succ n =>
      rw [run,step] at he
      obtain ⟨u',ha,hb⟩ := Option.bind_eq_some_iff.mp he
      rw [List.cons_append,run,step,ha]
      exact ih (d := n) n (by omega) hb

theorem letVal (h : Eval c sc s e x d) (i : String) :
    Exec c sc s (.stmt (.letDecl [i] (some e))) ⟨(i,x) :: s.vars,s.writes⟩ (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n => rw [run,step,one,bindOne,h n (by omega) n le_rfl]; rfl

theorem letZero (i : String) :
    Exec c sc s (.stmt (.letDecl [i] none)) ⟨(i,.lit 0) :: s.vars,s.writes⟩ 1 := by
  intro n hn
  cases n with
  | zero => omega
  | succ => rfl

theorem assign (h : Eval c sc s e x d) (hu : update i x s.vars = some vs) :
    Exec c sc s (.stmt (.assign [i] e)) ⟨vs,s.writes⟩ (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [run,step,one,assignOne,h n (by omega) n le_rfl]
    exact congrArg (Option.map (fun xs => {s with vars := xs})) hu

theorem store (ha : Eval c sc s a (.lit q) d) (hy : Eval c sc s b y d)
    (hq : q.toNat = p) (hv : y.canonical = some r')
    (hp : p % 32 = 0) (hb : p+32 ≤ 2^256) :
    Exec c sc s (.stmt (.exprStmt (.builtin .mstore [a,b])))
      ⟨s.vars,(p,r') :: s.writes⟩ (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [run,step,one,Optimized.discard]
    apply Option.bind_eq_some_iff.mpr
    refine ⟨[.lit q,y],?_,?_⟩
    · simp only [arguments,ha n (by omega) n le_rfl,hy n (by omega) n le_rfl]
      rfl
    · change effect s .mstore [.lit q,y] = _
      rw [effect]
      apply Option.bind_eq_some_iff.mpr
      refine ⟨q,rfl,Option.bind_eq_some_iff.mpr ⟨r',hv,?_⟩⟩
      rw [hq,ite_eq_left (by exact ⟨rfl,hp,hb⟩)]

theorem mstore (hd : 1 ≤ d) (hy : Eval c sc s b y d) (hv : y.canonical = some r')
    (hp : p % 32 = 0) (hb : p+32 ≤ 2^256) :
    Exec c sc s (.stmt (.exprStmt (.builtin .mstore [num p,b])))
      ⟨s.vars,(p,r') :: s.writes⟩ (d+1) :=
  store ((Eval.literal _).mono hd) hy
    (by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]) hv hp hb


end Exec

#assert_axioms Exec.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.nil [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.cons [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.single [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.append [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.letVal [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.letZero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.assign [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.store [propext, Classical.choice, Quot.sound] native []
#assert_axioms Exec.mstore [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Tuned.Script
