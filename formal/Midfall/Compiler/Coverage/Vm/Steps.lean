import Midfall.Compiler.Coverage.Vm.Eval

/-! Sequence and memory effect rules for the executable symbolic Yul interpreter. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Interpret

open Midfall Midfall.Halo2 Midfall.Assumptions
open YulSemantics.EVM (U256 Op)
open Vm.Execution
open Direct (num word)
open Formal (form scalar)

variable {c : Context} {s t u : Machine} {d k n p : Nat} {a b e : Expr} {x y z w : Value}
  {f : Op} {q : U256} {i : String} {vs : Locals} {xs ys : Cells}

variable {j : Stmt} {body pre post tail : Block} {code : Code} {r' : Vm.Term}

def Exec (c : Context) (s : Machine) (op : Code) (t : Machine) (d : Nat) : Prop :=
  ∀ n, d ≤ n → execute c n s op = some t

namespace Exec

theorem mono (h : Exec c s code t d) (hd : d ≤ k) : Exec c s code t k :=
  fun n hn => h n (hd.trans hn)

theorem nil : Exec c s (.stmts []) s 1 := by
  intro n hn
  cases n with
  | zero => omega
  | succ => rfl

theorem cons (hj : Exec c s (.stmt j) t d) (hr : Exec c t (.stmts tail) u k) :
    Exec c s (.stmts (j :: tail)) u (max d k + 1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [execute,step,hj n (by omega)]
    exact hr n (by omega)

theorem single (hj : Exec c s (.stmt j) t d) (hd : 1 ≤ d := by omega) :
    Exec c s (.stmts [j]) t (d+1) :=
  (hj.cons nil).mono (by omega)

theorem append (hp : Exec c s (.stmts pre) t d) (hr : Exec c t (.stmts tail) u k) :
    Exec c s (.stmts (pre ++ tail)) u (max d (pre.length+k)) := by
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
      rw [execute,step] at he
      obtain ⟨u',ha,hb⟩ := Option.bind_eq_some_iff.mp he
      rw [List.cons_append,execute,step,ha]
      exact ih (d := n) n (by omega) hb

theorem letVal (h : Eval c s e x d) (i : String) :
    Exec c s (.stmt (.letDecl [i] (some e))) ⟨(i,x) :: s.vars,s.writes⟩ (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n => rw [execute,step,one,bindVar,h n (by omega)]; rfl

theorem letZero (i : String) :
    Exec c s (.stmt (.letDecl [i] none)) ⟨(i,.lit 0) :: s.vars,s.writes⟩ 1 := by
  intro n hn
  cases n with
  | zero => omega
  | succ => rfl

theorem assign (h : Eval c s e x d) (hu : update i x s.vars = some vs) :
    Exec c s (.stmt (.assign [i] e)) ⟨vs,s.writes⟩ (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [execute,step,one,assignVar,h n (by omega)]
    exact congrArg (Option.map (fun xs => {s with vars := xs})) hu

theorem store (ha : Eval c s a (.lit q) d) (hy : Eval c s b y d)
    (hq : q.toNat = p) (hv : y.canonical = some r')
    (hp : p % 32 = 0) (hb : p+32 ≤ 2^256) :
    Exec c s (.stmt (.exprStmt (.builtin .mstore [a,b])))
      ⟨s.vars,(p,r') :: s.writes⟩ (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [execute,step,one,Vm.Execution.discard]
    apply Option.bind_eq_some_iff.mpr
    refine ⟨[.lit q,y],?_,?_⟩
    · simp only [arguments,ha n (by omega),hy n (by omega)]
      rfl
    · rw [effect]
      apply Option.bind_eq_some_iff.mpr
      refine ⟨q,rfl,Option.bind_eq_some_iff.mpr ⟨r',hv,?_⟩⟩
      rw [hq,ite_eq_left (by exact ⟨rfl,hp,hb⟩)]

theorem mstore (hd : 1 ≤ d) (hy : Eval c s b y d) (hv : y.canonical = some r')
    (hp : p % 32 = 0) (hb : p+32 ≤ 2^256) :
    Exec c s (.stmt (.exprStmt (.builtin .mstore [num p,b])))
      ⟨s.vars,(p,r') :: s.writes⟩ (d+1) :=
  store ((Eval.literal _).mono hd) hy
    (by rw [word,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]) hv hp hb

theorem pop (h : Eval c s e x d) :
    Exec c s (.stmt (.exprStmt (.builtin .pop [e]))) s (d+1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ n =>
    rw [execute,step,one,Vm.Execution.discard]
    apply Option.bind_eq_some_iff.mpr
    refine ⟨[x],?_,rfl⟩
    simp only [arguments,h n (by omega)]
    rfl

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
#assert_axioms Exec.pop [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Interpret

