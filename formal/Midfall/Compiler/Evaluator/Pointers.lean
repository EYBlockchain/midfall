import Midfall.Compiler.Evaluator.Memory

/-!
Address expressions of the two selector copies. Callee addresses
are literals, while the caller reads its output address from a local.
The permission premise refers to the actual machine operation.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Evaluator

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect dialect_deterministic)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl FScope VEnv ExecStmt ExecStmts ExecLoop
  hoist lookupFun selectSwitch bindZeros restore)
open YulSemantics.EVM
open Permissions (Permit Oracle machine)

open Midfall.CheckedGenerator.Source (Table Body)

open Midfall.Generator (QuotientExternal)
open Midfall.Generator.Certified (CertOut)
open Midfall.CheckedGenerator.Direct (num word)

variable {d : Ports} {a : Window} {s t u : EvmState}
  {floor p q n i : Nat} {w v : U256}
  {impl : Oracle} {f : FunEnv (machine impl)} {V W : VEnv (machine impl)}


abbrev Supports (floor : Nat) (impl : Oracle) := Lift.Le (localOps floor) impl

def Plain (V : VEnv (machine impl)) (e : Expr Op) (n : Nat) : Prop :=
  ∀ (f : FunEnv (machine impl)) (s : EvmState), EvalExpr (machine impl) f V s e (.vals [word n] s)

def counter (V : VEnv (machine impl)) (i : Nat) : VEnv (machine impl) :=
  ("q_i",word i) :: V

def Pointer (V : VEnv (machine impl)) (e : Expr Op) (p : Nat) : Prop :=
  ∀ i, Plain (counter V i) e (p + 32*i)

variable {x y : Expr Op}

theorem Supports.local (floor : Nat) : Supports floor (localOps floor) := fun h => h

theorem Supports.openEvm (floor : Nat) (c : ExternalCalls) (g : ExternalGas) :
    Supports floor (Dialect c g).Builtin := fun h => Lift.externals c g h.2

theorem Plain.num (V : VEnv (machine impl)) (n : Nat) : Plain V (Direct.num n) n :=
  fun _ _ => .lit

theorem Plain.var {name : Ident} (h : VEnv.get V name = some (word n)) :
    Plain V (.var name) n := fun _ _ => .var h

theorem Plain.add (support : Supports floor impl) (hx : Plain V x p) (hy : Plain V y q) :
    Plain V (.builtin .add [x,y]) (p+q) := by
  intro f s
  rw [← word_add]
  exact .builtinOk (.argsCons (.argsCons .argsNil (hy f s)) (hx f s)) (support ⟨True.intro,rfl⟩)

theorem Plain.second (support : Supports floor impl) (hx : Plain V x p) :
    Plain V (Evaluator.second x) (p+32) :=
  Plain.add support hx (.num _ _)

theorem Plain.idx (support : Supports floor impl) (V : VEnv (machine impl)) (i : Nat) :
    Plain (counter V i) Evaluator.idx (32*i) := by
  intro f s
  rw [← word_shift]
  exact .builtinOk (.argsCons (.argsCons .argsNil (.var rfl)) .lit) (support ⟨True.intro,rfl⟩)

theorem Pointer.slot (support : Supports floor impl) (V : VEnv (machine impl)) (d : Ports) :
    Pointer V (Evaluator.slot d) d.selectors :=
  fun i => Plain.add support (.num _ _) (Plain.idx support V i)

theorem Pointer.compact (support : Supports floor impl)
    (hx : ∀ i, Plain (counter V i) x p) :
    Pointer V (Evaluator.compact x) (p+64) := by
  intro i
  rw [Nat.add_assoc]
  exact Plain.add support (hx i) (Plain.add support (.num _ _) (Plain.idx support V i))

theorem load (support : Supports floor impl) (hx : Plain V x p)
    (safe : Permissions.Load floor p) (bound : p < 2^256)
    (f : FunEnv (machine impl)) (s : EvmState) :
    EvalExpr (machine impl) f V s (.builtin .mload [x])
      (.vals [loadWord s.memory p] (touchMemory s p 32)) := by
  refine .builtinOk (.argsCons .argsNil (hx f s)) (support ⟨?_,?_⟩)
  · change Permissions.Load floor (word p).toNat
    rw [word_nat bound]
    exact safe
  · simp only [stepOp,word_nat bound]

theorem store (support : Supports floor impl) (hx : Plain V x p)
    (hp : floor ≤ p ∧ p+32 ≤ 2^256)
    (hy : EvalExpr (machine impl) f V s y (.vals [w] t)) :
    ExecStmt (machine impl) f V s (.exprStmt (.builtin .mstore [x,y]))
      V (Permissions.written t p w) .normal := by
  refine .exprStmt (.builtinOk (.argsCons (.argsCons .argsNil hy) (hx f t))
    (support ⟨?_,?_⟩))
  · change Permissions.Range floor (word p).toNat 32
    rw [word_nat (by omega)]
    exact Or.inr (Or.inr hp)
  · simp only [stepOp,word_nat (n := p) (by omega)]
    rfl

theorem one (support : Supports floor impl) (hx : Plain V x p) (hy : Plain V y q)
    (hp : floor ≤ p ∧ p+32 ≤ 2^256) (hq : floor ≤ q ∧ q+32 ≤ 2^256)
    (f : FunEnv (machine impl)) (s : EvmState) :
    ExecStmt (machine impl) f V s (copyOne x y) V (moved s p q) .normal :=
  store support hx hp (load support hy (Or.inr (Or.inr (Or.inr hq))) (by omega) f s)

#assert_axioms Plain.idx [propext, Quot.sound] native []
#assert_axioms Pointer.compact [propext, Quot.sound] native []
#assert_axioms load [propext, Quot.sound] native []
#assert_axioms store [propext, Quot.sound] native []
#assert_axioms one [propext, Quot.sound] native []

end Midfall.CheckedGenerator.Evaluator

