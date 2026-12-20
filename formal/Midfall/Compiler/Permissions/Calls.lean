import Midfall.Compiler.Permissions.Builtin

/-! Calls preserve all bytes outside the designated return buffer. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM

variable {key : Option (List UInt8)} {address : U256} {s t : EvmState}
  {heap a b : Heap} {p n : Nat}

variable {xs ys : Vars} {V W : List (Ident × U256)} {vs : Values} {ws : List U256}
  {v : Value} {w : U256} {ns : List Ident} {x : Ident}
variable {α β : Type} {r : Flow Values} {u t' : Flow Vars} {o : Outcome}
variable {c : ExternalCalls} {g : ExternalGas} {lim floor : Nat} {res : BuiltinResult U256 EvmState}
theorem Preserves.external (s : EvmState) (r : CallResponse) (p n q k : Nat) :
    Preserves s (finishCall .staticcall s r p n q k) q k := by
  simp only [finishCall,ne_eq,not_true_eq_false,and_false,ite_false]
  refine ⟨rfl,?_⟩
  intro i hi
  exact ite_eq_right (by omega)

theorem call_ok (lt : floor ≤ lim) (hv : Represents address vs ws)
    (hs : Valid key address heap s)
    (ok : opCall lim heap vs = some r)
    (step : (Dialect c g).Builtin .staticcall ws s res) :
    Permit floor .staticcall ws ∧ Describes key address r res := by
  unfold opCall at ok
  split at ok
  case _ =>
    split at ok
    case isTrue hr =>
      cases ok
      obtain ⟨_,_,rfl,hv1,q1⟩ := Represents.head hv
      obtain ⟨_,_,rfl,hv2,q2⟩ := Represents.head q1
      obtain ⟨_,rfl,q3⟩ := Represents.number q2
      obtain ⟨_,rfl,q4⟩ := Represents.number q3
      obtain ⟨_,rfl,q5⟩ := Represents.number q4
      obtain ⟨_,rfl,q6⟩ := Represents.number q5
      have last := Represents.empty q6
      subst_vars
      obtain ⟨rsp,_,rfl⟩ := step
      exact ⟨⟨hr.1.weaken lt,hr.2.weaken lt⟩,unknown_ok (hs.forget (.external _ rsp _ _ _ _)) _⟩
    case isFalse => contradiction
  case _ => contradiction

theorem ret_ok (lt : floor ≤ lim) (hv : Represents address vs ws)
    (ok : opHalt lim vs = some r)
    (step : stepOp .ret ws s = some res) :
    Permit floor .ret ws ∧ Describes key address r res := by
  unfold opHalt at ok
  split at ok
  case _ =>
    split at ok
    case isTrue hr =>
      cases ok
      obtain ⟨_,rfl,q1⟩ := Represents.number hv
      obtain ⟨_,rfl,q2⟩ := Represents.number q1
      have last := Represents.empty q2
      subst_vars
      cases step
      exact ⟨Range.weaken hr lt,True.intro⟩
    case isFalse => contradiction
  case _ => contradiction

theorem revert_ok (lt : floor ≤ lim) (hv : Represents address vs ws)
    (ok : opHalt lim vs = some r)
    (step : stepOp .revert ws s = some res) :
    Permit floor .revert ws ∧ Describes key address r res := by
  unfold opHalt at ok
  split at ok
  case _ =>
    split at ok
    case isTrue hr =>
      cases ok
      obtain ⟨_,rfl,q1⟩ := Represents.number hv
      obtain ⟨_,rfl,q2⟩ := Represents.number q1
      have last := Represents.empty q2
      subst_vars
      cases step
      exact ⟨Range.weaken hr lt,True.intro⟩
    case isFalse => contradiction
  case _ => contradiction

theorem gas_ok (hs : Valid key address heap s) (ok : done [.unknown] heap = some r)
    (step : (Dialect c g).Builtin .gas ws s res) : Describes key address r res := by
  cases ok
  cases ws with
  | nil =>
    obtain ⟨w,_,rfl⟩ := step
    exact unknown_ok hs w
  | cons => contradiction

theorem pop_ok (hs : Valid key address heap s) (ok : done [] heap = some r)
    (step : stepOp .pop ws s = some res) : Describes key address r res := by
  cases ok
  cases ws with
  | nil => contradiction
  | cons x xs =>
    cases xs with
    | nil => cases step; exact null_ok hs
    | cons => contradiction


#assert_axioms call_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms ret_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms revert_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms gas_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms pop_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
