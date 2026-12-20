import Midfall.Compiler.Permissions.Builtin

/-! Range checks and preservation of unaffected cells for memory builtins. -/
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

theorem load_ok (lt : floor ≤ lim) (hv : Represents address vs ws)
    (hs : Valid key address heap s)
    (ok : opLoad key lim heap vs = some r)
    (step : stepOp .mload ws s = some res) :
    Permit floor .mload ws ∧ Describes key address r res := by
  unfold opLoad at ok
  split at ok
  case _ =>
    split at ok
    case isTrue hr =>
      cases ok
      obtain ⟨_,rfl,q1⟩ := Represents.number hv
      have last := Represents.empty q1
      subst_vars
      cases step
      exact ⟨Load.weaken hr lt,_,_,rfl,.cons (hs.load _) .nil,hs.touch _ _⟩
    case isFalse => contradiction
  case _ => contradiction

theorem store_ok (lt : floor ≤ lim) (hv : Represents address vs ws)
    (hs : Valid key address heap s)
    (ok : opStore lim heap vs = some r)
    (step : stepOp .mstore ws s = some res) :
    Permit floor .mstore ws ∧ Describes key address r res := by
  unfold opStore at ok
  split at ok
  case _ =>
    split at ok
    case isTrue hr =>
      cases ok
      obtain ⟨_,rfl,q1⟩ := Represents.number hv
      obtain ⟨_,_,rfl,hv2,q2⟩ := Represents.head q1
      have last := Represents.empty q2
      subst_vars
      cases step
      exact ⟨Range.weaken hr lt,null_ok (hs.store _ hv2)⟩
    case isFalse => contradiction
  case _ => contradiction

theorem byte_ok (lt : floor ≤ lim) (hv : Represents address vs ws)
    (hs : Valid key address heap s)
    (ok : opByte lim heap vs = some r)
    (step : stepOp .mstore8 ws s = some res) :
    Permit floor .mstore8 ws ∧ Describes key address r res := by
  unfold opByte at ok
  split at ok
  case _ =>
    split at ok
    case isTrue hr =>
      cases ok
      obtain ⟨_,rfl,q1⟩ := Represents.number hv
      obtain ⟨_,_,rfl,hv2,q2⟩ := Represents.head q1
      have last := Represents.empty q2
      subst_vars
      cases step
      refine ⟨Range.weaken hr lt,null_ok (hs.forget ⟨rfl,?_⟩)⟩
      intro i hi
      exact ite_eq_right (by omega)
    case isFalse => contradiction
  case _ => contradiction

theorem copy_ok (lt : floor ≤ lim) (hv : Represents address vs ws)
    (hs : Valid key address heap s)
    (ok : opKey key lim heap vs = some r)
    (step : stepOp .extcodecopy ws s = some res) :
    Permit floor .extcodecopy ws ∧ Describes key address r res := by
  unfold opKey at ok
  split at ok
  case _ =>
    split at ok
    case isTrue hr =>
      cases ok
      obtain ⟨_,rfl,q1⟩ := Represents.addressWord hv
      obtain ⟨_,rfl,q2⟩ := Represents.number q1
      obtain ⟨_,rfl,q3⟩ := Represents.number q2
      obtain ⟨_,rfl,q4⟩ := Represents.number q3
      have last := Represents.empty q4
      subst_vars
      cases step
      obtain ⟨hk,hp⟩ := Bool.and_eq_true_iff.mp hr
      cases key with
      | none => contradiction
      | some _ => exact ⟨Range.weaken (of_decide_eq_true hp) lt,null_ok (hs.copyKey _ _ _)⟩
    case isFalse => contradiction
  case _ => contradiction

theorem calldata_ok (lt : floor ≤ lim) (hv : Represents address vs ws)
    (hs : Valid key address heap s)
    (ok : opArgs lim heap vs = some r)
    (step : stepOp .calldatacopy ws s = some res) :
    Permit floor .calldatacopy ws ∧ Describes key address r res := by
  unfold opArgs at ok
  split at ok
  case _ =>
    split at ok
    case isTrue hr =>
      cases ok
      obtain ⟨_,rfl,q1⟩ := Represents.number hv
      obtain ⟨_,_,rfl,hv2,q2⟩ := Represents.head q1
      obtain ⟨_,rfl,q3⟩ := Represents.number q2
      have last := Represents.empty q3
      subst_vars
      cases step
      exact ⟨Range.weaken hr lt,null_ok (hs.forget ⟨rfl,fun _ hi => ite_eq_right hi⟩)⟩
    case isFalse => contradiction
  case _ => contradiction

theorem move_ok (lt : floor ≤ lim) (hv : Represents address vs ws)
    (hs : Valid key address heap s)
    (ok : opMove lim heap vs = some r)
    (step : stepOp .mcopy ws s = some res) :
    Permit floor .mcopy ws ∧ Describes key address r res := by
  unfold opMove at ok
  split at ok
  case _ =>
    split at ok
    case isTrue hr =>
      cases ok
      obtain ⟨_,rfl,q1⟩ := Represents.number hv
      obtain ⟨_,rfl,q2⟩ := Represents.number q1
      obtain ⟨_,rfl,q3⟩ := Represents.number q2
      have last := Represents.empty q3
      subst_vars
      cases step
      exact ⟨⟨hr.1.weaken lt,hr.2.weaken lt⟩,null_ok (hs.forget ⟨rfl,fun _ hi => ite_eq_right hi⟩)⟩
    case isFalse => contradiction
  case _ => contradiction

theorem hash_ok (lt : floor ≤ lim) (hv : Represents address vs ws)
    (hs : Valid key address heap s)
    (ok : opHash lim heap vs = some r)
    (step : stepOp .keccak256 ws s = some res) :
    Permit floor .keccak256 ws ∧ Describes key address r res := by
  unfold opHash at ok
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
      exact ⟨Range.weaken hr lt,unknown_ok (hs.touch _ _) _⟩
    case isFalse => contradiction
  case _ => contradiction


#assert_axioms load_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms store_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms byte_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms copy_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms calldata_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms move_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms hash_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
