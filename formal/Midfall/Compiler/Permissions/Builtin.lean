import Midfall.Compiler.Permissions.Transfer

/-! Arithmetic and environment operations preserve tracked memory. -/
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

def Describes (key : Option (List UInt8)) (address : U256) (r : Flow Values) :
    BuiltinResult U256 EvmState → Prop
  | .ok vals st => Active key address r vals st
  | .halt _ => True

theorem Represents.head (h : Represents address (v::vs) ws) :
    ∃ w rest, ws = w::rest ∧ Fits address v w ∧ Represents address vs rest := by
  cases h with | cons hx ht => exact ⟨_,_,rfl,hx,ht⟩

theorem Represents.number {a : U256} (h : Represents address (.number a::vs) ws) :
    ∃ rest, ws = a::rest ∧ Represents address vs rest := by
  obtain ⟨w,rest,rfl,e,ht⟩ := Represents.head h
  change a = w at e
  exact ⟨rest,by rw [e],ht⟩

theorem Represents.addressWord (h : Represents address (.key::vs) ws) :
    ∃ rest, ws = address::rest ∧ Represents address vs rest := by
  obtain ⟨w,rest,rfl,e,ht⟩ := Represents.head h
  change address = w at e
  exact ⟨rest,by rw [e],ht⟩

theorem Represents.empty (h : Represents address [] ws) : ws = [] := by cases h; rfl

theorem unknown_ok (hs : Valid key address heap s) (w : U256) :
    Describes key address ⟨some ([.unknown],heap),none⟩ (.ok [w] s) :=
  ⟨_,_,rfl,.cons True.intro .nil,hs⟩

theorem null_ok (hs : Valid key address heap s) :
    Describes key address ⟨some ([],heap),none⟩ (.ok [] s) :=
  ⟨_,_,rfl,.nil,hs⟩

theorem unary_ok (f : U256 → U256) (hv : Represents address vs ws) (hs : Valid key address heap s)
    (ok : unary f heap vs = some r) (step : un f ws s = some res) :
    Describes key address r res := by
  unfold unary at ok
  split at ok
  · cases ok
    obtain ⟨_,rfl,h⟩ := Represents.number hv
    rw [Represents.empty h] at step
    cases step
    exact ⟨_,_,rfl,.cons rfl .nil,hs⟩
  · cases ok
    obtain ⟨_,_,rfl,_,h⟩ := Represents.head hv
    rw [Represents.empty h] at step
    cases step
    exact unknown_ok hs _
  · contradiction

theorem binary_ok (f : U256 → U256 → U256) (hv : Represents address vs ws)
    (hs : Valid key address heap s)
    (ok : binary f heap vs = some r) (step : bin f ws s = some res) :
    Describes key address r res := by
  unfold binary at ok
  split at ok
  · cases ok
    obtain ⟨_,rfl,h⟩ := Represents.number hv
    obtain ⟨_,rfl,h2⟩ := Represents.number h
    rw [Represents.empty h2] at step
    cases step
    exact ⟨_,_,rfl,.cons rfl .nil,hs⟩
  · cases ok
    obtain ⟨_,_,rfl,_,h⟩ := Represents.head hv
    obtain ⟨_,_,rfl,_,h2⟩ := Represents.head h
    rw [Represents.empty h2] at step
    cases step
    exact unknown_ok hs _
  · contradiction

theorem ternary_ok (f : U256 → U256 → U256 → U256) (hs : Valid key address heap s)
    (ok : done [.unknown] heap = some r) (step : ter f ws s = some res) :
    Describes key address r res := by
  cases ok
  unfold ter at step
  split at step
  · cases step
    exact unknown_ok hs _
  · contradiction

theorem read0_ok (v : U256) (hs : Valid key address heap s)
    (ok : done [.unknown] heap = some r) (step : rd0 v ws s = some res) :
    Describes key address r res := by
  cases ok
  unfold rd0 at step
  split at step
  · cases step
    exact unknown_ok hs _
  · contradiction

theorem read1_ok (f : U256 → U256) (hs : Valid key address heap s)
    (ok : done [.unknown] heap = some r) (step : rd1 f ws s = some res) :
    Describes key address r res := by
  cases ok
  unfold rd1 at step
  split at step
  · cases step
    exact unknown_ok hs _
  · contradiction


#assert_axioms unary_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms binary_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms ternary_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms read0_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms read1_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
