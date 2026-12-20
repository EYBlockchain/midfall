import Midfall.Compiler.Evaluator.Control
import Midfall.Compiler.Permissions.Builtin

/-!
A control-only replay for arbitrary scalar words. The only known
memory is the checked stream. Every store is disjoint from it and
every pointer must be concrete and above the memory floor. A positive
check constructs an execution, including a proof of each permission.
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

namespace Replay

open Permissions (Value Fits Values Vars Binds Represents)
open Vm.Execution (Arithmetic arithmetic modulus)

def number : Value → Option U256
  | .number x => some x
  | _ => none

def bin (k : Arithmetic) : Value → Value → Value
  | .number x,.number y => .number (k.word x y)
  | _,_ => .unknown

def read (floor : Nat) (a : Window) (op : Op) : Values → Option Value
  | [.number w] =>
    if op = .mload ∧ floor ≤ w.toNat ∧ w.toNat+32 ≤ 2^256 then some (a.read w.toNat)
    else if op = .iszero then some (.number (b2w (w = 0))) else none
  | [x,y] => do
    let k ← arithmetic op
    if op = k.encode then some (bin k x y) else none
  | [_,_,_] => if op = .addmod ∨ op = .mulmod then some .unknown else none
  | _ => none

def write (floor : Nat) (a : Window) (op : Op) : Values → Bool
  | [_] => op == .pop
  | [.number p,_] => decide (op = .mstore ∧ a.Store floor p.toNat)
  | _ => false

variable {a : Window} {floor n : Nat} {s t u : EvmState}
  {vs : Values} {ws : List U256} {v : Value} {w : U256} {op : Op}
  {xs ys : Vars} {V W : VEnv (coreEvm floor)} {fs : FunEnv (coreEvm floor)}

theorem number_ok (h : Fits 0 v w) {x : U256} (hx : number v = some x) : x = w := by
  cases v <;> try contradiction
  cases hx
  exact h

theorem binary {x y : Value} {l r : U256} (k : Arithmetic) (hx : Fits 0 x l)
    (hy : Fits 0 y r) :
    Fits 0 (bin k x y) (k.word l r) := by
  cases x <;> cases y <;> try trivial
  change _ = l at hx
  change _ = r at hy
  subst l r
  rfl

theorem arithmetic_ok (k : Arithmetic) (l r : U256) :
    (coreEvm floor).Builtin k.encode [l,r] s (.ok [k.word l r] s) := by
  cases k <;> exact pure_ok (fun _ => ⟨True.intro,rfl⟩)

theorem read_ok (hs : a.Fixed s) (hv : Represents 0 vs ws)
    (he : read floor a op vs = some v) :
    ∃ w t, (coreEvm floor).Builtin op ws s (.ok [w] t) ∧ Fits 0 v w ∧
      a.Fixed t ∧ Frame floor s t := by
  unfold read at he
  split at he
  · obtain ⟨_,rfl,hr⟩ := hv.number
    rw [hr.empty]
    split at he
    · rename_i hx
      obtain ⟨rfl,lo,hi⟩ := hx
      cases he
      exact ⟨_,_,mload_ok lo hi,hs.read _,hs,.touch _ _ _ _⟩
    · split at he
      · rename_i hx
        subst op
        cases he
        exact ⟨_,_,pure_ok (fun _ => ⟨True.intro,rfl⟩),rfl,hs,.refl _ _⟩
      · contradiction
  · obtain ⟨k,_,rest⟩ := Option.bind_eq_some_iff.mp he
    split at rest
    · rename_i hx
      subst op
      cases rest
      obtain ⟨l,_,rfl,hl,ht⟩ := hv.head
      obtain ⟨r,_,rfl,hr,hn⟩ := ht.head
      rw [hn.empty]
      exact ⟨_,_,arithmetic_ok k l r,binary _ hl hr,hs,.refl _ _⟩
    · contradiction
  · split at he
    · rename_i hx
      cases he
      obtain ⟨_,_,rfl,_,ht⟩ := hv.head
      obtain ⟨_,_,rfl,_,ht⟩ := ht.head
      obtain ⟨_,_,rfl,_,hn⟩ := ht.head
      rw [hn.empty]
      rcases hx with rfl|rfl <;> exact ⟨_,_,pure_ok (fun _ => ⟨True.intro,rfl⟩),True.intro,hs,.refl _ _⟩
    · contradiction
  · contradiction

theorem write_ok (hs : a.Fixed s) (hv : Represents 0 vs ws)
    (he : write floor a op vs = true) :
    ∃ t, (coreEvm floor).Builtin op ws s (.ok [] t) ∧ a.Fixed t ∧ Frame floor s t := by
  unfold write at he
  split at he
  · obtain ⟨_,_,rfl,_,ht⟩ := hv.head
    rw [ht.empty,eq_of_beq he]
    exact ⟨_,pure_ok (fun _ => ⟨True.intro,rfl⟩),hs,.refl _ _⟩
  · obtain ⟨_,rfl,ht⟩ := hv.number
    obtain ⟨w,_,rfl,_,hn⟩ := ht.head
    obtain ⟨rfl,hp⟩ := of_decide_eq_true he
    rw [hn.empty]
    exact ⟨_,mstore_ok hp.1 hp.2.1 w,hs.store hp w,.store hp.1 s w⟩
  · contradiction

#assert_axioms number_ok [propext] native []
#assert_axioms binary [propext, Quot.sound] native []
#assert_axioms arithmetic_ok [propext, Quot.sound] native []
#assert_axioms read_ok [propext, Quot.sound] native []
#assert_axioms write_ok [propext, Quot.sound] native []

end Replay

end Midfall.CheckedGenerator.Evaluator

