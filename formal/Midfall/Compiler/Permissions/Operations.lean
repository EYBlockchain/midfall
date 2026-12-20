import Midfall.Compiler.Permissions.Flow

/-! Abstract effects for the builtins used by both verifier modes. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM


/-- Constants remain exact when propagated through address arithmetic.
Proof words and external responses are treated as arbitrary. -/
def unary (f : U256 → U256) (heap : Heap) : Values → Result Values
  | [.number x] => done [.number (f x)] heap
  | [_] => done [.unknown] heap
  | _ => none

def binary (f : U256 → U256 → U256) (heap : Heap) : Values → Result Values
  | [.number x,.number y] => done [.number (f x y)] heap
  | [_,_] => done [.unknown] heap
  | _ => none

def opLoad (key : Option (List UInt8)) (lim : Nat) (heap : Heap) : Values → Result Values
  | [.number p] => if Load lim p.toNat then done [read key heap p.toNat] heap else none
  | _ => none

def opStore (lim : Nat) (heap : Heap) : Values → Result Values
  | [.number p,v] => if Range lim p.toNat 32 then done [] (store heap p.toNat v) else none
  | _ => none

def opByte (lim : Nat) (heap : Heap) : Values → Result Values
  | [.number p,_] => if Range lim p.toNat 1 then done [] (forget heap p.toNat 1) else none
  | _ => none

def opKey (key : Option (List UInt8)) (lim : Nat) (heap : Heap) : Values → Result Values
  | [.key,.number p,.number src,.number n] =>
    if key.isSome && decide (Range lim p.toNat n.toNat)
    then done [] (copyKey heap p.toNat src.toNat n.toNat)
    else none
  | _ => none

def opArgs (lim : Nat) (heap : Heap) : Values → Result Values
  | [.number p,_,.number n] =>
    if Range lim p.toNat n.toNat then done [] (forget heap p.toNat n.toNat) else none
  | _ => none

def opMove (lim : Nat) (heap : Heap) : Values → Result Values
  | [.number dst,.number src,.number n] =>
    if Range lim dst.toNat n.toNat ∧ Range lim src.toNat n.toNat
    then done [] (forget heap dst.toNat n.toNat)
    else none
  | _ => none

def opCall (lim : Nat) (heap : Heap) : Values → Result Values
  | [_,_,.number p,.number k,.number q,.number n] =>
    if Range lim p.toNat k.toNat ∧ Range lim q.toNat n.toNat
    then done [.unknown] (forget heap q.toNat n.toNat)
    else none
  | _ => none

def opHash (lim : Nat) (heap : Heap) : Values → Result Values
  | [.number p,.number n] =>
    if Range lim p.toNat n.toNat then done [.unknown] heap else none
  | _ => none

def opHalt (lim : Nat) : Values → Result Values
  | [.number p,.number n] => if Range lim p.toNat n.toNat then stopped else none
  | _ => none

def operate (key : Option (List UInt8)) (lim : Nat) (h : Heap) (op : Op) (vs : Values) :
    Result Values :=
  match op with
  | .add => binary (· + ·) h vs
  | .sub => binary (· - ·) h vs
  | .mul => binary (· * ·) h vs
  | .div => binary (fun a b => if b = 0 then 0 else a / b) h vs
  | .mod => binary (fun a b => if b = 0 then 0 else a % b) h vs
  | .lt => binary (fun a b => b2w (a.ult b)) h vs
  | .gt => binary (fun a b => b2w (b.ult a)) h vs
  | .eq => binary (fun a b => b2w (a=b)) h vs
  | .and => binary (· &&& ·) h vs
  | .or => binary (· ||| ·) h vs
  | .xor => binary (· ^^^ ·) h vs
  | .byte => binary (fun i x => if 32 ≤ i.toNat then 0 else (x >>> (248 - 8 * i.toNat)) &&& 0xff) h vs
  | .shl => binary (fun i x => x <<< i.toNat) h vs
  | .shr => binary (fun i x => x >>> i.toNat) h vs
  | .iszero => unary (fun x => b2w (x=0)) h vs
  | .not => unary (~~~·) h vs
  | .addmod | .mulmod | .extcodesize | .extcodehash | .calldatasize
  | .calldataload | .returndatasize | .gas => done [.unknown] h
  | .pop => done [] h
  | .mload => opLoad key lim h vs
  | .mstore => opStore lim h vs
  | .mstore8 => opByte lim h vs
  | .extcodecopy => opKey key lim h vs
  | .calldatacopy => opArgs lim h vs
  | .mcopy => opMove lim h vs
  | .keccak256 => opHash lim h vs
  | .staticcall => opCall lim h vs
  | .ret | .revert => opHalt lim vs
  | _ => none




end Midfall.CheckedGenerator.Permissions
