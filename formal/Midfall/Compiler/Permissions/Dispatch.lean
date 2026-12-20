import Midfall.Compiler.Permissions.Calls
import Midfall.Compiler.Permissions.Memory

/-! The abstract evaluator covers every permitted EVM operation. -/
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

set_option maxHeartbeats 800000 in
theorem operate_ok {op : Op} (lt : floor ≤ lim) (hv : Represents address vs ws)
    (hs : Valid key address heap s) (ok : operate key lim heap op vs = some r)
    (step : (Dialect c g).Builtin op ws s res) :
    Permit floor op ws ∧ Describes key address r res := by
  cases op with
  | add => exact ⟨True.intro,binary_ok (· + ·) hv hs ok step⟩
  | sub => exact ⟨True.intro,binary_ok (· - ·) hv hs ok step⟩
  | mul => exact ⟨True.intro,binary_ok (· * ·) hv hs ok step⟩
  | div => exact ⟨True.intro,binary_ok (fun a b => if b = 0 then 0 else a / b) hv hs ok step⟩
  | mod => exact ⟨True.intro,binary_ok (fun a b => if b = 0 then 0 else a % b) hv hs ok step⟩
  | lt => exact ⟨True.intro,binary_ok (fun a b => b2w (a.ult b)) hv hs ok step⟩
  | gt => exact ⟨True.intro,binary_ok (fun a b => b2w (b.ult a)) hv hs ok step⟩
  | eq => exact ⟨True.intro,binary_ok (fun a b => b2w (a=b)) hv hs ok step⟩
  | «and» => exact ⟨True.intro,binary_ok (· &&& ·) hv hs ok step⟩
  | «or» => exact ⟨True.intro,binary_ok (· ||| ·) hv hs ok step⟩
  | «xor» => exact ⟨True.intro,binary_ok (· ^^^ ·) hv hs ok step⟩
  | byte => exact ⟨True.intro,binary_ok (fun i x => if 32 ≤ i.toNat then 0 else (x >>> (248 - 8 * i.toNat)) &&& 0xff) hv hs ok step⟩
  | shl => exact ⟨True.intro,binary_ok (fun i x => x <<< i.toNat) hv hs ok step⟩
  | shr => exact ⟨True.intro,binary_ok (fun i x => x >>> i.toNat) hv hs ok step⟩
  | iszero => exact ⟨True.intro,unary_ok (fun x => b2w (x = 0)) hv hs ok step⟩
  | not => exact ⟨True.intro,unary_ok (~~~·) hv hs ok step⟩
  | addmod => exact ⟨True.intro,ternary_ok
      (fun a b n => if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat + b.toNat) % n.toNat)) hs ok step⟩
  | mulmod => exact ⟨True.intro,ternary_ok
      (fun a b n => if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat * b.toNat) % n.toNat)) hs ok step⟩
  | extcodesize => exact ⟨True.intro,read1_ok
      (fun a => BitVec.ofNat 256 (s.env.extCodeOf a).length) hs ok step⟩
  | extcodehash => exact ⟨True.intro,read1_ok
      (fun a => projectedCodeHash s.env s.env.balanceOf a) hs ok step⟩
  | calldataload => exact ⟨True.intro,read1_ok
      (fun p => wordFrom s.env.calldata p.toNat) hs ok step⟩
  | calldatasize => exact ⟨True.intro,read0_ok
      (BitVec.ofNat 256 s.env.calldata.length) hs ok step⟩
  | returndatasize => exact ⟨True.intro,read0_ok
      (BitVec.ofNat 256 s.returndata.length) hs ok step⟩
  | gas => exact ⟨True.intro,gas_ok hs ok step⟩
  | pop => exact ⟨True.intro,pop_ok hs ok step⟩
  | mload => exact load_ok lt hv hs ok step
  | mstore => exact store_ok lt hv hs ok step
  | mstore8 => exact byte_ok lt hv hs ok step
  | extcodecopy => exact copy_ok lt hv hs ok step
  | calldatacopy => exact calldata_ok lt hv hs ok step
  | mcopy => exact move_ok lt hv hs ok step
  | keccak256 => exact hash_ok lt hv hs ok step
  | staticcall => exact call_ok lt hv hs ok step
  | ret => exact ret_ok lt hv ok step
  | revert => exact revert_ok lt hv ok step
  | _ => contradiction


#assert_axioms operate_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
