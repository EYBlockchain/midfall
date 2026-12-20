import Midfall.Yul.Bridge
import Midfall.Yul.Word
import Midfall.Tools.Done

/-! Memory permissions for the annotated Solidity blocks. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Permissions

open Midfall Midfall.Yul
open Midfall.Yul.Bridge (Dialect)
open Midfall.Yul.Word (loadWord_congr loadWord_copyInto loadWord_storeWord_same)
open YulSemantics (Expr Stmt Block Literal Ident BuiltinResult Outcome Step Code Res
  EvalExpr EvalArgs EResult FunEnv FDecl VEnv ExecStmt ExecStmts ExecLoop)
open YulSemantics.EVM


/-- Zero length, Solidity's two scratch words, or temporary memory
starting at the free pointer. No wrapped interval is accepted. -/
def Range (floor p n : Nat) : Prop :=
  n = 0 ∨ p + n ≤ 64 ∨ (floor ≤ p ∧ p + n ≤ 2^256)

instance (floor p n : Nat) : Decidable (Range floor p n) := by
  unfold Range
  infer_instance

/-- mload(0x40) is a read of the free pointer itself. There is no
corresponding exception for writes. -/
def Load (floor p : Nat) : Prop := p = 64 ∨ Range floor p 32

instance (floor p : Nat) : Decidable (Load floor p) := by
  unfold Load
  infer_instance

/-- A positive list of admissible operations. All memory operands
are inspected, including both sides of MCOPY and STATICCALL, and
the payloads of aborting instructions. -/
def Permit (floor : Nat) : Op → List U256 → Prop
  | .mload, [p] => Load floor p.toNat
  | .mstore, [p,_] => Range floor p.toNat 32
  | .mstore8, [p,_] => Range floor p.toNat 1
  | .calldatacopy, [p,_,n] | .extcodecopy, [_,p,_,n] =>
      Range floor p.toNat n.toNat
  | .mcopy, [dst,src,n] =>
      Range floor dst.toNat n.toNat ∧ Range floor src.toNat n.toNat
  | .staticcall, [_,_,p,k,q,n] =>
      Range floor p.toNat k.toNat ∧ Range floor q.toNat n.toNat
  | .keccak256, [p,n] | .ret, [p,n] | .revert, [p,n] =>
      Range floor p.toNat n.toNat
  | .add,_ | .sub,_ | .mul,_ | .div,_ | .mod,_ | .addmod,_ | .mulmod,_
  | .lt,_ | .gt,_ | .eq,_ | .iszero,_ | .and,_ | .or,_ | .xor,_ | .not,_
  | .shl,_ | .shr,_ | .byte,_ | .pop,_ | .calldataload,_ | .calldatasize,_
  | .extcodesize,_ | .extcodehash,_ | .returndatasize,_ | .gas,_ => True
  | _,_ => False

/-- Keep the exact EVM semantics and restrict the builtin relation to
permitted operations. A proof of execution in this dialect certifies
every access along the path, including accesses before rollback. -/
@[reducible] def guarded (c : ExternalCalls) (g : ExternalGas) (floor : Nat) :
    YulSemantics.Dialect :=
  { (Dialect c g) with
    Builtin := fun op xs s r =>
      Permit floor op xs ∧ (Dialect c g).Builtin op xs s r }

theorem Range.weaken {f lim p n : Nat} (h : Range lim p n) (hl : f ≤ lim) :
    Range f p n := by
  unfold Range at *
  omega

theorem Range.outside {f p n : Nat} (h : Range f p n) (i : Nat)
    (hi : 64 ≤ i) (hf : i < f) : ¬(p ≤ i ∧ i < p+n) := by
  unfold Range at *
  omega

theorem Load.weaken {f lim p : Nat} (h : Load lim p) (hl : f ≤ lim) : Load f p :=
  h.imp_right fun r => r.weaken hl

theorem writes_protected (f : Nat) (v : U256) (hf : 128 ≤ f) :
    ¬Permit f .mstore [64,v] ∧ ¬Permit f .mstore [96,v] := by
  constructor
  · intro h
    exact Range.outside h 64 (by decide) (by omega) (by decide)
  · intro h
    exact Range.outside h 96 (by decide) (by omega) (by decide)


#assert_axioms Range.weaken [propext, Classical.choice, Quot.sound] native []
#assert_axioms Range.outside [propext, Classical.choice, Quot.sound] native []
#assert_axioms Load.weaken [propext, Classical.choice, Quot.sound] native []
#assert_axioms writes_protected [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Permissions
