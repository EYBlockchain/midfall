import Midfall.Ir.Layout

/-!
# Midfall.Ir.Expr: annotated expressions

## Purpose
The expressions of the code type: Yul's pure expressions plus, at each `mload` and `keccak256`, the
name of the slot (or the run of slots) the address must be. Three functions are defined on them: the
erasure to Yul (`toYul`), the meaning on variables and store (`eval`, which never looks at an
address), and the static value under statically known variables (`stat`, constant folding).
Operators are tables, one line per operator.

## Main definitions
* `Op1`, `Op2`, `Op3`: operator tables (Yul built-in and value). `ExtOp`: the chain-state reads
  `extcodesize`, `extcodehash`.
* `AExpr`, `AExpr.toYul`, `AExpr.eval`, `AExpr.stat`.

## Main statements
* `AExpr.stat_sound`: a static value is the value, whatever the store and calldata.

## Proof strategy
Structural induction on the expression.

## Assumptions
The hash function is a field of the vendored `ExecEnv` (`env.keccakOf`), a parameter of every
statement (ADR 0004).

## References
SPEC §5.3 (expressions are part of the code type), §5.4 (the meaning never evaluates an address).
Transcribed from prototype round 4a, `Proto/Code/Expr.lean`.
-/
set_option autoImplicit false

namespace Midfall.Ir
open YulSemantics YulSemantics.EVM

/-! ### Operator tables -/

/-- Unary operators. -/
inductive Op1
  /-- `iszero` -/ | iszero
  /-- `not` -/ | not
  deriving DecidableEq, Repr

/-- Binary operators. -/
inductive Op2
  /-- `add` -/ | add
  /-- `sub` -/ | sub
  /-- `mul` -/ | mul
  /-- `div` -/ | div
  /-- `mod` -/ | mod
  /-- `exp` -/ | exp
  /-- `lt` -/ | lt
  /-- `gt` -/ | gt
  /-- `slt` -/ | slt
  /-- `sgt` -/ | sgt
  /-- `eq` -/ | eq
  /-- `and` -/ | and
  /-- `or` -/ | or
  /-- `xor` -/ | xor
  /-- `shl` -/ | shl
  /-- `shr` -/ | shr
  /-- `sar` -/ | sar
  /-- `byte` -/ | byte
  /-- `signextend` -/ | signextend
  deriving DecidableEq, Repr

/-- Ternary operators. -/
inductive Op3
  /-- `addmod` -/ | addmod
  /-- `mulmod` -/ | mulmod
  deriving DecidableEq, Repr

/-- Yul built-in of a unary operator. -/
def Op1.yul : Op1 → EVM.Op
  | .iszero => .iszero | .not => .not

/-- Meaning of a unary operator (exactly the vendored `stepOp`'s function). -/
def Op1.eval : Op1 → U256 → U256
  | .iszero => fun a => b2w (a = 0)
  | .not => fun a => ~~~a

/-- Yul built-in of a binary operator. -/
def Op2.yul : Op2 → EVM.Op
  | .add => .add | .sub => .sub | .mul => .mul | .div => .div | .mod => .mod | .exp => .exp
  | .lt => .lt | .gt => .gt | .slt => .slt | .sgt => .sgt | .eq => .eq | .and => .and
  | .or => .or | .xor => .xor | .shl => .shl | .shr => .shr | .sar => .sar | .byte => .byte
  | .signextend => .signextend

/-- Meaning of a binary operator (exactly the vendored `stepOp`'s function). -/
def Op2.eval : Op2 → U256 → U256 → U256
  | .add => (· + ·)
  | .sub => (· - ·)
  | .mul => (· * ·)
  | .div => fun a b => if b = 0 then 0 else a / b
  | .mod => fun a b => if b = 0 then 0 else a % b
  | .exp => fun a b => BitVec.ofNat 256 (a.toNat ^ b.toNat)
  | .lt => fun a b => b2w (a.ult b)
  | .gt => fun a b => b2w (b.ult a)
  | .slt => fun a b => b2w (a.slt b)
  | .sgt => fun a b => b2w (b.slt a)
  | .eq => fun a b => b2w (a = b)
  | .and => (· &&& ·)
  | .or => (· ||| ·)
  | .xor => (· ^^^ ·)
  | .shl => fun shift val => val <<< shift.toNat
  | .shr => fun shift val => val >>> shift.toNat
  | .sar => fun shift val => BitVec.sshiftRight val shift.toNat
  | .byte => fun i x => if 32 ≤ i.toNat then 0 else (x >>> (248 - 8 * i.toNat)) &&& 0xff
  | .signextend => signExtend

/-- Yul built-in of a ternary operator. -/
def Op3.yul : Op3 → EVM.Op
  | .addmod => .addmod | .mulmod => .mulmod

/-- Meaning of a ternary operator (exactly the vendored `stepOp`'s function). -/
def Op3.eval : Op3 → U256 → U256 → U256 → U256
  | .addmod => fun a b n => if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat + b.toNat) % n.toNat)
  | .mulmod => fun a b n => if n = 0 then 0 else BitVec.ofNat 256 ((a.toNat * b.toNat) % n.toNat)

/-- The two chain-state reads of the key check (SPEC §7.1). -/
inductive ExtOp
  /-- `extcodesize` -/ | size
  /-- `extcodehash` -/ | hash
  deriving DecidableEq, Repr

/-- Yul built-in of a chain-state read. -/
def ExtOp.yul : ExtOp → EVM.Op
  | .size => .extcodesize | .hash => .extcodehash

/-- Meaning of a chain-state read in the call environment (exactly the vendored `stepOp`'s
    function, which reads `st.env`). -/
def ExtOp.eval (env : ExecEnv) : ExtOp → U256 → U256
  | .size => fun a => BitVec.ofNat 256 (env.extCodeOf a).length
  | .hash => fun a => projectedCodeHash env env.balanceOf a

/-- **How a read of the read-only region uses the loaded word** (SPEC §7.1). The interpreter reads
    its bytecode with `mload` and keeps only the leading bytes: `byte(0, mload(p))` for an opcode,
    `shr(240, mload(p))` for a `u16` operand. Only those leading bytes need to lie in the region,
    so an instruction may end anywhere up to the region's last byte. -/
inductive RomOp
  /-- `mload(p)`: the whole word; its 32 bytes must lie in the region. -/
  | word
  /-- `byte(0, mload(p))`: the first byte only. -/
  | byte0
  /-- `shr(8 (32 - k), mload(p))`: the first `k` bytes as a big-endian number, `1 ≤ k ≤ 32`. -/
  | top (k : Nat)
  deriving DecidableEq, Repr

/-- How many leading bytes of the word a read uses. -/
def RomOp.len : RomOp → Nat
  | .word => 32 | .byte0 => 1 | .top k => k

/-- The operator around the load, as Yul (`m` is the `mload`). -/
def RomOp.wrap : RomOp → Expr EVM.Op → Expr EVM.Op
  | .word => fun m => m
  | .byte0 => fun m => .builtin .byte [.lit (.number 0), m]
  | .top k => fun m => .builtin .shr [.lit (.number (8 * (32 - k))), m]

/-- The operator around the load, on the loaded word (the meaning of `wrap`). -/
def RomOp.apply : RomOp → U256 → U256
  | .word => fun x => x
  | .byte0 => fun x => Op2.eval .byte (BitVec.ofNat 256 0) x
  | .top k => fun x => Op2.eval .shr (BitVec.ofNat 256 (8 * (32 - k))) x

/-! ### Annotated expressions -/

/-- Annotated pure expressions. -/
inductive AExpr
  /-- A number literal. -/
  | lit (c : Nat)
  /-- A bound Yul variable. -/
  | var (x : String)
  /-- `mload(a)`; the annotation says `a` is statically the address of slot `r[i]`. -/
  | load (a : AExpr) (r : RegionName) (i : Nat)
  /-- `calldataload(a)`. -/
  | cd (a : AExpr)
  /-- A unary operator. -/
  | op1 (o : Op1) (a : AExpr)
  /-- A binary operator. -/
  | op2 (o : Op2) (a b : AExpr)
  /-- A ternary operator. -/
  | op3 (o : Op3) (a b n : AExpr)
  /-- `keccak256(a, n)` over the whole words `r[i] … r[i+w-1]`; the annotation says `a` is
      statically the address of `r[i]` and `n` statically `32 * w`. -/
  | keccak (a n : AExpr) (r : RegionName) (i w : Nat)
  /-- A read of the read-only region (SPEC §7.1): `mload(a)` under the operator `o`; the annotation
      says the `o.len` leading bytes at `a` are known at generation and give the value `w`. `a`
      need not be word-aligned. -/
  | rom (o : RomOp) (a : AExpr) (w : Nat)
  /-- `extcodesize(a)` or `extcodehash(a)`: a read of the chain state. -/
  | ext (o : ExtOp) (a : AExpr)
  /-- `calldatasize()`: the length of the calldata in bytes. A read of the call, like `cd`: it is
      not known when the code is checked. -/
  | cdsize
  deriving DecidableEq, Repr

/-- **Erasure** to Yul: drop the annotations. -/
def AExpr.toYul : AExpr → Expr EVM.Op
  | .lit c => .lit (.number c)
  | .var x => .var x
  | .load a _ _ => .builtin .mload [a.toYul]
  | .cd a => .builtin .calldataload [a.toYul]
  | .op1 o a => .builtin o.yul [a.toYul]
  | .op2 o a b => .builtin o.yul [a.toYul, b.toYul]
  | .op3 o a b n => .builtin o.yul [a.toYul, b.toYul, n.toYul]
  | .keccak a n _ _ _ => .builtin .keccak256 [a.toYul, n.toYul]
  | .rom o a _ => o.wrap (.builtin .mload [a.toYul])
  | .ext o a => .builtin o.yul [a.toYul]
  | .cdsize => .builtin .calldatasize []

/-- **Erasure with a call in the place of a variable**: `toYul`, but the variable `h` is printed as
    the expression `c`. Used for a helper call inside an expression (`ACode.withCall`). -/
def AExpr.toYulAt (h : String) (c : Expr EVM.Op) : AExpr → Expr EVM.Op
  | .lit k => .lit (.number k)
  | .var x => if x = h then c else .var x
  | .load a _ _ => .builtin .mload [a.toYulAt h c]
  | .cd a => .builtin .calldataload [a.toYulAt h c]
  | .op1 o a => .builtin o.yul [a.toYulAt h c]
  | .op2 o a b => .builtin o.yul [a.toYulAt h c, b.toYulAt h c]
  | .op3 o a b n => .builtin o.yul [a.toYulAt h c, b.toYulAt h c, n.toYulAt h c]
  | .keccak a n _ _ _ => .builtin .keccak256 [a.toYulAt h c, n.toYulAt h c]
  | .rom o a _ => o.wrap (.builtin .mload [a.toYulAt h c])
  | .ext o a => .builtin o.yul [a.toYulAt h c]
  | .cdsize => .builtin .calldatasize []

/-- **Meaning** on the call environment, variables and store. A `load` reads the slot its annotation
    names; the address expression is not looked at. An unbound variable reads 0 (`ok` excludes it).
    `keccak256` hashes the bytes of the named words with the call environment's hash function
    `env.keccakOf` (the vendored semantics' hash parameter: an `ExecEnv` field whose default is the
    opaque `keccakBytes`). -/
def AExpr.eval (env : ExecEnv) (V : List (String × U256)) (σ : Store) : AExpr → U256
  | .lit c => BitVec.ofNat 256 c
  | .var x => (look V x).getD 0
  | .load _ r i => σ (.mem r i)
  | .cd a => wordFrom env.calldata (a.eval env V σ).toNat
  | .op1 o a => o.eval (a.eval env V σ)
  | .op2 o a b => o.eval (a.eval env V σ) (b.eval env V σ)
  | .op3 o a b n => o.eval (a.eval env V σ) (b.eval env V σ) (n.eval env V σ)
  | .keccak _ _ r i w => env.keccakOf (Bytes.wordsBytes (fun j => σ (.mem r (i + j))) w)
  | .rom _ _ w => BitVec.ofNat 256 w
  | .ext o a => o.eval env (a.eval env V σ)
  | .cdsize => BitVec.ofNat 256 env.calldata.length

/-- **Static value** under the known variable values `K` (constant folding). -/
def AExpr.stat (K : List (String × U256)) : AExpr → Option U256
  | .lit c => some (BitVec.ofNat 256 c)
  | .var x => look K x
  | .op1 o a => match a.stat K with
      | some u => some (o.eval u)
      | none => none
  | .op2 o a b => match a.stat K, b.stat K with
      | some u, some w => some (o.eval u w)
      | _, _ => none
  | .op3 o a b n => match a.stat K, b.stat K, n.stat K with
      | some u, some w, some m => some (o.eval u w m)
      | _, _, _ => none
  | .rom _ _ w => some (BitVec.ofNat 256 w)
  | _ => none

/-- Known values `K` are true of `V` (round 1's `KOk`). -/
theorem AExpr.stat_sound {K V : List (String × U256)} (hK : KOk K V) (env : ExecEnv) (σ : Store) :
    ∀ (e : AExpr) (v : U256), e.stat K = some v → e.eval env V σ = v := by
  intro e
  induction e with
  | lit c => intro v h; cases h; rfl
  | var x => intro v h; simp only [AExpr.eval, hK x v h, Option.getD_some]
  | load => intro v h; cases h
  | cd => intro v h; cases h
  | keccak => intro v h; cases h
  | ext => intro v h; cases h
  | cdsize => intro v h; cases h
  | rom o a w => intro v h; cases h; rfl
  | op1 o a iha =>
      intro v h
      simp only [AExpr.stat] at h
      split at h
      · cases h; rename_i u hu; simp only [AExpr.eval, iha u hu]
      · cases h
  | op2 o a b iha ihb =>
      intro v h
      simp only [AExpr.stat] at h
      split at h
      · cases h; rename_i u w hu hw; simp only [AExpr.eval, iha u hu, ihb w hw]
      · cases h
  | op3 o a b n iha ihb ihn =>
      intro v h
      simp only [AExpr.stat] at h
      split at h
      · cases h; rename_i u w m hu hw hm; simp only [AExpr.eval, iha u hu, ihb w hw, ihn m hm]
      · cases h

end Midfall.Ir
