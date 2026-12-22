import NativeBody

/-!
# DeployedProgram: the deployed memory map, key payload and quotient program

## Purpose
What the tests on the deployed Nightfall contracts read from them: the addresses of the generated
memory (V l.n is line n of the verifier), the payload in the key contract's text, and the quotient
program in the payload, decoded. Used by `midfall-qvm-deployed` and `midfall-nightfall`.

## Main definitions
* `vkMptr` … `nIdent`: the deployed memory map. `mkCfg`: the interpreter's configuration from it.
* `payloadOf`: the payload, from the key contract's `mstore` lines.
* `decodeAll`: the program, from its bytes.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
The decoder is not trusted: the tests encode its result again and compare the bytes.

## References
SPEC §7.1, §18.10, §18.11; `test/qvm/README.md`.
-/
set_option autoImplicit false

open Midfall.Ir Midfall.Ir.Qvm Midfall.QvmTest
open YulSemantics.EVM (U256)

/-! ### The deployed memory map -/

/-- `VK_MPTR` (V l.71). -/
def vkMptr : Nat := 0x2700
/-- `EXPECTED_VK_PAYLOAD_LENGTH` (V l.44). -/
def payloadLen : Nat := 17056
/-- `q_const_mptr` (V l.1431). -/
def constMptr : Nat := 0x2b00
/-- `q_program_mptr` (V l.1434). -/
def progMptr : Nat := 0x4140
/-- The program's length, in `q_end` (V l.1581). -/
def progLen : Nat := 0x11cf
/-- `CHALLENGE_MPTR` (V l.88): the first word after the payload; the data region starts here. -/
def challengeMptr : Nat := 0x69a0
/-- `Y_MPTR` (V l.98). -/
def yMptr : Nat := 0x6a20
/-- `SELECTOR_ACC_MPTR` (V l.158): the selector buckets; the data region ends here. -/
def selMptr : Nat := 0xa1e0
/-- The buckets' total size, the zeroing loop's bound (V l.1443). -/
def selBytes : Nat := 0x140
/-- The main accumulator (V l.1439). -/
def numerMptr : Nat := 0xa320
/-- The base of the selector `y`-powers (V l.1459). -/
def spowMptr : Nat := 0xa360
/-- One past the last power index, the power loop's bound (V l.1454). -/
def powBound : Nat := 49
/-- `q_sp` at the start (V l.1583). -/
def stackMptr : Nat := 0xa980
/-- `TRACE_U256_MPTR` (V l.161): the next named address after the stack's base. -/
def stackEnd : Nat := 0xd3e0
/-- The cases of `native_identity`'s inner switch: `0` to `3` (V l.2167 onward). -/
def nIdent : Nat := 4

/-- **The configuration**: the deployed map in the model's fields, the payload's words and tail
    from the key. -/
def mkCfg (pay : Array UInt8) : QCfg where
  base := vkMptr
  pre := (List.range ((progMptr - vkMptr) / 32)).map fun w =>
    BitVec.ofNat 256 ((pay.extract (32 * w) (32 * w + 32)).foldl (fun n b => 256 * n + b.toNat) 0)
  chead := (constMptr - vkMptr) / 32
  ndata := (selMptr - challengeMptr) / 32
  yIdx := (yMptr - challengeMptr) / 32
  nsel := selBytes / 32
  ngap := (spowMptr - numerMptr) / 32 - 1
  npow := powBound
  nstack := (stackEnd - stackMptr) / 32
  tail := (pay.extract (progMptr - vkMptr + 32 * ((progLen + 31) / 32)) pay.size)
  nident := nIdent

/-! ### Reading the key contract -/

/-- The offset and the value of a line `mstore(add(payload, 0x…), 0x…)`. -/
def wordLine (l : String) : Option (Nat × Nat) :=
  match tokens l with
  | "mstore" :: "(" :: "add" :: "(" :: "payload" :: "," :: o :: ")" :: "," :: v :: _ => do
      return (← number o, ← number v)
  | _ => none

/-- **The payload** of `n` bytes, or the first offset at which the lines are not consecutive
    words. -/
def payloadOf (src : String) (n : Nat) : Except String (Array UInt8) := do
  let ws := (src.splitOn "\n").filterMap wordLine
  let pay ← ws.foldlM (init := (#[] : Array UInt8)) fun acc (o, v) =>
    if o = acc.size then
      .ok (acc ++ ((List.range 32).map fun i => UInt8.ofNat (v / 256 ^ (31 - i))).toArray)
    else .error s!"payload word at {o}, expected {acc.size}"
  if pay.size = n then .ok pay else .error s!"payload of {pay.size} bytes, expected {n}"

/-! ### The decoder -/

/-- The big-endian `u16` at `p`. -/
def u16At (b : Array UInt8) (p : Nat) : Nat := 256 * (b.getD p 0).toNat + (b.getD (p + 1) 0).toNat
/-- The byte at `p`. -/
def u8At (b : Array UInt8) (p : Nat) : Nat := (b.getD p 0).toNat
/-- `n` (constant, pointer) terms from `p`. -/
def terms (b : Array UInt8) (p n : Nat) : List (Nat × Nat) :=
  (List.range n).map fun i => (u8At b (p + 3 * i), u16At b (p + 3 * i + 1))

/-- The operands of a `modarith7` whose opcode is at `p - 1`. -/
def decodeMa7 (b : Array UInt8) (p : Nat) : MA7 :=
  let fl := u8At b p
  let p1 := p + 1
  let p2 := if fl % 2 = 1 then p1 + 2 else p1
  let p3 := if fl / 2 % 2 = 1 then p2 + 1 else p2
  let cnt := fun i => u8At b (p3 + i)
  let kL := p3 + 5
  let kR := kL + 21 * cnt 0
  let kP := kR + 23 * cnt 1
  let kM := kP + 17 * cnt 2
  let kX := kM + 3 * cnt 3
  { cond := if fl % 2 = 1 then some (u16At b p1) else none
    seed := if fl / 2 % 2 = 1 then some (u8At b p2) else none
    lin := (List.range (cnt 0)).map fun j => terms b (kL + 21 * j) 7
    rows := (List.range (cnt 1)).map fun j => (u16At b (kR + 23 * j), terms b (kR + 23 * j + 2) 7)
    pairs := (List.range (cnt 2)).map fun j => (u16At b (kP + 17 * j), u16At b (kP + 17 * j + 2),
      (List.range 13).map fun i => u8At b (kP + 17 * j + 4 + i))
    mems := terms b kM (cnt 3)
    prods := (List.range (cnt 4)).map fun j =>
      (u8At b (kX + 5 * j), u16At b (kX + 5 * j + 1), u16At b (kX + 5 * j + 3)) }

/-- The instruction at byte `p`, or `none` for an opcode outside the model. -/
def decodeOne (b : Array UInt8) (p : Nat) : Option QInstr :=
  match u8At b p with
  | 0x05 => some (.pushMem (u16At b (p + 1)))
  | 0x06 => some .add
  | 0x08 => some .neg
  | 0x0b => some (.foldSelector (u8At b (p + 1)) (u16At b (p + 2)))
  | 0x0d => some (.mulConstU8 (u8At b (p + 1)))
  | 0x10 => some (.addMemU16 (u16At b (p + 1)))
  | 0x11 => some (.mulMemU16 (u16At b (p + 1)))
  | 0x19 => some (.native .perm)
  | 0x1b => some (.native (.ident (u16At b (p + 1))))
  | 0x1f => some (.native .lookup)
  | 0x21 => some (.modarith7 (decodeMa7 b (p + 1)))
  | _ => none

/-- **The decoder**, from byte `p`, at most `fuel` instructions. -/
def decodeAll (b : Array UInt8) : Nat → Nat → Except String (List QInstr)
  | 0, p => if p = b.size then .ok [] else .error s!"out of fuel at byte {p}"
  | fuel + 1, p =>
      if p = b.size then .ok [] else
      match decodeOne b p with
      | none => .error s!"opcode {u8At b p} at byte {p} is not in the model"
      | some i => (i :: ·) <$> decodeAll b fuel (p + i.size)
