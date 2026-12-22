import Midfall.Ir.Qvm.Builder

/-!
# Deployed: the deployed quotient program, run through `Qvm.wf` and the check

## Purpose
An end-to-end run-time test: the quotient program stored in a deployed verifying-key contract is
decoded into `QInstr`, and `Qvm.wf` and `checkL` are evaluated on it as compiled code. Usage:
`lake exe deployed <key contract .sol>`. Not part of the library (not a default target), and not
a proof: it reports what the compiled functions return. Nothing of the deployed file is stored
here; the executable reads it when run. The constants below are the deployed verifier's memory
map, each cited with its line in `Halo2VerifierFee12345B8.sol` ("V" below).

## Main definitions
* `payloadOf`: the key payload, from the contract's `mstore(add(payload, …), …)` lines.
* `decodeOne`, `decodeAll`: the decoder (structural recursion on fuel).
* `mkCfg`: the configuration of the deployed memory map.
* `main`: the comparisons, `Qvm.wf`, the check, and the times.

## Main statements
None: this file only computes.

## Proof strategy
None. The decoder is not trusted: `main` re-encodes its result and compares the bytes.

## Assumptions
The start state is the one of the acceptance theorem's hypotheses (`QPre`): `vk` and `r` are
bound, and every slot outside the payload is meaningful — the inline prefix that runs before the
loop (V l.1463–1565), the bucket-zeroing loop and the power loop (V l.1443–1460) are not modelled.
The native bodies are empty, so only the frames of the native arms are checked. The code hash is a
placeholder.

## References
`Midfall/Ir/Qvm/Instr.lean` (the encoding), `Midfall/Ir/Qvm/Builder.lean` (the block).
-/
set_option autoImplicit false

open Midfall.Ir Midfall.Ir.Qvm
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
  tail := (pay.extract (progMptr - vkMptr + 32 * ((progLen + 31) / 32)) pay.size).toList
  nident := nIdent

/-! ### Reading the key contract -/

/-- A hexadecimal digit. -/
def hexDigit (c : Char) : Option Nat :=
  if c.isDigit then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The number after `0x` at the head of `s` (up to the first non-digit). -/
def hexAt (s : String) : Option Nat :=
  match s.trimAscii.toString.toList with
  | '0' :: 'x' :: ds =>
      let ds := ds.takeWhile fun c => (hexDigit c).isSome
      if ds.isEmpty then none else some (ds.foldl (fun n c => 16 * n + (hexDigit c).getD 0) 0)
  | _ => none

/-- The offset and the value of a line `mstore(add(payload, 0x…), 0x…)`. -/
def wordLine (l : String) : Option (Nat × Nat) :=
  match l.splitOn "mstore(add(payload," with
  | [_, rest] => match rest.splitOn ")," with
      | o :: v :: _ => do return (← hexAt o, ← hexAt v)
      | _ => none
  | _ => none

/-- **The payload** of `n` bytes, or the first offset at which the lines are not consecutive
    words. -/
def payloadOf (src : String) (n : Nat) : Except String (Array UInt8) := do
  let ws := (src.splitOn "\n").filterMap wordLine
  let pay ← ws.foldlM (init := (#[] : Array UInt8)) fun acc (o, v) =>
    if o = acc.size then
      .ok (acc ++ ((List.range 32).map fun i => UInt8.ofNat (v / 256 ^ (31 - i))).toArray)
    else .error s!"payload word at 0x{String.ofList (Nat.toDigits 16 o)}, expected {acc.size}"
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

/-! ### The run -/

/-- The start state (see the module's Assumptions). -/
def startState : SState := ⟨["vk", "r"], [], DSet.all, true, []⟩

/-- The verdict of `checkL` on the block of `p`, with native bodies empty. -/
def blockVerdict (cfg : QCfg) (L : Layout) (p : List QInstr) : String :=
  match checkL ⟨L, [], fun _ => none⟩ none startState 0 (qBlock cfg p 77 fun _ => []) with
  | .ok R => s!"accepted, normal exit {R.nx.isSome}"
  | .error e => s!"REJECTED: {(repr e).pretty.take 400}"

/-- The instructions `wfStep` rejects: index, byte offset, spilled depth, live top. -/
def wfFailures (cfg : QCfg) (p : List QInstr) : List (Nat × QInstr × QAbs) :=
  let len := (encodeProg p).length
  let go := p.foldl (init := (0, QAbs.init, [])) fun (j, a, bad) i =>
    (j + 1, stepAbs a i, if wfStep cfg len a i then bad else (j, i, a) :: bad)
  go.2.2.reverse

/-- Runs `f` and returns its result with the elapsed milliseconds. -/
def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let x ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (x, (t1 - t0) / 1000000)

/-- Prints a comparison between the model's value and the deployed literal. -/
def cmp (what : String) (model deployed : Nat) : IO Unit :=
  IO.println s!"  {what}: model {model}, deployed {deployed}: \
    {if model = deployed then "equal" else "DIFFERENT"}"

/-- How many instructions satisfy `f`. -/
def count (p : List QInstr) (f : QInstr → Bool) : Nat := (p.filter f).length

/-- Reads the key, decodes, compares, then times `Qvm.wf` and the check. -/
def run (src : String) : IO UInt32 := do
  let pay ← match payloadOf src payloadLen with
    | .ok b => pure b
    | .error e => IO.eprintln e; return 1
  let bytes := pay.extract (progMptr - vkMptr) (progMptr - vkMptr + progLen)
  let p ← match decodeAll bytes progLen 0 with
    | .ok p => pure p
    | .error e => IO.eprintln e; return 1
  let cfg := mkCfg pay
  let len := (encodeProg p).length
  IO.println s!"payload {pay.size} bytes; program {bytes.size} bytes, {p.length} instructions"
  let ms := p.filterMap fun | .modarith7 m => some m | _ => none
  IO.println s!"  modarith7 {ms.length} (blocks: lin {(ms.map (·.lin.length)).sum}, \
    row {(ms.map (·.rows.length)).sum}, pair {(ms.map (·.pairs.length)).sum}, \
    mem {(ms.map (·.mems.length)).sum}, prod {(ms.map (·.prods.length)).sum}), \
    fold_selector {count p fun | .foldSelector .. => true | _ => false}, \
    native {count p fun | .native _ => true | _ => false}"
  IO.println s!"re-encoding equals the program's bytes: {encodeProg p == bytes.toList}"
  IO.println s!"the model's payload equals the key's: {cfg.romBytes p == pay.toList}"
  IO.println "addresses:"
  cmp "q_const_mptr" cfg.constAddr constMptr
  cmp "q_program_mptr" cfg.progAddr progMptr
  cmp "end of payload" (cfg.dataAddr len) challengeMptr
  cmp "y" (cfg.dataAddr len + 32 * cfg.yIdx) yMptr
  cmp "selector buckets" (cfg.selAddr len) selMptr
  cmp "accumulator" (cfg.numerAddr len) numerMptr
  cmp "powers" (cfg.spowAddr len) spowMptr
  cmp "stack" (cfg.stackAddr len) stackMptr
  cmp "end of stack" (cfg.endAddr len) stackEnd
  let (w, tw) ← timed fun _ => Qvm.wf cfg p
  IO.println s!"(a) Qvm.wf: {w} ({tw} ms); configuration ok: {cfg.ok len}"
  for (j, i, a) in wfFailures cfg p do
    IO.println s!"  wfStep rejects instruction {j} at {repr a}: {repr i}"
  let (v, tc) ← timed fun _ => blockVerdict cfg (qLayout cfg p) p
  IO.println s!"(b) checkL on the block, native bodies empty: {v} ({tc} ms)"
  -- A control: one changed program byte (the middle one) must make the check reject.
  let k := progMptr - vkMptr + progLen / 2
  let L := { qLayout cfg p with
    rom := some ⟨"vk", "vk", pay.toList.set k (pay.getD k 0 ^^^ 1)⟩ }
  let (v, tc) ← timed fun _ => blockVerdict cfg L p
  IO.println s!"control, program byte {progLen / 2} changed: {v} ({tc} ms)"
  return 0

/-- See the module docstring. -/
def main : List String → IO UInt32
  | [path] => do run (← IO.FS.readFile path)
  | _ => do IO.eprintln "usage: lake exe deployed <key contract .sol>"; return 2
