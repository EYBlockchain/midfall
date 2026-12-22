import Midfall.Ir.Check

/-!
# RomBench: the cost of a read-only read in the check, as compiled code

## Purpose
The executable `midfall-rom-bench`. It times the check (`checkL`) on straight-line programs that
only read the read-only region (SPEC §7.1), for a payload of 17,056 bytes, the deployed key's
size. The check compares each read's annotated value with the payload, so the time must be
proportional to the number of reads and must not depend on where in the payload they are. The
interpreter's program makes reads of this kind at every instruction. Not a default target; nothing
is proved here.

## Main definitions
* `payload`, `benchLayout`: a made-up payload and the layout around it.
* `reads`: the program of `n` reads, a third each of one byte, two bytes and a whole word.
* `timed`, `run`, `main`: the measurement.

## Main statements
None.

## Proof strategy
Not applicable.

## Assumptions
None. The exit code is 1 if a program is rejected, or if a program with a wrong annotation is
accepted.

## References
SPEC §7.1, §5.5. Run from `formal/` with `lake exe midfall-rom-bench`; results in `README.md` next
to this file.
-/
set_option autoImplicit false

namespace Midfall.RomBench
open Midfall.Ir

/-- The payload's length in words (17,056 bytes). -/
def words : Nat := 533

/-- A payload with no structure to speak of: byte `i` is `i² + 7 i` modulo 251. -/
def payload : Array UInt8 :=
  Array.ofFn fun i : Fin (32 * words) => (i.1 * i.1 + 7 * i.1) % 251 |>.toUInt8

/-- The read-only region. -/
def rom : Rom := ⟨"vk", "vk", payload⟩

/-- The layout: the read-only region at `0x2700` and one other region. -/
def benchLayout : Layout :=
  Layout.ofRegions [("tr", ⟨0x80, 300⟩), ("vk", ⟨0x2700, words⟩)] (some rom) rfl

/-- The kind of read `j`: a byte, a two-byte number, a whole word, in turn. -/
def kind (j : Nat) : RomOp :=
  match j % 3 with
  | 0 => .byte0
  | 1 => .top 2
  | _ => .word

/-- The payload offset of read `j`: spread over the region, any alignment. -/
def offset (j : Nat) : Nat := (j * 7919) % (32 * words - 31)

/-- The load of the key, then `n` reads into the variable `x`, each annotated with its value plus
    `err` (0 for a right annotation). -/
def reads (n err : Nat) : List ACode :=
  .codeCopy (.var "vk") (.lit 0x2700) words ::
  (List.range n).map fun j =>
    .assign "x" (.rom (kind j) (.lit (0x2700 + offset j))
      (((kind j).apply (rom.wordAt (offset j))).toNat + err))

/-- Whether the check accepts `p`, from the state where only `vk` and `x` are in scope. -/
def ok (p : List ACode) : Bool :=
  (checkL ⟨benchLayout, []⟩ none ⟨["x", "vk"], [], DSet.all.kill 0x80 0x10000, true, []⟩ 0
    p).toOption.isSome

/-- Runs `f` and returns its result with the elapsed microseconds (`lazyPure` keeps the call
    between the two clock reads). -/
def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let x ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (x, (t1 - t0) / 1000)

/-- Check a program of `n` reads five times and print the least time; `true` when it is accepted
    and the same program with wrong annotations is rejected. The program is built, and its length
    printed, before the clock starts. -/
def run (n : Nat) : IO Bool := do
  let p := reads n 0
  let sum := p.foldl (fun s c => match c with | .assign _ (.rom _ _ w) => s + w % 7 | _ => s) 0
  let mut best := none
  let mut good := true
  for _ in [0:5] do
    let (b, t) ← timed fun _ => ok p
    good := good && b
    best := some (match best with | some m => min m t | none => t)
  let bad := ok (reads n 1)
  IO.println s!"{n} reads ({p.length} statements, checksum {sum}): accepted {good}, \
    wrong annotations accepted {bad}, {best.getD 0} us"
  return good && !bad

end Midfall.RomBench

open Midfall.RomBench in
/-- Runs the sizes 1,500, 3,000 and 6,000. -/
def main : IO UInt32 := do
  IO.println s!"payload: {payload.size} bytes"
  let mut good := true
  for n in [1500, 3000, 6000] do
    good := (← run n) && good
  return if good then 0 else 1
