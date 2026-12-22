import Midfall.Ir.Qvm.Builder

/-!
# Bench: the cost of `Qvm.wf` and of the check, as compiled code

## Purpose
Times `Qvm.wf` and `checkL` on the interpreter block of synthetic well-formed programs (mostly
small arms, a few `modarith7` with three `LIN7` blocks) at several sizes. Run with
`lake exe bench`. Not part of the library (not a default target).

## Main definitions
* `build`: the synthetic programs.
* `timeIt`: the measurements.

## Main statements
None: this file only computes.

## Proof strategy
None.

## Assumptions
None.

## References
`Midfall/Ir/Qvm/Builder.lean`.
-/
set_option autoImplicit false

open Midfall.Ir Midfall.Ir.Qvm
open YulSemantics.EVM (wordFrom)

/-- The start state. -/
def S0t : SState := ⟨["vk", "r"], [], DSet.all, true, []⟩
/-- The configuration: 40 constants, 64 data words, 8 stack words, one tail word. -/
def mkCfg : QCfg := ⟨0x1000, (List.range 40).map (BitVec.ofNat 256 ·), 0, 64, 0, 4, 0, 2, 8,
  List.replicate 32 0xab, 0⟩

/-- One small-arm unit: 16 bytes, starts and ends with no live top. -/
def unit (d : Nat → Nat) (k : Nat) : List QInstr :=
  [.pushMem (d (k % 64)), .mulConstU8 (k % 40), .addMemU16 (d ((k+1) % 64)),
   .mulMemU16 (d ((k+2) % 64)), .neg, .pushMem (d ((k+3) % 64)), .add, .native .perm]

/-- A modarith7 with `nb` LIN7 blocks, condition and seed. -/
def ma (d : Nat → Nat) (k nb : Nat) : MA7 :=
  ⟨some (d (k % 64)), some (k % 40),
   (List.range nb).map (fun b => (List.range 7).map fun i => ((b + i) % 40, d ((k + b + i) % 64))),
   [], [], [], []⟩

/-- `nUnits` units with `nMa` `modarith7` (each followed by the native frame) spread among them.
    -/
def prog (d : Nat → Nat) (nUnits nMa : Nat) : List QInstr :=
  let us := (List.range nUnits).map (unit d)
  let per := if nMa = 0 then nUnits + 1 else nUnits / nMa
  /- The units, with a `modarith7` before every `per`-th. -/
  let rec go : Nat → List (List QInstr) → List QInstr
    | _, [] => []
    | j, u :: rest =>
      (if per ≠ 0 ∧ j % per = 0 ∧ j / per < nMa then [.modarith7 (ma d j 3), .native .perm] else [])
        ++ u ++ go (j + 1) rest
  go 0 us

/-- The program with the data addresses of its own length. -/
def build (nUnits nMa : Nat) : List QInstr :=
  let p0 := prog (fun _ => 0) nUnits nMa
  let n := (encodeProg p0).length
  prog (fun i => mkCfg.dataAddr n + 32 * i) nUnits nMa

/-- Runs `f` and returns its result with the elapsed milliseconds (`lazyPure` keeps the call
    between the two clock reads). -/
def timed {α : Type} (f : Unit → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let x ← IO.lazyPure f
  let t1 ← IO.monoNanosNow
  return (x, (t1 - t0) / 1000000)

/-- The check's verdict on the block of `p`. -/
def verdict (p : List QInstr) : String :=
  match checkL ⟨qLayout mkCfg p, [], fun _ => none⟩ none S0t 0 (qBlock mkCfg p 77 fun _ => []) with
  | .ok R => s!"ok {R.nx.isSome}"
  | .error e => s!"err {repr e}"

/-- The interpreter's layout with the program length `len` given (computed once by the caller);
    the same regions as `qLayout` when `len` is the program's length. For the measurement only. -/
def lenLayout (cfg : QCfg) (len : Nat) (rom : Rom) : Layout where
  region r := if cfg.endAddr len < 2 ^ 32 then qRegion cfg len r else ⟨0, 0⟩
  bounded r := by
    split
    · rename_i h
      simp only [qRegion, QCfg.endAddr, QCfg.stackAddr, QCfg.numerAddr, QCfg.selAddr,
        QCfg.spowAddr, QCfg.dataAddr] at h ⊢
      repeat' split
      all_goals (simp only; omega)
    · decide
  rom := some rom

/-- The verdict with `lenLayout` (length and payload computed once). -/
def verdictLen (p : List QInstr) (len : Nat) (rom : Rom) : String :=
  match checkL ⟨lenLayout mkCfg len rom, [], fun _ => none⟩ none S0t 0
      (qBlock mkCfg p 77 fun _ => []) with
  | .ok R => s!"ok {R.nx.isSome}"
  | .error e => s!"err {repr e}"

/-- Times `wf` and the check on `build nUnits nMa`, then the parts that grow with the offset:
    the abstract states `absAt prog j` (a fold over the first `j` instructions), the payload
    rebuilt per iteration, and one full-word read of the payload at every instruction's offset
    (`wordFrom` indexes a list). -/
def timeIt (label : String) (nUnits nMa : Nat) : IO Unit := do
  let p := build nUnits nMa
  let n := (encodeProg p).length
  IO.println s!"{label}: {p.length} instrs, {n} bytes"
  for _ in [0:2] do
    let (w, tw) ← timed fun _ => Qvm.wf mkCfg p
    let (v, tc) ← timed fun _ => verdict p
    let rom := qRom mkCfg p
    let (v2, tc2) ← timed fun _ => verdictLen p n rom
    let (sa, ta) ← timed fun _ =>
      (List.range p.length).foldl (fun acc j => acc + (absAt p j).off) 0
    let (sr, tr) ← timed fun _ =>
      (List.range p.length).foldl (fun acc _ => acc + (mkCfg.romBytes p).length) 0
    let rb := mkCfg.romBytes p
    let (sw, tw2) ← timed fun _ =>
      (List.range p.length).foldl (fun acc j =>
        acc + (wordFrom rb (32 * mkCfg.pre.length + (absAt p j).off)).toNat % 7) 0
    IO.println s!"  wf={w} {tw} ms | check={v.take 60} {tc} ms | \
      len-once {v2.take 9} {tc2} ms | absAt {ta} ms ({sa % 10}) | \
      romBytes/iter {tr} ms ({sr % 10}) | \
      absAt+wordFrom/iter {tw2} ms ({sw % 10})"

/-- The sizes: about 2,250, 4,500 and 9,000 bytes, with 10, 20 and 40 `modarith7`. -/
def main : IO Unit := do
  timeIt "S1" 88 10
  timeIt "S2" 175 20
  timeIt "S3" 350 40
