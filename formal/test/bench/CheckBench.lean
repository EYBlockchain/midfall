import Midfall.Ir.Check

/-!
# CheckBench: how long the check takes, and how long the meaningful-slot list grows

## Purpose
A benchmark, not part of the library (`Midfall.lean` does not import it). It builds synthetic
annotated programs and runs the check (`checkL`) on them with `#eval`, which interprets the
compiled definitions. For each program it prints the number of checked statements (a loop
iteration counts its statements again), the verdict, the length of the meaningful-slot list at the
end (`DSet.entries`), and the wall time in milliseconds.

## Main definitions
* `benchL`, `benchC`: a layout with a large region `big`, two loop regions `a`, `b`, and thirty
  regions `m0 … m29` (the first of 800 words, the others of 20 to 219 words).
* `straight`, `joins`, `loop`, `mixed`: the four program families.
* `runCase`: check one program and print the measurements.

## Main statements
None.

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §5.5 (the meaningful-slot set), §18.5 (a join could double the old lists). Run from `formal/`
with `lake env lean test/bench/CheckBench.lean`; see `README.md` next to this file.
-/
set_option autoImplicit false

namespace Midfall.Bench
open Midfall.Ir

/-- The words of the mixed region `m k`: 800 for `m0`, 20 to 219 for the others. -/
def mWords (k : Nat) : Nat := if k = 0 then 800 else 20 + (k * 37) % 200

/-- The regions, with their bases: `big` from `0x1000`, then `a`, `b`, then `m0 … m29` back to
    back. -/
def benchRegions : List (RegionName × Region) :=
  let fixed : List (RegionName × Region) :=
    [(.ex "big", ⟨0x1000, 100000⟩), (.ex "a", ⟨0x1000 + 32 * 100000, 10000⟩),
     (.ex "b", ⟨0x1000 + 32 * 110000, 10000⟩)]
  let start := 0x1000 + 32 * 120000
  let ms := (List.range 30).foldl (fun (acc : List (RegionName × Region) × Nat) k =>
    (acc.1 ++ [(.ex s!"m{k}", ⟨acc.2, mWords k⟩)], acc.2 + 32 * mWords k)) ([], start)
  fixed ++ ms.1

/-- The benchmark layout. Bases and sizes are reduced modulo powers of two so that the bound is
    immediate; the values above are below both moduli. -/
def benchL : Layout where
  region r := match benchRegions.lookup r with
    | some g => ⟨g.base % 2 ^ 26, g.words % 2 ^ 20⟩
    | none => ⟨0, 0⟩
  bounded r := by
    split
    · simp only; omega
    · simp

/-- The benchmark context: no helpers. -/
def benchC : Ctx := ⟨benchL, []⟩

/-- The literal address of `r[i]`. -/
def adr (r : RegionName) (i : Nat) : AExpr := .lit (benchL.addr r i)

/-- `acc := mload(r[i])`: a read of a slot. -/
def rd (r : RegionName) (i : Nat) : ACode := .assign "acc" (.load (adr r i) r i)

/-- `mstore(r[i], v)`. -/
def st (r : RegionName) (i v : Nat) : ACode := .store (adr r i) r i (.lit v)

/-- The state the programs start from: nothing in scope, clean; the slot set `D`. -/
def start (D : DSet) : SState := ⟨[], [], D, true, []⟩

/-- 1. Straight line: `n` stores to `big[0 … n-1]`, then `n` reads of them. -/
def straight (n : Nat) : List ACode :=
  [.letE "acc" (.lit 0)] ++ (List.range n).map (fun j => st (.ex "big") j j) ++
    (List.range n).map (fun j => rd (.ex "big") j)

/-- 2. Joins (SPEC §18.5): `k` conditionals in a row on unknown conditions, the `j`-th writing
    `big[2j]` on one path only, then a read of each of those slots. Every second slot, so that
    the written slots do not merge into one interval. -/
def joins (k : Nat) : List ACode :=
  [.letE "acc" (.lit 0)] ++
    (List.range k).map (fun j => .ifNZ (.cd (.lit (32 * j))) [st (.ex "big") (2 * j) 1]) ++
    (List.range k).map (fun j => rd (.ex "big") (2 * j))

/-- 3. A loop of `n` iterations: iteration `i` writes `a[i]`, reads it back into `b[i]`. The
    addresses are variables (`pa`, `pb`) so that every iteration erases to the same Yul. -/
def loop (n : Nat) : List ACode :=
  [.forN n [.letE "i" (.lit 0), .letE "pa" (adr (.ex "a") 0), .letE "pb" (adr (.ex "b") 0)]
    (.op2 .lt (.var "i") (.lit n))
    (fun _ => [.assign "i" (.op2 .add (.var "i") (.lit 1)),
      .assign "pa" (.op2 .add (.var "pa") (.lit 32)),
      .assign "pb" (.op2 .add (.var "pb") (.lit 32))])
    (fun i => [.store (.var "pa") (.ex "a") i (.var "i"),
      .store (.var "pb") (.ex "b") i (.load (.var "pa") (.ex "a") i)])]

/-- The name of mixed region `k`. -/
def mR (k : Nat) : RegionName := .ex s!"m{k}"

/-- One round `t` of the mixed program: a store and a read in region `m (t mod 30)`; every tenth
    round a conditional store into the next region; every 25th a `calldatacopy` of up to eight
    words; every 40th a `keccak256` over up to eight words. -/
def mixedRound (t : Nat) : List ACode :=
  let k := t % 30
  let j := (t * 7919) % mWords k
  let k' := (k + 1) % 30
  let j0 := j - j % 8
  let w := min 8 (mWords k - j0)
  [st (mR k) j t, rd (mR k) j] ++
  (if t % 10 = 0 then [.ifNZ (.cd (.lit t)) [st (mR k') (j % mWords k') 1]] else []) ++
  (if t % 25 = 0 then [.copyCd (adr (mR k) j0) (mR k) j0 (.lit 0) w] else []) ++
  (if t % 40 = 0 then
    [.assign "acc" (.keccak (adr (mR k) j0) (.lit (32 * w)) (mR k) j0 w)] else [])

/-- 4. Mixed: `R` rounds over the thirty regions, then a loop of 800 iterations over `m0` (two
    stores and three assignments each), then `R` more rounds. -/
def mixed (R : Nat) : List ACode :=
  let rounds := fun (o : Nat) => (List.range R).flatMap fun t => mixedRound (o + t)
  [.letE "acc" (.lit 0)] ++ rounds 0 ++
  [.forN 800 [.letE "i" (.lit 0), .letE "p" (adr (.ex "m0") 0)]
    (.op2 .lt (.var "i") (.lit 800))
    (fun _ => [.assign "i" (.op2 .add (.var "i") (.lit 1)),
      .assign "p" (.op2 .add (.var "p") (.lit 32))])
    (fun i => [.store (.var "p") (.ex "m0") i (.var "i"),
      .store (.var "p") (.ex "m0") i (.load (.var "p") (.ex "m0") i)])] ++
  rounds R

mutual
/-- The number of statements the check visits (loop iterations counted each). -/
partial def count : ACode → Nat
  | .block b => 1 + countL b
  | .ifNZ _ b => 1 + countL b
  | .forN n init _ post body =>
      1 + countL init + (List.range n).foldl (fun s i => s + countL (body i) + countL (post i)) 0
  | _ => 1
/-- `count` of a list. -/
partial def countL : List ACode → Nat
  | [] => 0
  | c :: cs => count c + countL cs
end

/-- Check `prog` from `S0`; print statements, verdict, final list length, and milliseconds. -/
def runCase (name : String) (prog : List ACode) (S0 : SState) : IO Unit := do
  let n := countL prog
  let t0 ← IO.monoMsNow
  let r := checkL benchC none S0 0 prog
  let (ok, len, msg) := match r with
    | .ok R => (true, (R.nx.map fun (S : SState) => S.D.entries.length).getD 0, "")
    | .error e => (false, 0, s!" ({e.path}: {e.msg})")
  -- use the result before reading the clock again
  if len = 123456789 then IO.println "unexpected"
  let t1 ← IO.monoMsNow
  IO.println s!"{name}: statements {n}, accepted {ok}{msg}, entries {len}, {t1 - t0} ms"

end Midfall.Bench

open Midfall.Bench Midfall.Ir

-- 1. Straight line.
#eval runCase "straight n=1000" (straight 1000) (start DSet.all)
#eval runCase "straight n=5000" (straight 5000) (start DSet.all)
#eval runCase "straight n=20000" (straight 20000) (start DSet.all)
-- 2. Joins.
#eval runCase "joins k=14" (joins 14) (start DSet.all)
#eval runCase "joins k=1000" (joins 1000) (start DSet.all)
#eval runCase "joins k=5000" (joins 5000) (start DSet.all)
-- 3. A loop.
#eval runCase "loop n=500" (loop 500) (start DSet.all)
#eval runCase "loop n=2000" (loop 2000) (start DSet.all)
#eval runCase "loop n=5000" (loop 5000) (start DSet.all)
-- 4. Mixed, from the generator's entry state (the window `[0x80, 0x1000)` killed).
#eval runCase "mixed R=1000" (mixed 1000) (start (DSet.all.kill 0x80 0x1000))
#eval runCase "mixed R=2000" (mixed 2000) (start (DSet.all.kill 0x80 0x1000))
#eval runCase "mixed R=3700" (mixed 3700) (start (DSet.all.kill 0x80 0x1000))
