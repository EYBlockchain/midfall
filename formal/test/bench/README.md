# Benchmarks of the check

Two files: `CheckBench.lean` (the check as a whole, interpreted; most of this page) and
`RomBench.lean` (one read-only read, compiled; last section).

## `CheckBench.lean`

How long the check (`Midfall.Ir.checkL`) takes on synthetic annotated programs, and how long the
meaningful-slot list (`DSet.entries`, SPEC §5.5) is at the end. The file is not part of the
library: `Midfall.lean` does not import it and `lake build` does not build it.

### How to rerun

From `formal/`, after `lake build` (the file needs the compiled `Midfall.Ir.Check`):

```
lake env lean test/bench/CheckBench.lean
```

With the local toolchain: `.toolchain/lean-4.36.0-darwin_aarch64/bin/lake env
.toolchain/lean-4.36.0-darwin_aarch64/bin/lean test/bench/CheckBench.lean` (the timings below were
taken on Lean 4.35.0). Each `#eval` prints
one line. The whole file takes about 40 s.

The check runs in Lean's interpreter (`#eval` interprets the definitions of the imported modules).
No executable is built, so nothing of Mathlib is compiled. A compiled run would be faster by a
constant factor; the growth rates below would not change.

### The programs

| Case | Program | Sizes |
| --- | --- | --- |
| straight | `n` stores to `big[0 … n-1]`, then `n` reads of them | `n` = 1,000, 5,000, 20,000 |
| joins | `k` conditionals on unknown conditions (`calldataload`), the `j`-th writing `big[2j]` on one path only (SPEC §18.5), then a read of each slot | `k` = 14, 1,000, 5,000 |
| loop | `forN n`: iteration `i` writes `a[i]` and writes `b[i]` with the value read back from `a[i]`; three assignments in the post block | `n` = 500, 2,000, 5,000 |
| mixed | thirty regions `m0 … m29` (800 words, then 20 to 219 words); `R` rounds of a store and a read at a scattered slot, a conditional store every 10th round, an 8-word `calldatacopy` every 25th, an 8-word `keccak256` every 40th; then a loop of 800 iterations over `m0`; then `R` more rounds. The start state is the generator's, `DSet.all.kill 0x80 0x1000` | `R` = 1,000, 2,000, 3,700 (the last is about 20,000 statements) |

"Statements" counts every statement the check visits, a loop's body and post block once per
iteration.

### Results

Apple M2 Pro, 32 GB, Lean 4.35.0, interpreted. Every program is accepted.

| Case | Statements | Entries at the end | Time (ms) |
| --- | ---: | ---: | ---: |
| straight n=1000 | 2,001 | 1 | 10 |
| straight n=5000 | 10,001 | 1 | 46 |
| straight n=20000 | 40,001 | 1 | 186 |
| joins k=14 | 43 | 14 | 1 |
| joins k=1000 | 3,001 | 1,000 | 895 |
| joins k=5000 | 15,001 | 5,000 | 22,164 |
| loop n=500 | 2,504 | 2 | 24 |
| loop n=2000 | 10,004 | 2 | 91 |
| loop n=5000 | 25,004 | 2 | 231 |
| mixed R=1000 | 7,734 | 877 | 1,747 |
| mixed R=2000 | 12,264 | 817 | 3,495 |
| mixed R=3700 | 19,965 | 748 | 6,042 |

### What the numbers say

- **The list stays as long as the number of maximal written runs, not the number of
  statements.** Consecutive writes to one region merge into one entry: 40,001 statements of the
  straight case end with one entry, a loop of 5,000 iterations with two (one per region). The
  fourteen joins of SPEC §18.5, which made the old lists 344,043 entries long, give 14 entries:
  one per slot written, since the slots are not adjacent.
- **Time per statement is linear in the length of the list.** Every operation walks the whole
  list, because each one is proved correct for any list and so may not stop early on the
  strength of the list being sorted. With a short list (straight, loop) the check is linear in
  the number of statements: 5 µs (straight) to 9 µs (loop) per statement, whatever `n`.
- **So the check is super-linear only when the list grows with the program.** That happens when
  the program writes many slots that are not adjacent: the joins case writes every second slot,
  and its time is quadratic in `k` (five times the conditionals, 25 times the time). The mixed
  case is in between: its scattered writes keep 750 to 880 entries, and its time per statement
  stays near 0.3 ms, so it grows linearly in the statements at that list length.
- **Where the time goes** (mixed, `R` = 2,000, measured by removing one kind of statement at a
  time): writes about three quarters (a write cuts its bytes out of every entry, rebuilding the
  list, then inserts the new entry, a second walk); reads about a fifth (one walk, no
  allocation); joins about a twentieth (a join walks the two lists side by side and keeps shared
  entries once, so it is linear when the two paths differ in few places).
- Making a read stop at the first entry past its slot, or a write rebuild only the entries up to
  the ones it overlaps, would make each operation cost about the entries it passes rather than
  all of them, but the proofs would then need the list to be sorted and disjoint, which this
  design avoids (SPEC §5.5: no theorem needs the shape).

## `RomBench.lean`: a read-only read costs the same wherever it is

The executable `midfall-rom-bench` (not a default target) times the check of programs that load the
key and then only read it (SPEC §7.1): `n` reads at spread-out offsets of a 17,056-byte payload
(the deployed key's size), one third each of one byte, two bytes and a whole word.

```
lake exe midfall-rom-bench
```

Apple M2 Pro, 32 GB, Lean 4.35.0, compiled; the least of five runs.

| Reads | Time (ms) |
| ---: | ---: |
| 1,500 | 25 |
| 3,000 | 50 |
| 6,000 | 100 |

The time is proportional to the number of reads, 17 µs each. The payload is an array
(`Rom.arr`), so a read is 32 constant-time accesses (`Rom.wordAt`); the statements speak of its
list view (`Rom.bytes`), and `Rom.wordAt_eq` proves the two equal. The layout is a table
(`Layout.ofRegions`), so looking a region up never touches the payload.
