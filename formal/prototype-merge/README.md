# formal/prototype-merge

Round 4: copy of `formal/prototype-code` (round 3, one annotated code type) with round 2's
precompile calls merged in (`formal/prototype-call`): two call constructors, a call oracle in
the meaning, two worlds (ordinary, may-fail) under one soundness theorem, the failure flag
discipline in the check, failure monotonicity, and three real excerpts with calls. See the
sections *The code type* and *Calls (round 4)* at the end.

A small compiled Lean 4 prototype that tests the proof architecture of `formal/docs/SPEC.md`
(§2, 4, 5, 9, 13, 18) and the kernel idea of `formal/docs/PLAN.md` §5.6. It is a throw-away
experiment, not the deliverable. No `sorry`, no `axiom`, no `native_decide`; `Proto/Checks.lean`
prints the axioms of every headline theorem.

## Build

```
P=<worktree>/formal/prototype-merge
cd $P
export PATH=$P/../.toolchain/lean-4.35.0-darwin_aarch64/bin:$PATH
lake build
```

Lean 4.35.0, no mathlib. `vendor/` holds the vendored Yul semantics (`YulSemantics`).
`linter.missingDocs` is on in `lakefile.toml`.

## Reading order

1. `Proto/Engine/Triple.lean`: the judgement `Triple` (all runs end in `Q`, and one does).
2. `Proto/Mem/Basic.lean`: layout, slots, `Store`, `Rep`, `BlockSpec`, `Holds`, `rep_after`.
3. `Proto/Blocks/Check.lean`: a small hand-proved block (read the module header first).
4. `Proto/Ir/Prog.lean`: sequencing (`Prog.holds`).
5. `Proto/Gen/Gen.lean`: the toy generator, `lowering`, `coverage`.
6. `Proto/Kernel/Straight.lean`, `Proto/Kernel/Loop.lean`: the two kernels.
7. `Proto/Kernel/Instances.lean`: blocks re-derived from the kernels.
8. `Proto/Checks.lean`: examples and `#print axioms`.

## File map

| File | Layer | What |
|---|---|---|
| `Engine/Wp, WpBridge, WpX, WpTac, LoopRule, Word, Bridge` | Yul engine | copied from `Midfall/Yul/*` (verbatim or trimmed; each header says which) |
| `Engine/Triple` | Yul engine | `Oracles`, `Triple`, composition and loop rules |
| `Engine/Det` | Yul engine | determinism; `Triple.of_exists` |
| `Engine/LoopTriple` | Yul engine | `Triple.loop`: loop rule with the body as a `Triple` |
| `Mem/Basic` | memory | layout, slots, store, representation, block contracts |
| `Blocks/Value` | blocks | value lemmas (`WpVal`) for expressions |
| `Blocks/Arith, Check, ReadEvals` | blocks | blocks 1–3, hand-proved |
| `Blocks/ExecTest` | blocks | execution test with the interpreter |
| `Ir/Prog, Ir/Examples` | IR | programs of blocks, `Prog.holds`, a good and a bad program |
| `Gen/Gen` | generator | toy generator, `lowering`, `coverage` |
| `Gen/Cst` | printer | concrete syntax; block 3 printed as the template prints it |
| `Kernel/Expr` | kernel | word expressions, static evaluation, `WExpr.wpVal` |
| `Kernel/Straight` | kernel | straight lines: `Straight.triple` |
| `Kernel/StraightHolds` | kernel | `Straight.holds`: a line meets its computed contract |
| `Kernel/Loop` | kernel | counted loops: `Loop.triple` |
| `Kernel/Instances` | kernel | blocks 1–3 as kernel instances |
| `Checks` | top | examples, generator runs, `#print axioms` |

## The code type (`Proto/Code/`)

One IR (`ACode`: let, assign, annotated `mstore` / `calldatacopy` / `mcopy`, `revert(0,0)`,
block, `if`, counted `for` with per-iteration annotated bodies, helper calls with per-site
annotated bodies, `leave`, opaque hand-proved blocks), one check (`ACode.check` / `checkL`),
one soundness theorem (`Proto.AC.sound` / `soundL`, for every call relation and gas oracle).

| File | What |
|---|---|
| `Code/Run` | `TT` (all runs + one run, any oracles) and its big-step rules (block, if, for, calls) |
| `Code/Expr` | expressions, operator table, static values, symbolic meaningful-slot sets `DSet` |
| `Code/Code` | `ACode`, erasure `emit`, meaning `sem`, the check |
| `Code/Basic` | `Inv`, `Post`, `FunsOk`, `OpaqueOk`, scope/join lemmas |
| `Code/Stmt`, `Code/Loop`, `Code/Call` | the soundness cases |
| `Code/Sound` | `sound`, `holds_of_check`, round 1's four statement forms |
| `Code/Instances` | round 1's blocks 1–3 as IR values (erasure `rfl`, check `decide`) |
| `Code/Opaque` | round 1's `readEvals_holds` as an opaque table entry (functional oracles) |
| `Code/Excerpt` | deployed contract lines 917–1009 through the code type |
| `Code/Meaning` | a fact about the excerpt's meaning; slow (~175 s), not in the default build: `lake build Proto.Code.Meaning` |

## Calls (round 4)

`ACode` gains `callRevert` (erases to `if iszero(staticcall(…)) { revert(0,0) }` and the
`returndatasize` test), `callFlag` (erases to `x := staticcall(…)`, `x := and(x, eq(…))`) and
`ret` (`return(a, 0x20)`); each call carries a site number, checked by a separate pass
(`sites` / `sitesL`). The meaning takes an oracle `ω : Nat → Precompiles` (site ↦ answer); the
soundness statement (`Sound1 W C x`) holds at every `World` (`ordinary P gf`: calls answer as
`P`; `mayFail P`: any call may fail) with a post `PostW` that names an admissible oracle.
A failure ghost slot (`#fail`) and the static `clean` / `flags` fields of `SState` carry the
flag discipline (`FlagInv`, a conjunct of `Inv`).

| File | What |
|---|---|
| `Code/Bytes` | copied from round 2 (`Proto/Call/Bytes.lean`): words ↔ bytes at a call |
| `Code/World` | `Precompiles`, `Oracle`, `World`, `ordinaryCalls`, `mayFail` |
| `Code/Local` | locality of the meaning in the oracle (sites outside `[lo, hi)` do not matter) |
| `Code/CallRun` | the Yul runs of the two call shapes (exact evaluation) |
| `Code/Flags` | `FlagInv` preservation lemmas |
| `Code/CallSound` | soundness of `callFlag` / `callRevert` |
| `Code/Mono` | Lemma A (`mono_semL`) and `failure_monotone_of_check` |
| `Code/ExcA` | lines 3426–3492 + `ec_pairing` (529–548): five calls, three theorems |
| `Code/ExcB` | `batch_invert` (443–525) on three elements, caller as at line 1262 |
| `Code/ExcC` | `scalar_inv` (322–340) in a synthetic three-iteration loop |
