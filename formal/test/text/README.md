# `test/text`: byte identity with the deployed Nightfall verifier

`NightfallText.lean` is the root of the executable `midfall-text-test`; `TranscriptSegment.lean`
and `KeyAndDispatch.lean` (the library `TextTest`) hold the transcript segment's records and
checks, and the comparisons of the key load and the interpreter's dispatch. The executable prints
thirty-eight pieces with the one printer (`Midfall/Gen/Print.lean`) and compares each, byte for
byte, with a range of lines of the deployed `Halo2VerifierFee12345B8.sol`, read at run time. No
expected text is stored in the repository.

```
lake build midfall-text-test
lake exe midfall-text-test <path>/Halo2VerifierFee12345B8.sol
```

It prints one line per comparison (`EQUAL`, or `DIFFER` with the first differing position and
twenty characters of each side) and a count, then one line per record fact (test 7) and three
lines per run (test 8). Exit code: 0 when everything passes, 1 otherwise, 2 when the argument or
the file is missing. It is not a default target, because it needs the deployed file.

| Test | Piece | Lines |
| --- | --- | --- |
| 1a | advice loop of user phase 1 (`Midfall.Ir.advLoopPC`) | 992–1004 |
| 1b | `squeeze_to` (`Midfall.Ir.squeezePF`) | 414–425 |
| 1c | the `x4` powers and `v` (`Midfall.Ir.x4BlockPC`) | 3197–3213 |
| 1d | `scalar_inv` with its banner (`Midfall.Ir.scalarInvPF`) | 313–338 |
| 2a | a line holding only spaces | 1585–1607 |
| 2b | a comment glued to a closing brace (`q_pow5`) | 1313–1340 |
| 2c | the `tall` `for` layout | 1289–1297 |
| 3 | `batch_invert`, written as a tree directly | 434–525 |
| 4 | every helper from `scalar_inv` to `squeeze_to`, as one list | 313–426 |
| 5a | the `x4` squeeze call site (`Midfall.Ir.sqCallPC`) | 1210 |
| 5b | a `scalar_inv` call site (`Midfall.Ir.siCallPC`) | 3181 |
| 5c | `let x4 := mload(X4_MPTR)` (`Midfall.Ir.x4GluePC`) | 3193 |
| 5d | the return block (`Midfall.Ir.finalPC`) | 3489–3492 |
| 6 | **the transcript segment** (`Midfall.Ir.transcriptPC nightfallPlan`) | 899–1232 |
| 6a | banner, `transcript_init`, digest (`headPC`) | 899–924 |
| 6b | identity of the committed instance (`idAbsorbPC`) | 926–944 |
| 6c | instance block (`instBlockPC`) | 946–967 |
| 6d | preamble of the proof reads (`proofCursorPC`) | 969–991 |
| 6e | user phases (`phasesPC`) | 992–1004 |
| 6f | `theta` squeeze (`namedSqPC`) | 1011 |
| 6g | multiplicity loop (`g1LoopPC`) | 1016–1023 |
| 6h | `beta`, `gamma` squeezes | 1029–1030 |
| 6i | permutation product loop (`g1LoopPC`) | 1035–1042 |
| 6j | lookups: helper loops and accumulator reads (`lookupsPC`) | 1051–1082 |
| 6k | trashcan loop (`g1LoopPC`) | 1094–1101 |
| 6l | `y` squeeze | 1106 |
| 6m | quotient limb loop (`g1LoopPC`) | 1117–1124 |
| 6n | evaluation loop (`frLoopPC`, spilling) | 1142–1157 |
| 6o | `f_com` read (`g1ReadPC`) | 1170–1172 |
| 6p | `x3` mask (`x3MaskPC`) | 1177–1186 |
| 6q | `q_eval` loop (`frLoopPC`) | 1197–1205 |
| 6r | `pi` read (`g1ReadPC`) | 1216–1218 |
| 6s | closing checks (`closePC`) | 1220–1232 |
| 9a | the key check and load (`Midfall.Ir.vkKeyPC`) | 827–843 |
| 9b | the key block as code, up to the `calldatasize()` check (`Midfall.Ir.vkHeadPC`) | 810–871 |
| 9c | the key section and the accumulator's early check; the `calldatasize()` check is a tree | 810–897 |
| 10a | the interpreter's loop head, fetch and first six arms (`Midfall.Ir.dispatchPC`) | 1608–1666 |
| 10b | the interpreter's default and the loop's end (same print) | 2476–2480 |

Test 7 compares the Nightfall record's derived quantities (proof length, commitment bases,
challenge addresses) with the deployed constants (lines 58–184). Test 8 runs the segment's erasure
in the vendored Yul interpreter (`YulSemantics.Interp.run`), after the four helpers it calls, for
the Nightfall record and for a small made-up record (2 phases, 1 lookup with 0 helpers, no
trashcan, 1 quotient limb): no declaration shadows a visible name, the run ends normally, the
memory words the record implies (commitment copies, spilled evaluations, the `q_eval` cursor)
are there, and with `NUM_INSTANCE_CPTR` one word off the run halts.

Tests 9b and 10a compare a part of what the builder prints, because the deployed text goes on where
the builder stops: 9b drops the block's closing brace; 10a drops the last five lines of the loop
(the default and the closing brace), which 10b compares with their own lines.

The pieces of tests 2 and 3 are defined in the test file itself, not in `Midfall/`.
