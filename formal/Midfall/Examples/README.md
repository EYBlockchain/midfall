# `Midfall/Examples`: regression examples on code of the deployed contract

Each example is stated from the general theorems only: the erasure is the hand transcription
(`rfl`), the check is decided by `decide +kernel`, and soundness or coverage comes from
`Midfall.Proofs`. The helper instances and constants the examples use (`tiI`, `cwI`, `g1I`,
`siI`, `frMod`, …) are in `Midfall/Ir/Helpers.lean`.

| File | Contents |
| --- | --- |
| `Round3.lean` | Round 3's excerpt (lines 917–950): erasure, check, soundness, the lint; its advice loop is the transcript family's (`advLoopP_excerpt`) |
| `ExcA.lean` | The tail with `ec_pairing`: ordinary world, may-fail world, failure monotonicity |
| `ExcB.lean` | `batch_invert` with its flag call |
| `ExcC.lean` | `scalar_inv` in a loop (a reverting call in every iteration) |
| `Probe.lean` | Flags across helper calls: a flag call guarded by a flag set before a loop of helper calls |
| `Guard.lean` | The layout guard of `raised` as checked code: accepted from the entry state that kills `[0x80, 0x1000)`, rejected if the pointer word is killed too, erases to `Shell.guard .raised` |
| `Rom.lean` | The read-only region: accepted and rejected reads, writes, key loads and `switch`es (`#guard`), and a block that loads the key, reads a byte and switches on it, proved to return the value the generator computed |
| `Qvm.lean` | **The quotient interpreter, end to end**: for every well-formed program the printed block runs as its meaning says (`qBlock_holds`), which is the reference interpreter's run (`qBlock_holds_run`); one instance with native bodies whose hypotheses are proved (`p1_holds`); programs accepted and rejected, changed bytes (`#guard`) |
| `ParamInst.lean` | The instance block: acceptance for every count, from the cursor-loop rule |
| `ParamMean.lean` | The instance block: meaning and exact rejection condition for every count |
| `FlagLoop.lean` | A cursor loop that folds each precompile call's failure into `success`, with a symbolic count, then `if iszero(success) { revert(0, 0) }` and the return block: accepted, from the cursor-loop rule's flag list |
| `Slice.lean` | The vertical slice: four printed blocks (advice loop, `x4` squeeze, `x4` block, `scalar_inv`), two lines of glue and the return block, composed from the families' triples and meanings: accepted, meaning in closed form, return and reject in both directions for the printed Yul |

Reading order: `Round3`, then `ExcA`, `ExcB`, `ExcC`, `Probe`, then `ParamInst`, `ParamMean`,
`FlagLoop`, `Slice`, then `Guard`, `Rom`, `Qvm`. The advice loop's triple and meaning, formerly
`ParamAdv.lean` and `ParamAdvMean.lean`, are in the transcript family's files
(`Midfall/Proofs/Coverage/Blocks/Transcript.lean`, `Midfall/Proofs/Algebra/Meaning/Transcript.lean`).
