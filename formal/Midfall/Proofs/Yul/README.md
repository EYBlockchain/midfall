# `Midfall/Proofs/Yul`: facts about the Yul semantics

| File | Contents |
| --- | --- |
| `Word.lean` | `Same` (states that agree but for memory), words and bytes of the EVM engine, `Rejected` |
| `Bytes.lean` | Byte lists of words, reading back what was written; a word from its bytes (`wordFrom_wordBytes`, `wordBytes_inj`, `byteAt_eq`), an answer as long as the old bytes (`overlay_same_len`) |
| `Run.lean` | The dialect `DG`, the run judgement `TT` (all runs end in `Q`, and one exists) and its rules |
| `World.lean` | Worlds: the call relation of the ordinary world and of the may-fail world, admissible oracles |
| `Memory.lean` | `DInv` (the store describes the meaningful slots of memory, and the read-only words hold the payload: `RomMem`) and its rules |
| `Expr.lean` | Expressions: every run of an expression the check accepts gives its meaning |
| `WorldLe.lean` | A run stays a run when more answers of calls are permitted (`step_mono`): from the ordinary world to the may-fail world |
| `LoopHead.lean` | A loop that passes `headsOk` never needs a rule that the semantics lacks (`loopHead_outcome`) |
| `CallRun.lean` | Run rules for the two precompile-call shapes |

Reading order: `Word`, `Bytes`, `Run`, `World`, `Memory`, `Expr`, `CallRun`; then `WorldLe` and
`LoopHead`, which nothing else here uses.
