# `Midfall/Proofs/Lowering`: soundness of the check

| File | Contents |
| --- | --- |
| `Inv.lean` | The invariant `Inv` (static state describes the machine state), `Post`/`PostW`, the frame `MemKeep` (memory outside the footprint kept), helper environments (`FunsOk`), the flag invariant, the key variable's clause (`RomVar`), the ghost lemmas; `Inv.look` (a statically known value is the variable's value) |
| `Stmt.lean` | Soundness of the call-free statements, sequencing, blocks, `if` |
| `Loop.lean` | Soundness of counted loops |
| `Call.lean` | Soundness of helper calls, including flags kept across calls that make no flag call |
| `Precompile.lean` | Soundness of the two precompile-call statements |
| `Rom.lean` | Soundness of `switch` on a known value and of the key load; the read-only clause after each kind of write (`romKeep_store`, …) |
| `Sound.lean` | `sound`/`soundL` by structural recursion, `holds_of_check`, the two worlds (the ordinary one at any gas oracle: `holds_ordinaryG`, `holds_ordinaryAny`), round 1's run forms (`allRuns`, `someRun`, `rejects_iff`, `ends_iff`) |
| `MayFail.lean` | `failure_monotone_of_check` (and `…G`, `…_any`): a run that returns in the may-fail world returns as in the ordinary world |
| `Block.lean` | The main block: the helper table's definitions and the erasure of the code in one Yul block (`IsBlockOf`); `step_block` (its statements run as the erasure with the helpers in scope), `holds_block` (soundness for the whole block), `holds_block_any` (in the ordinary world at any gas oracle); return and reject in both directions for one block (`BlockTT`, `block_returns_iff`, `block_rejects_iff`, `block_next`); the site pass on concatenations and unrolled blocks (`sitesL_append`, `loopSites_id`, `sitesL_rangeMap`, `sitesL_rangeFlat`) |
| `Window.lean` | `window_of_check`, `windowUntouched_of_check`: a main block of checked code neither writes a window outside its footprint nor depends on it; `windowUntouched_empty` (an empty window), `windowUntouched_of_check_kill` (from the entry state `DSet.all.kill lo hi`); `MainChecked` and `memorySafe_of` (the statement `MemorySafe` from five facts the generator establishes, one being that the layout has no read-only region) |

Reading order: `Inv`, `Stmt`, `Loop`, `Call`, `Precompile`, `Rom`, `Sound`, `MayFail`, `Block`, `Window`.
