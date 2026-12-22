# `Midfall/Proofs/Coverage`: acceptance for every parameter value

| File | Contents |
| --- | --- |
| `Attr.lean` | The state simp set `st_simp` (a simp attribute; its members are tagged in `Seq.lean` and where they are stated) |
| `Mono.lean` | Orders on static states (`SLe`, with the flag order `FLe`) and `check_mono`: more information never turns acceptance into rejection |
| `Triples.lean` | Lower-bound triples `Acc`/`Acc1`, the loop rule `Acc1.forN`, the sequencing lemma `checkL_append` and `Acc.append`, rewrite rules for evaluating the check on symbolic states |
| `Frame.lean` | The frame lemma `check_frame`, and lookup in lower bounds of the shape "entries, then what a state keeps" |
| `Cursor.lean` | The cursor-loop rule with a flag list, `Acc1.forCursorPostF` (and `Acc1.forCursorF`, no post block): for `for { let e := add(c, d·n) } lt(c, e) { post } { body }`, the start, the condition, the exit and the flags kept are proved once; `Acc1.forCursorPost`, `Acc1.forCursor` are the flag-free instances |
| `Ext.lean` | A larger helper table keeps every acceptance (`check_ext`, `Acc.ext`, `Acc1.ext`), table inclusion `FSub` |
| `Seq.lean` | Sequencing pieces: a stronger pre-state, `let`/`:=`/`mstore`/`return` into posts that are functions of the pre-state (`letLow`, `stPost`), unrolled blocks of any length (`Acc.rangeMap`, `Acc.rangeFlat`) |
| `Flags.lean` | Flag-free code keeps a clean state clean (`check_clean`), the clean upgrade of a triple (`Acc.clean`), `noFlag` of the lists builders produce |
| `Helpers.lean` | The helper-table entries: every call instance erases to its entry (`g1I_erase`, `sq_erase`, `si_erase`); the smallest contexts `g1C`, `sqC`, `siC` |
| `Blocks/Transcript.lean` | The transcript family's triples: the advice loop for every count (`adv_loop`, `advLoopP_accepts`), the squeeze call site (`sq_triple`); their `noFlag` and site facts |
| `Blocks/Opening.lean` | The opening family's triples: the `x4` block, both variants, for every number of sets (`x4_triple`), the `scalar_inv` call site (`si_triple`); their `noFlag` and site facts |

Reading order: `Mono`, `Triples`, `Frame`, `Attr`, `Cursor`, `Ext`, `Seq`, `Flags`, `Helpers`,
then `Blocks/`.
