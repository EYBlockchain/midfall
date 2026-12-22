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
| `Sections/` | **The main block, section by section** (`docs/COVERAGE.md`): the state at each cut (`Cuts`, `Slots`), one triple per section (`Small`, `Lin`, `Transcript`, …), the whole block and the last stage (`Main`); the planner refuses no supported key before the quotient (`Plain`, `PlanOk`), and its records have the sizes and pass the tests that the last stage needs (`Facts`, `Records`) |
| `Text/` | **The text test never fails** (`textOk_build`): the test on the builders' language (`Rules`, `Table`, `Code`), one lemma per builder, the interpreter's compiler (`Steps`, `Native`, `Quotient`; the first two for both quotients), the direct quotient (`Direct/Main`), the lines around it (`Lines`, `Key`, `KeyNotes`), what the text of a quotient must satisfy (`Section`: `SectionText`), the values of the constants (`Values`) |
| `Blocks/Transcript.lean` | The transcript family's triples: the advice loop for every count (`adv_loop`, `advLoopP_accepts`), the squeeze call site (`sq_triple`); their `noFlag` and site facts |
| `Blocks/Opening.lean` | The opening family's triples: the `x4` block, both variants, for every number of sets (`x4_triple`), the `scalar_inv` call site (`si_triple`); their `noFlag` and site facts |
| `Blocks/Quotient/` | **The quotient interpreter is accepted for every well-formed program** (`block_ok`), in the order below |
| `… Scratch.lean` | The scratch words that the native bodies write: what a body keeps (`Scratch`), the same for a part of the interpreter and for a function of the direct quotient |
| `… Setup.lean` | The bound at the head of an iteration (`QBound`), a function of the abstract state; the start facts `QPre` and when they hold (`QPre.of_above`); the slots an arm may read and what its writes keep |
| `… NativeCheck.lean` | The hypothesis on the native bodies (`NatAcc`), and the Boolean function that decides it (`natAccB`, `natAcc_of_check`) |
| `… Arith.lean` | The values of the bytecode reads, the read-only check at the bound (`romOk_q`) |
| `… Reads.lean` | From an instruction's bytes to its reads, and the facts its operands give (`At`, `dptr_facts`) |
| `… Arms.lean` | An iteration reduces to its arm (`iter_frame`); the small arms (`neg_ok`, `pop_ok`, …) |
| `… CLoop.lean` | The rule for counted loops (`Acc1.cloop`) |
| `… Mid.lean` | What the code around a record keeps (`Mid`), and the two loops over records: with a counter (`counted_ok`), up to an end address (`cursor_ok`) |
| `… Record.lean`, `Records.lean` | One record added to an accumulator (`record_ok`); the arms made of records (`addConstMem_ok`, `addProd_ok`, `run_ok`, `lin7_ok`) |
| `… Ma7Bytes.lean`, `Ma7Groups.lean`, `Ma7.lean` | `modarith7`: its bytes, its five groups, the arm (`modarith7_ok`) |
| `… Fold.lean`, `Native.lean` | `fold_selector` (`fold_ok`); the native frames, from the acceptance of the bodies (`native_ok`) |
| `… Loop.lean`, `Block.lean` | One iteration (`step_ok`), the loop (`loop_ok`), the block (`block_ok`) |
| `… Sites.lean` | The block has no precompile call (`qBlock_sites`) |
| `Sections/Quotient.lean` | **The quotient block is accepted in the main contract** (`quot_ok`), from the facts `QuotFacts` about its record |
| `Sections/Quotient/` | The parts of that proof: `Known` (the names whose values are known), `Frame`, `Steps`, `Emit` (the printed lines of a gate, a list compression), `Wf` (what the records must satisfy: `PartsWf`, `QuotFacts`), `Perm*` and `Lookup*` (the native bodies, `perm_ok`, `lookup_ok`), `Start`, `Finish`, `Quiet` (the code around the loop) |
| `… Plan*.lean` | **The planner's records satisfy `QuotFacts`** (`QuotFacts.of_plan`) |
| `… Families`, `FamilyCalls`, `FamiliesPlan` | The same native bodies as functions of the direct quotient: each body is accepted, and so is a call of it (`family_call_ok`), for the planner's records (`familiesWf_plan`) |
| `Sections/Direct/` | **The direct quotient is accepted, for every plan** (`direct_accepted`, in `Accepted`): the rules for its three new forms (`Rules`), which words are written (`Memory`, `Writes`), the helpers and the printed expressions (`Helpers`, `Tree`, `Identity`, `Reads`), the parts of the section in their order (`Start`, `Copies`, `Before`, `Gates`, `Section`), the functions' names (`Names`), no precompile call and `r` unchanged (`Quiet`), the planner's record (`OfPlan`) |
| `Sections/QuotientPlan.lean`, `QuotientPlan/` | **The planner succeeds on the quotient** (`build_of_plan`): the second compilation is the first with moved addresses (`compile_up`), so it has the same sizes; the test of the map and the key plan succeed. For the direct quotient: `Direct*`, `Families`, `Key` |
| `../QuotientPart.lean` | **What the rest of the proof needs of a quotient, whichever it is** (`QuotientOf`): it is what the planner made, by one of the two options. Each fact is one theorem with two cases: `QuotientOf.map_ok`, `.names`, `.sites`, `.accepted`, `.text`. After these, only the bound on the memory (`BuildOf.small`) looks at the option |

Reading order: `Mono`, `Triples`, `Frame`, `Attr`, `Cursor`, `Ext`, `Seq`, `Flags`, `Helpers`,
then `Blocks/`, then `Sections/`.
