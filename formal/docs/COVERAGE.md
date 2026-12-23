# Coverage: how the proof is cut

The theorem is `gen_coverage : Statements.Coverage gen` (`Midfall/Proofs/Coverage/Main.lean`); it uses
Lean's three standard axioms and nothing else.

The statement is `Statements.Coverage gen`: for every hash and every supported input, the
generator returns a contract. `gen` is `Plan.build` (the planner) followed by `assemble` (the
checks). So there are two halves.

* **C1.** On supported inputs `Plan.build` refuses nothing.
* **C2.** On the records it returns, every test of `assemble` passes. The large one is the check of
  the whole main block (`checkL`), for every plan.

Files: `Midfall/Proofs/Coverage/Main.lean` puts the parts together, and has the class as a list of
named tests (`supportedChecks`, `supported_iff`); the parts are in `Midfall/Proofs/Coverage/Sections/`;
the class is `Midfall/Spec/Supported.lean`.

## 1. Architecture

1. The main block is cut into eleven sections (`Sections/Main.lean`, `sec`), in the order of
   `MainPlan.parts`. `partsCode_sections` says the block is their concatenation.
2. At each cut there is one lower bound on the static state (§2). Each section has one triple
   `Acc C none (cut before) (code) (cut after)`: accepted from every state above the first, ends
   above the second. `SectionsOk` is the list of the eleven; `main_accepted` chains them
   (`Acc.append`) and gives the check of the block.
3. A section's proof sees its own record, the memory map `m` as inequalities (`IsMain`,
   `MainMap.ok_iff`), and a small structure of facts about its record (`…Facts m P`). It does not
   see the planner. A separate lemma (`…Facts.of_plan`) derives the facts from the closed forms of
   `LayoutPlan`.
4. `assemble_ok` puts everything together: the test of the records (`recordsAgree_ok`), the
   conditions proved for every plan (regions below `2^32` and off solc's window, first block,
   layout guard), the numbering of the precompile calls (`main_sites`), and the check.
5. `gen_coverage` is C1 (`build_ok`) followed by C2 (`built_ok`).

## 2. The cuts

One shape: `cutS L ns sel clean` = the names `ns` in scope; `r` known to be the scalar modulus;
the slots of `persD L sel` meaningful; clean, or not clean with `success` a flag.
`persD L sel` is: the key's payload (`vk`) and `data` wholly written, and the selector sums if
`sel`. Nothing else is promised, so a section may use any scratch.

| Cut | Lower bound |
|---|---|
| start, and after the layout guard | `entryS`: the assembler's own start state |
| after `r` and `success` | `preKeyS`: `r` known, the slots of the start |
| after the key section, after the accumulator's check | `cutS baseNames false true` |
| after the transcript, after the Lagrange section | `cutS t false true` |
| after the quotient, after the linearization | `cutS t true true` |
| after the multi-open | `cutS t false false` |
| after the final pairing | `cutS t false true` |

`t = tNames M.transcript`: the base names and the walk cursors; a cursor is declared only when its
kind has a count above zero (`walkNames`). Why this works: `persD_write` (`Sections/Slots.lean`)
says a write inside `vk` or `data`, below the payload, or above `data` keeps `persD`.

Tested before it was proved: `midfall-corpus --bounds corpus/pin-outputs` checks each section from its
bound and compares its end with the next bound. All 23 circuits inside the class hold in both
layouts; the two others are outside for known reasons (§6).

## 3. The parts

Files are in `Midfall/Proofs/Coverage/Sections/`; lines count documentation.

| Part | Theorems | Files | Lines |
|---|---|---|---|
| the bounds at the cuts and their lemmas | `cutS`, `persD_write` | `Cuts`, `Slots`, `Common` | 490 |
| triples with a second bound for `leave`; the rules for statements and calls | | `Leave`, `Rules`, `Steps`, `HelperTable` | 970 |
| the composition | `main_accepted`, `main_sites`, `assemble_ok` | `Main` | 350 |
| guard, `r` and `success`, return | `guard_ok`, `rs_ok`, `fin_ok` | `Small` | 80 |
| the key's check and load | `key_ok`, `KeyFacts.of_plan` | `Key` | 310 |
| the accumulator's early check | `acc_ok`, `AccFacts.of_plan` | `Acc`, `Acc/` | 1,340 |
| the transcript, all phases | `tr_ok`, `TrFacts.of_plan` | `Transcript`, `Transcript/` | 1,850 |
| the Lagrange section | `lag_ok`, `LagFacts.of_plan` | `BatchInvert`, `LagrangeParts`, `Lagrange` | 900 |
| the quotient block, with the interpreter | `quot_ok`, `QuotFacts.of_plan` | `Quotient`, `Quotient/`, `../Blocks/Quotient/` | 10,930 |
| the quotient block, direct; it uses the native bodies of `Quotient/` | `direct_accepted` | `Direct/` | 3,730 |
| the linearization (**the smallest complete example**) | `lin_ok` | `Lin` | 262 |
| the multi-open | `open_ok`, `OpenFacts.of_plan` | `Opening`, `Opening/` | 3,500 |
| the pairings | `pair_ok`, `PairFacts.of_plan` | `PairingParts`, `Pairing` | 560 |
| every precompile call is numbered | `sitesOk_build` | `Sites`, `Quiet`, `QuietQuotient`, `OfBuild` | 940 |
| sizes: memory ends below `2^32` | `BuildOf.sized` | `Facts`, `Counts`, `QuotientSize` | 1,050 |
| the tests of the records (§4) | `BuildOf.records` | `Records` | 150 |
| the text can be read back | `Text.textOk_build` | `../Text/` | 5,440 |
| C1 before the quotient | `plan_ok`, `openingSets_ok`, `pointSets_spec` | `PlanOk`, `PointSets`; `../../Planned`, `../../Grouping/` | 2,620 |
| C1 for the quotient: both compilations succeed, and the second has the sizes of the first | `build_of_plan`, `compiled_total`, `directPlan_total` | `QuotientPlan`, `QuotientPlan/` | 4,790 |

## 4. The tests of `assemble`, one by one

| Test | Status |
|---|---|
| a region ends above `2^32` | proved for every built plan of a supported key (`table_small`, `BuildOf.sized`) |
| a region meets solc's window | proved for every plan (`table_window`) |
| first block is one guard, no call, accepted | proved for every plan (`head_ok`) |
| layout guard first (raised) | proved for every plan (`startsWithLayoutGuard_parts`) |
| calls numbered in order | proved for every successful `Plan.build` (`main_sites`, `sitesOk_build`) |
| the check of the main block | proved for every built plan of a supported key (`main_accepted`, `sectionsOk_plan`) |
| layout modes agree; shell values fit; no trace, no gas | proved for every built plan (`BuildOf.modes`, `shell_ok`, `no_trace`) |
| `KeyPlan.of` | proved for every built plan (`BuildOf.key_again`): the plan made the key contract with the same test |
| `MainMap.ok` | proved for the plan of either quotient (`QuotientOf.map_ok`), from `mainMap_ok`: it needs `2 ≤ quotientStateWords`, and the gates' slots inside the stack region |
| `OpeningSchedule.wf` | proved for every plan that `Plan.of` returns (`Checked.opening_wf`, `Midfall/Proofs/Grouping/Opening.lean`) |
| `AbiOk`, `numInstanceC` | proved for every built plan of a supported key (`BuildOf.abi`, `numInstanceC`) |
| `textOk` (it replaces `namesAgree`): every name, number format and comment of the text can be read back | proved for every built plan (`Text.textOk_build`); `gen_printedText` rests on it, so it stays in `gen` |

## 5. The quotient, compiled twice

The program of the quotient contains the addresses of the evaluations, and the evaluations stand
after the program in memory. So the planner compiles once with a program of size 0, to learn the size,
and once more with the real addresses (`Plan.compiled`). `compiled_total` proves that both succeed: all
addresses of the second compilation are those of the first plus one number, the compiler gives the same
program with moved addresses (`quotientProgram_up`), and moved addresses have the same length as long
as they stay below `0x10000`. That is the field `range` of `QuotientOk`.

The direct quotient has no such problem: its program has no addresses in it. The planner still places
the words twice, because the sizes of the areas come from the program (`Plan.completeDirect`). The two
programs are equal, and so are the sizes (`directOf`).

## 6. The class `Supported`, condition by condition

`midfall-corpus --supported corpus/pin-outputs` computes every condition on the 25 recorded circuits
and compares with what the generator does: they agree on all; 23 are inside; `ethereum-signature` is
outside (`counts`), and `public-words--acc-point-and-scalar-fixed-tail` is outside
(`accNoTail`). On the 53 keys of `corpus/generated/keys` they agree too: 43 are inside; 10 are
outside, by `counts` (6), `pointSetsFixed` (1) and `compiler` (3: a gate polynomial in the program
without a simple selector). The class has 24 conditions; 23 are about the key alone, and one,
`compiler`, runs the generator's compiler (PLAN §3 decision 123).

| Conjunct | In plain words | Needed by | Largest in corpus | Deployed | To drop it |
|---|---|---|---|---|---|
| `accNoTail` | the accumulator ends the public inputs | `PlanError.accumulatorTail`; the check cannot follow a slot that depends on data | 0 of 23 have a tail | no tail | a check rule for data-dependent slots (decision 81) |
| `opening` | no polynomial is opened twice at one rotation; at most 28 rotations (`rotationRoom`); at most 65 polynomials with the same set of rotations (`setPolysRoom`); the different sets have at most 56 members together (`setEvalsRoom`); there are at most 8 different sets (`pointSetRegions`) | the refusals `duplicateQuery` and `window`; the 8: `MainMap.table` names eight tables, `assemble_ok` `hsets` | 4 rotations, 43 polynomials, 11 members, 5 sets | the same | the 8: generate the table names from the number of sets |
| `rotations` | two rotations of the opening queries that are equal modulo the number of rows are the same rotation | `PlanError.rotationsMeet` | holds | holds | a refusal added in Lean: name evaluations by point |
| `adviceOpened` | every advice column is queried, at some rotation | `PlanError.uncoveredPoint` | holds | holds | check the points of the proof on their own |
| `permutation` | every column in the permutation argument is read in the current row | `PlanError.permutationQuery`; the Rust verifier panics without it | holds | holds | nothing: such a key has no valid proof |
| `lagrange` | the public inputs (counted as one if there are none) and the blinding factors are at most 173 together | `PlanError.lagrangeTable`: the Lagrange table must end before the window word 201 of `data` | 48 words of 175 | 19 public inputs, about 30 words | move the table, or size the window from the plan |
| `firstRun` | at most 67 public inputs, or one advice phase, or a challenge right after the first phase | what the transcript absorbs before its first challenge must fit its buffer (`FirstRunFits`; finding F38) | 37 public inputs | 19 public inputs | size the buffer by the whole first run (another text than Rust's for such keys) |
| `size` | the counts of the key add up to at most `2^15`: columns, queries, challenges, gate polynomials, permutation columns, lookups and their inputs, trash arguments, and the degree | memory ends below `2^32` (`Layout.bounded`, `Sized.top`); the calldata is shorter than `2^64` | 186; memory ends at 54240 | 171; 54240 | nothing: a layout needs a bound |
| `gateReads` | if there is a gate polynomial, one of them reads an advice cell | bounds the quotient's program: it is before the evaluations, whose addresses have two bytes (`program_le`, for the interpreter) | holds; 2 of 23 have no gate polynomial | holds | a bound on the length of the program by the size of the gates |
| `quotient` (`QuotientReadable`, `Spec/Quotient.lean`) | every polynomial of the quotient (gates, lookups, trash arguments) has no virtual selector and reads only the key's own queries and challenges; each gate's first simple selector is in a column that holds one; for the interpreter, there are at most 256 simple selectors | `quotientSupported_of` (`Sections/QuotientInput.lean`) with `compiler`; `compile_total` | holds; at most 22 selectors of 256, 58 identities of 65536 | holds | nothing for the readable part |
| `compiler` (**runs the generator**, `Gen/Plan/Compiler.lean`) | at the addresses of the first plan: for the interpreter, the gate polynomials in its program (those after the first four that the gas heuristic does not make native) have a simple selector, use proved instructions only and have at most 256 constants together; each one after the first four compiles alone; the lines of those printed as Yul read bound names; and every address plus the program's growth is below `0x10000`; for the direct quotient, the table and vectors fit in `2^16` words | the generator's own tests, on the same polynomials: conditions 6 to 8 of `compilable` (in the field `compiles`) and the fields `emits`, `names`, `range` of `QuotientOk`, and `room` of `DirectOk`; they depend on the planner's addresses, on the sharing of subexpressions (F20) and on the gas heuristic, whose choice the second plan repeats (`quotientProgram_up`) | holds; at most 178 constants of 256 in a program; three circuits have gate polynomials without a simple selector, all among the first four; the highest gate address is 35680 of 65535 (Rust prints a contract above that too, with addresses of four bytes) | holds | prove the refused instructions (`fold_main` among them), and a bound on the program's growth from the size of the gates (PLAN §3 decision 123) |
| `keyShape`, `challengePhase`, `degree`, `lookups`, `blinding`, `counts`, `pointSetsFixed` | the key is well formed | the refusals of the same names | `counts` fails for `ethereum-signature`; the others hold | all hold | each has its own reason in `Supported.lean`: some are refusals of the Rust generator; `counts` refuses keys on which the Rust *verifier* panics (Rust still prints their contract); `pointSetsFixed` is not Rust's |
| `domain` | `ω` has order `2^k`, `ω⁻¹` is its inverse, the barycentric weight is `1 / 2^k` | `PlanError.domain` | holds | holds | nothing: true of every key that Rust makes |

The deployed column was first inferred, from the constants of the deployed contract (`THETA_MPTR`,
`X_N_MPTR`, `Q_EVAL_CPTR_MPTR`, `TRACE_U256_MPTR = 0xd3e0`). Since PLAN §3 decision 97 the same test
runs on the deployed key: it is inside the class, `gen` accepts it, and its sizes are those of the
table (171; 54240; a Lagrange table of 30 words).

**Plain conditions against the planner's tests.** `Midfall/Spec/Supported.lean` defines the conditions on the opening argument, on the permutation columns and on the size, in terms
of the key's queries and counts.

* `rotations` and `permutation` are equivalent to the planner's tests (`rotationsDiffer_iff`,
  `permQueried_iff`).
* `opening` with `adviceOpened` implies the planner's tests (`openingSets_ok`), which is what
  coverage needs. It is stronger in one place: the planner does not test that there are at most 8
  sets. For the rest the converse is not proved; the class and `gen` agree on the corpus.
* `size` and `gateReads` have no test in the planner: a key that fails them may still be accepted.
  The first form of `gateReads`, "some gate reads an advice cell", was too strong: the class
  disagreed with `gen` on `shape-4` and `shape-6`, whose only gate moved to a trash argument.

* `quotient` and `compiler` are made of the planner's own tests, field by field; those of
  `compiler` are asked of the same polynomials as the planner asks them. That each is needed is
  known by reading, not by proof. `compilable`, the compiler's condition alone, is not enough
  (`compilable_not_enough`). The first form asked a simple selector and proved instructions of
  every gate polynomial after the first four, also of those that the gas heuristic makes native:
  the class disagreed with `gen` on three generated keys, `gen-044` and `gen-064` (a native
  polynomial without a selector) and `gen-065` (a native polynomial with the refused instruction
  `push_mem_token`, for a word named by a symbol).

## 7. Limits

* The conditions are sufficient, not necessary.
* The deployed Nightfall key is inside the class, but that test needs a copy of the key, which is not
  in the repository. The CI skips it.
* The Lagrange table shares the region `data` with the window after it, so the check of the code would
  not see an overlap. The planner's test (`PlanError.lagrangeTable`) and the condition `lagrange` are
  what prevents it.
