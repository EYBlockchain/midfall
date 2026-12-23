# `Midfall/Proofs`: proofs about the annotated code type

| Directory / file | Contents |
| --- | --- |
| **`Main.lean`** | **The headline theorems about `Midfall.gen`**: `gen_lowering`, `gen_failureMonotone`, `gen_guardFailsClosed`, `gen_memorySafe`, `gen_memorySafeDespiteFailures`; and what is reduced to `Algebra`, which is proved in `Algebra/Main.lean` |
| `Yul/` | Facts about the vendored Yul semantics: words and bytes, big-step run rules, the two worlds of precompile calls, memory and the invariant on meaningful slots |
| `Lowering/` | Soundness of the check: the printed Yul does what the meaning says (`sound`), in the ordinary and the may-fail world, and failure monotonicity |
| `Coverage/` | Acceptance for every parameter value: the check is monotone (`check_mono`), lower-bound triples and the loop rules, sequencing, the frame lemmas (names; `clean`), larger helper tables; the block families' triples (`Blocks/`) |
| `Algebra/` | **The generated code accepts what the Rust verifier accepts**, `gen_algebra` (`Algebra/Main.lean`). Rules for the meaning of loops and unrolled blocks for every count; words as numbers modulo `r` and as field elements; the block families' meanings (`Meaning/`); what the Rust verifier reads from a proof (`Schedule/`); the proof section by section through a typed program (`Stages/`, described in `docs/STAGES.md`) |
| `Text/` | The printed tree erases to the code's Yul (`toAstL_toCstL`), for helper definitions (`PFn.toAst_toCst`) and for a whole main block (`isBlockOf_of_trees`); the printed text, read by the trusted reader of `Midfall/Spec/Text.lean`, has the tokens of the trees (`gen_printedText`) |
| `Planned.lean` | **What the planner's success says** about the key and the plan, in one structure (`Checked`, `checked_of_plan`); the names of the commitments |
| `Grouping/` | **The point sets of the opening**: what the verifier's grouping of queries returns (`Firsts`, `Pass1`, `Passes`, `Result`), that it is the same at every challenge (`Rename`), and that the plan's sets are these groups (`Model`, `Sets`, `Opening`) |
| `Addresses.lean`, `Payload.lean` | The addresses of a plan's memory map, and the bytes of the key contract |
| `Domain.lean`, `Lists.lean`, `Code.lean` | The evaluation domain and its rotations; sorting, lists and chains of tests; lists of printed statements |
| `Quotient.lean` | Facts about the quotient interpreter that both `Coverage` and `Algebra` use: arithmetic on small numbers in words, the payload's length, where the parts of a `modarith7` stand in its bytes |
| `Quotient/` | **The quotient compiler is correct**: the program computes the Reference verifier's identities (`Correct.lean`), passes the interpreter's test (`Wf.lean`), and exists for every compilable circuit (`Total.lean`). The other files, in the order of `Midfall.lean`, are the passes; `Machine.lean` has the abstract machine that all of them are stated on. `Names`, `Values`, `Fusion`, `Lines`: the gates computed as Yul (`gateIdent_sem`). `Chunks`: how the inputs of a lookup are cut. `Direct/`: the direct quotient's compiler: sums are recognised with the same value (`Recognize`), its program names every constant once (`Program`), what a program uses has a place (`Uses`, `Offset`) |
| `Witness/` | **The hypotheses of the main theorem can hold together** (`hypotheses_hold`), for every supported input whose points are points. The groups are the real points of BLS12-381: the byte model of the precompiles computes mathlib's group law (`Law.lean`). The pairing is not the real one |
| `QuotientPart.lean`, `MainParts.lean` | **The quotient of a contract, for both options** (`QuotientOf`): with the interpreter, or as one function for each equation. `Coverage`, `Text` and `Algebra` take this one hypothesis, and what each option must give is one theorem with two cases (`QuotientOf.accepted`, `.text`, `.refines`, …). `MainParts`: the parts of a main block, with the quotient as one of them |
| `Checks.lean` | `#print axioms` of the named theorems |

Reading order: `Yul`, `Lowering`, `Coverage`, `Algebra`, `Text`. `Coverage` and `Algebra` are two
separate arguments. What both need is in the shared files of the table, below them: facts about the
plan and the key that do not speak of the check or of the meaning. `Coverage/` imports nothing from
`Algebra/`; two files of `Algebra/Stages/` (`Glue/OfGen`, `Glue/Facts`) use what
`Coverage/Sections/` says about a successful run of the generator.
