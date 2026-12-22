# `Midfall/Proofs/Algebra`: the generated code accepts what the Rust verifier accepts

The result is `gen_algebra : Statements.Algebra Midfall.gen`, in `Main.lean`: outside three excluded
events, the meaning of the generated code accepts a call exactly when the Rust verifier (the
Reference) accepts its calldata. `docs/STAGES.md` describes the proof; this file says where things
are.

## Files

| File or folder | Contents |
| --- | --- |
| **`Main.lean`** | **`gen_algebra`**: joins the theorems of `Stages/` for a successful run of the generator |
| `Rules.lean` | `forIter_inv`, `forIter_exact`, variable lists in normal form, scope exits of the meaning; sequencing (`semL_append_next`, …), unrolled blocks (`semL_rangeMap`, `semL_rangeFlat`), the cursor-loop meaning rule `forCursor_sem` |
| `Local.lean` | Rules for straight-line code whose variables hold words of field elements, with families of names (`dx_0`, `dx_1`, …) of any length |
| `Word/ModR.lean` | Words as numbers modulo `r`: `mulmod_r`, `addmod_r`, the running product `powW` and its truncation `powE` |
| `Word/Modexp.lean` | `scalar_inv` computes the field inverse with honest precompiles (`si_inv_link`); the printed modulus is the specification's (`frMod_eq_r`) |
| `Field/Word.lean` | `wd a`, the word of a field element, and the printed arithmetic on such words (`wd_mul`, `wd_add`, `wd_sub`, `si_field`) |
| `Field/Interpolation.lean` | The Reference's interpolation is Lagrange's (`interp_eval`), and its batched inversion inverts (`batchInvert_eq`) |
| `Field/SetValue.lean` | The term of one point set of `f(x3)`: the contract's formula and the Reference's agree |
| `Meaning/Transcript.lean` | The transcript family's meanings: the advice loop for every count (`advLoopP_sem`), the squeeze call site (`sq_sem`) |
| `Meaning/Opening.lean` | The opening family's meanings: the `x4` block (`x4_sem`, as numbers `vFin_toNat`), the `scalar_inv` call site (`si_sem`) |
| `Meaning/FEval.lean`, `FEvalSet.lean` | The block of `f(x3)` computes the Reference's `fEval` (`fEval_sem`), and rejects where it fails |
| `Meaning/Quotient/Ma7Sem.lean` | The meaning of a counted loop (`cloop_sem`); `modarith7` computes the reference sum `ma7Val` (`ma7_sem`) |
| `Meaning/Quotient/RecordsSem.lean` | The arms with one loop over records: the sum of seven terms (`lin7_sem`), a run of products (`run_sem`, `runAcc`) |
| `Meaning/Quotient/Run.lean` | The reference interpreter `Qvm.run`; the interpreter's loop and block mean its run, for every well-formed program (`loop_sem`, `block_sem`) |
| `Schedule/` | What the Rust verifier reads from a proof is a list of points and scalars that the key fixes: a small logic for reads (`Reads`), the walk through the verifier (`Walk`, `Queries`, `PointSets`, `Opening`), the three facts used later (`Facts`), the comparison with a calldata layout (`Layout`), why the codec law for compressed points is needed (`Codec`), and that calls in the excluded events A1 and A3 are not accepted by Rust (`Replay`) |
| `Stages/` | The proof of the bridge, section by section; the next table |

`Stages/` has a typed program between the contract and the Reference. The names W and V are the
groups of `docs/STAGES.md`, §6: W compares the code with the typed program, V the typed program with
the Reference.

| In `Stages/` | Contents |
| --- | --- |
| `Parts.lean` | The six parts that give `Statements.Algebra` (`AlgebraParts`, `algebra_of_parts`); part 1 in two halves (`GoodPath`, `Garbage`) |
| `Refine.lean`, `Scope.lean` | What it means that a section of the code computes a typed stage (`Refines`), and how such statements compose; the same inside braces (`RefinesIn`) |
| `Chain.lean` | The typed values, the record of the stages, and their composition (`StageFns.tacc_iff`) |
| `Compare.lean`, `Split.lean` | What part 2 needs of the typed program (`Agrees`), and the same stage by stage (`StageAgrees`) |
| `Early.lean`, `EarlyRel.lean`, `EarlyCode.lean` | The accumulator's check and the Lagrange block: the typed stages, the words they read and leave, the code; the assembled contract cut into its sections (`Assembled`, `main_code`) |
| `Entry/` | WE: an encoded calldata reaches the first section with the key in memory (`Main`), and what an accepted key satisfies (`Checks`). V2: `Lagrange`. V3: `Accumulator`, `Names` |
| `Accumulator/` | W1: the accumulator's check computes `accT` (`Refines`) |
| `Transcript.lean`, `TranscriptRel.lean`, `TranscriptCode.lean`, `Transcript/` | W2: the typed transcript, its relations and code, and that the code computes it (`Transcript/Section`) |
| `TranscriptStep.lean`, `TranscriptV*.lean` | V1: the first half of the Rust verifier reads and computes the same (`TranscriptV`) |
| `Lagrange/` | W3: the Lagrange block computes `lagrangeT` (`Refines`), with the proof of `batch_invert` |
| `Quotient.lean`, `QuotientRel.lean`, `QuotientPlan.lean`, `QuotientFamilies.lean`, `QuotientEval.lean`, `QuotientGates.lean`, `Quotient/` | W4: the typed quotient stage and that the block computes it (`Quotient/Block`): the gates, the permutation (`Perm*`), the lookups (`Lookup*`), the trash arguments |
| `QuotientCommon.lean`, `QuotientAdds.lean`, `QuotientSum.lean`, `Quotient/{Families,Weighted,DirectPlan}.lean` | What the two quotients share: the plan's facts that neither option changes (`QCommon`), and the sum of a list of identities, folded by `y` step by step (`.horner`) or by a table of powers (`.weighted m`); a body adds its identities in both (`families_fold`) |
| `Direct/` | W4 for the direct quotient (`direct_refines`, in `Block`): the printed expressions have the values of the trees (`Tree`), the helper functions (`Helpers`), one function for each equation (`Identity`), the parts of the section (`Prepare`, `Sums`, `Gates`, `Families`, `Section`), the planner's record (`Linked`), and what the section writes when the proof is not well formed (`Writes`) |
| `QuotientQueries.lean`, `QuotientV/` | V4, V5: the Rust linearization has the same values and queries (`QuotientV/Linearize`) |
| `Linearization.lean` | W5, the shortest section: statement and proof in one file |
| `Opening.lean`, `OpeningRel.lean`, `Opening/` | W6: the typed multi-open argument and that the code computes it (`Opening/Section`). W7 and WV, the batching with the accumulator and the final check: `Opening/Pair*`, without `PairInputs` and `PairStable`, which belong to W6. The precompile calls on typed points: `Opening/Calls*` |
| `OpeningRef.lean`, `OpeningGroups.lean`, `OpeningMsm.lean`, `OpeningRef/` | V6: Rust's `multi_prepare` groups the queries as the plan does and gives the same two points |
| `Garbage.lean`, `GarbageCode.lean`, `Garbage/` | W0: an accepted calldata is an encoding (`Garbage/Accepted`) |
| `Glue/` | From the generator's success to the plan (`OfGen`) and to every hypothesis of the groups (`Facts`); the meaning of the quotient for both options (`Quotient`: `QuotientOf.refines`); the sections joined to the good path (`Chain`, `ChainFrames`, `ChainGood`, `ChainGen`); the comparison joined (`Agrees`) |

## Reading order

Lean checks the proofs. What a reader must judge is whether the statement says the right thing: that
is `Midfall/Statements.lean` with the files it names (`Midfall/Spec/`, `Midfall/Reference/`), not
this folder. To see why `gen_algebra` holds, read:

1. `docs/STAGES.md`, §1 to §4.
2. `Main.lean`: the last steps. Every hypothesis of a group's theorem is met here or in
   `Stages/Glue/`.
3. `Stages/Parts.lean`: how the six parts give the theorem, and where each excluded event goes.
4. `Stages/Refine.lean`, then `Stages/Linearization.lean` as the example, then `Stages/Chain.lean`.
5. `Stages/Compare.lean` and `Stages/Split.lean`: the comparison with the Reference.
6. The typed stages: the definitions `accT` and `lagrangeT` in `Stages/Early.lean`, `transcriptT` in
   `Stages/Transcript.lean`, `quotientT` in `Stages/Quotient.lean`, `openingT` in
   `Stages/Opening.lean`.
7. The main theorem of a group, in the file that the table above names, from the statement down.

For the proof techniques: `Rules.lean`, `Word/ModR.lean`, `Meaning/`, `Local.lean`.

## Imports

`Rules.lean`, `Local.lean`, `Word/`, `Field/` and `Meaning/` import `Midfall/Ir`, the Reference and,
for the interpreter, `Midfall/Proofs/Quotient.lean`; `Word/Modexp.lean` also imports `Midfall/Spec`
and the byte lemmas of `Midfall/Proofs/Yul/Bytes.lean`. `Schedule/` imports
`Midfall/Spec/Exclusions.lean` and `Midfall/Gen/Plan/Schedule.lean`. `Stages/` imports all of these,
the quotient compiler's proof (`Midfall/Proofs/Quotient/`), and the shared files of `Midfall/Proofs/`
(`Planned`, `Grouping/`, `Addresses`, `Payload`, `Domain`, `Code`, `Lists`), which say what the
planner's success gives. In three files it imports facts that other parts of the proof have about a
successful run of the generator: `Glue/OfGen` and `Glue/Facts` from
`Midfall/Proofs/Coverage/Sections/`, `Glue/OfGen` and `Garbage/Look` from
`Midfall/Proofs/Lowering/`.
