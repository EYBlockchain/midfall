# The algebra bridge in stages

This document describes how `Statements.Algebra Midfall.gen` is proved. The theorem is `gen_algebra`
(`Midfall/Proofs/Algebra/Main.lean`); it uses Lean's three standard axioms and nothing else. The
proof is in `Midfall/Proofs/Algebra/Stages/`, and file names without a folder are relative to that
folder. It replaces the design in docs/SKELETON.md, §3.4 to §3.6.

## 1. The chain

`Statements.Algebra gen` says: outside three excluded events, the meaning of the generated main
block accepts a call exactly when the Rust verifier (the Reference) accepts its calldata.

The proof puts a third program between the two. The **typed program** computes with field elements
and points of the group instead of words. It follows the generator's plan (`Gen.Plan`), section by
section, and not the Rust code: Rust has no function from the messages to the challenges, and its
way to fail (panics, errors) is not the contract's. The proof then has two parts, those of SPEC §10:

* **Part 1**: the contract accepts a calldata exactly when it is the encoding of public inputs and
  proof messages on which the typed program accepts.
* **Part 2**: on such inputs the typed program accepts exactly when the Reference does, outside the
  excluded events.

```
gen_algebra : Statements.Algebra gen                                         Main.lean
  ⇐ algebra_of_parts                                                         Parts.lean
     the read schedule: SchedRead, SchedWire, SchedPrefix                    ../Schedule/Facts.lean
     Part1 ⇐ part1_of_halves                                                 Parts.lean
       GoodPath ⇐ goodPath_of_sections                                       Glue/ChainGood.lean
         the entry (WE), seven sections (W1 to W7), the verdict (WV)
       Garbage (W0)
     Part2Sound, Part2Complete ⇐ part2Sound_of_agrees, part2Complete_…       Compare.lean
       Agrees.main_sound, main_complete ⇐ StageAgrees (V1, V2, V4, V5, V6)   Split.lean
       Agrees.acc_none, acc_some, acc_check (V3)
```

WE, W0 to W7, WV and V1 to V6 are the groups of theorems; §6 says where each one is. The typed
program is a chain of stages, one for each section of the main block (`MainPlan.parts`), in the
contract's order. A stage may have no value (`none`): then the section rejects.

| # | Section of the code | Typed stage | It has no value when |
|---|---|---|---|
| E | head, guard, key load | (no value; gives the relation at the entry) | — |
| 1 | the accumulator's check, before the transcript | `accT` | a limb is out of range, or a point is refused |
| 2 | `transcriptPC` | `transcriptT` | never, on messages of the scheduled kinds |
| 3 | `lagrangePC` | `lagrangeT` | `x^n = 1` |
| 4 | `quotientBlockPC`, or `sectionPC` of the direct quotient | `quotientT` | never |
| 5 | `linearizationPC` | `linStage` | never |
| 6 | `openingPC` with `fEvalBodyPC` | `openingT` | an inversion of `f_eval` gets 0 |
| 7 | `finalPairingPC` up to the test of `success` | `batchT` | never |
| V | `ec_pairing`, `finalPC` | `checkT`, a proposition | — |

`StageFns` (`Chain.lean`) is the record of stages 1 to 6, `stagesOf` (`Glue/Chain.lean`) is this
record for a plan, and `Program.Tacc` (`Compare.lean`) is the typed verdict. The typed states
between the sections are `St0` to `St7`: each is the one before with one more component, so a
relation about an early state still has its meaning later. The batching with the accumulator is a
stage of its own, so that the exclusion A3 enters in one place (§4).

## 2. The form of a statement about the code (W)

```lean
def Refines (W : Slot → Prop) (Sin : α → Store → Prop) (Sout : β → Store → Prop)
    (f : α → Option β) (m : Meaning) : Prop :=
  ∀ a V σ, Flags V → Sin a σ →
    match f a with
    | some b => ∃ V' σ', m V σ = .next V' σ' ∧ Flags V' ∧ Sout b σ' ∧ ∀ k, ¬ W k → σ' k = σ k
    | none => m V σ = .reject
```

In words (`Refine.lean`): start the code with meaning `m` in a store that represents the typed input
`a`. If the stage `f` has the value `b` on `a`, the code ends normally, in a store that represents
`b`, and it has changed no slot outside `W`. If `f` has no value, the code rejects.

* `Flags V` says `success = 1` and that `r` is the modulus. On an encoding it holds at every cut.
* `Sin` and `Sout` are **representation relations**: which typed value is in which word of the
  store. A word is given by the name of its region and an index computed from the plan, never by a
  number. The calldata is not in the store, so a relation that needs it takes the environment.
* `W` is the **frame**. `Stable W R` says that the relation `R` looks at no slot of `W`, and
  `Refines.step` (`Glue/Chain.lean`) carries such an `R` across the section.
* `RefinesIn` (`Scope.lean`) is the same with "the variables are unchanged"; a section printed as a
  Yul block proves this form. `RefinesVerdict` is the form of the last piece: it returns the word 1
  if the check holds, and rejects if not.
* The rules are `comp`, `step`, `mono` and `verdict`. The shortest complete example is
  `Linearization.lean`.

| Relations | File |
|---|---|
| the key, the public inputs, the accumulator, the Lagrange values: `RepEntry`, `RepKey`, `InstCd`, `RepAcc`, `RepLagr` | `EarlyRel.lean` |
| before and after the transcript: `RepIn`, `RepReads` | `TranscriptRel.lean` |
| before and after the quotient block: `QuotIn`, `RepQuot` | `QuotientRel.lean` |
| inside and after the opening: `RepOpenIn`, `RepRots`, `RepX1`, `RepSetEvals`, `RepFEval`, `RepFinal`, `RepPair` | `OpeningRel.lean` |
| the relations at the cuts of the chain, structures with a field for each of these facts: `R1` to `R7`, `RepLin` | `Glue/Chain.lean` |

After the transcript, the sections read the proof from the memory that the transcript wrote; only
the evaluations at `x3` are read from the calldata again. The main block names its regions as
`MainMap.table` does (`vk`, `data`, …). Some theorems in `Midfall/Proofs/Algebra/Meaning/` are about
one block alone, with other region names (`adv`, `fEval`, …); where a stage needs one, its folder
has it for the main block's regions (`x4_sem_at` in `Opening/MsmValue.lean`).

## 3. Two kinds of calldata

**The good path** (`GoodPath`). The calldata is the encoding of `ni` public inputs and of messages
of the kinds that the schedule of the key asks for. Then every point is an element of the group,
every multiplication and addition succeeds, and `success` is 1 at every cut. A section rejects only
where its typed stage has no value. The statements W1 to W7 and WV are about this case.

The entry fact (WE, theorem `entry`) starts the chain: on an encoding the function is selected, the
checks before the sections pass in both memory layouts, and the region `vk` holds the typed key.

**Garbage** (`Garbage`, W0, theorem `garbage`). If the contract accepts a calldata, the calldata is
such an encoding. Here nothing is typed yet, so the proof reads one accepting run forward:

1. The lengths and the head words, from the checks before the sections (`accepted_shape`).
2. Every scalar is below `r`, from the transcript section, which rejects others
   (`transcript_words`). The same theorem says that the bytes of each point were copied to its slot.
3. Every point is a point of the group. The contract does not test this itself: the precompile does,
   for every pair that it gets, also when the scalar is 0 (`msm_points`). So it is enough that each
   point is an input of a call that answered. No code overwrites a point before that (`mid_slots`).
4. The calls did answer: `success` is 1 at the last test, and nothing sets it back to 1
   (`batch_truthy`, `verdict_truthy`).

| Kind of point (`ProofPoint`) | The call that takes it | Why no point is left out |
|---|---|---|
| `.com` (advice, lookups, permutation, trash), `.limb` | the last multiplication (`finalMsm_takes`) | the planner refuses a key where one is not taken (`PlanError.uncoveredPoint`) |
| `.fCom` | the last multiplication, its last pair | by construction |
| `.pi` | the multiplication by `x3` (`pairingInputs_takes`) | by construction |

The opening section postpones its failures to the last test of `success`. So no statement says that
an invalid point is rejected early; that an accepted run had none is what garbage says.

## 4. The form of a comparison statement (V)

There are no words here. `StageAgrees` (`Split.lean`) has eight fields that compare one stage each
with the step of the Rust run that computes the same. Two relations connect them: `FirstHalf`
(`Transcript.lean`), after the part of the run that reads the trace and the evaluations: same
challenges, same values, same state of the transcript; and `QueriesMatch` (`Opening.lean`), after
the linearization: the opening queries are those that the plan predicts, with the typed values.

| Fields | Group | Exclusion |
|---|---|---|
| `transcript_total`, `run_ok`, `mirror` | V1 | none |
| `lagrange_none`: no value exactly if `x^n = 1` | V2 | **A2 enters only here** |
| `linearize_ok` | V4, V5 | none |
| `linearize_err`: the only failure is a panic (in the port, the one at `logup.rs:460`; which inputs cause it, `linearize_panics_iff`) | V4, V5 | **A1 enters only here** |
| `opening_sound`, `opening_complete` | V6 | none |
| `acc_none`, `acc_some`, `acc_check` (fields of `Agrees`) | V3 | none |

The last comparison is between the contract's one batched pairing check and Rust's two checks. It is
in the proof of `part2Sound_of_agrees` (`Compare.lean`); **A3 enters only there**.

Where the two programs fail:
* **`x` is in the domain** (`x^n = 1`). The contract inverts 0, runs to the end of the Lagrange
  block with `success = 0` and rejects there. Rust goes on. This is A2.
* **A lookup denominator is 0.** The contract has no inversion there, because its identities are
  multiplied out, so it goes on. Rust panics. This is A1.
* **`x3` is an opening point, or two points of a set are equal.** The contract's `scalar_inv`
  rejects; Rust panics or fails in `construct_intermediate_sets`. Both reject: no exclusion.
* **`x = 0`.** Every rotation gives the point 0. The Lagrange block goes on. If a polynomial is
  opened at two rotations, both sides fail as in the case before. The list of messages does not
  depend on `x`: the planner refuses keys where the number of point sets does (`.pointSetsFixed`).

## 5. Facts about the plan

The theorems of the groups have hypotheses about the plan. None is an assumption of `gen_algebra`:
all follow from the generator's success. Each comes from a check that the planner makes
(`PlanError`, `Midfall/Gen/Plan/Protocol.lean`) or from the assembled memory layout.

| Fact | Check | Theorem | Used by |
|---|---|---|---|
| `ω^(2^k) = 1`, `ω · ω⁻¹ = 1`; the barycentric weight is `1 / 2^k` | `.domain` | `domain_of_plan`, `weight_of_plan` | W3, V2, V4 |
| the Lagrange table fits: public inputs (at least 1) and blinding factors are at most 173 together | `.lagrangeTable` | `lagrFits_of_plan` | the frame of W3, W0 |
| every permutation column is queried in the current row | `.permutationQuery` | `permQueried_of_plan` | W4, V4 |
| the accumulator's encoding fits the public inputs and the key | `.accumulator` | `checked_of_plan` | W1, V3 |
| the accumulator has no scalar for a fixed base | `.accumulatorTail` | `Generated.tail` | W1 |
| contract and verifier read the same kinds of messages in the same order | `.countsAgree` and others | `planKinds_eq_schedule` | WE, V1, the composition |
| the number of point sets does not depend on `x` | `.pointSetsFixed` | `pointSetsFixed_of_plan` | the read schedule, V1, V6 |
| the shape of the opening: no empty set, tables inside their windows, every opened value is in the proof or the key | `.window`, `.keyShape` and others | `openShape_of_plan` | W6 |
| the key's lists have the right lengths; Rust's reading of the proof cannot fail | `.keyShape`, `.degree`, `.lookupChunks`, `.challengePhase`, `.duplicateQuery` | `traceKey_of` | V1, V4, V5 |
| the interpreter's program is well-formed | `.keyShape` ("no commitment") and the layout | `wf_of_plan` | W4 |
| no address or calldata position overflows; the helper functions are in the contract's table | the assembled layout | `runFacts` | all W |
| the key has the plan's number of commitments; its two G2 points have 256 bytes | `.keyShape`, `.countsAgree` | `Generated.typedFacts` | the composition, WV |

`RunFacts` (the plan and the contract) and `TypedFacts` (the typed key), in `Glue/Facts.lean`,
collect these facts, one field each, with the theorem that needs it. `Assembled` (`EarlyCode.lean`)
says that the artifacts are the assembly of the plan, and `assembled_of_gen` (`Glue/OfGen.lean`)
gets it from `gen H I = .ok A`.

## 6. The groups and their folders

Lines are those of the files, with comments and blank lines, on 2026-12-22. The programs in the last
column are in `test/corpus/`. They evaluate the statements on recorded circuits. They are compiled
into one program, `midfall-stages <test> <arguments>` (`test/corpus/StagesMain.lean`), and
`tools/gates.py` runs all seven (PLAN §3, decision 115). Until then they were run by hand, and
`QuotientStage` had stopped compiling when the direct quotient changed two names.

| Group | Main theorem | Files | Lines | Tested by |
|---|---|---|---|---|
| (frame) | `Refines.comp`, `Refines.verdict`, `part2Sound_of_agrees`, `algebra_of_parts` | `Refine`, `Scope`, `Chain`, `Parts`, `Split`, `Compare` | 1,240 | — |
| (shared) | the relations and code of the first sections | `Early`, `EarlyRel`, `EarlyCode` | 770 | — |
| WE entry | `entry` | `Entry/`, without the three files of V2 and V3 | 1,460 | EarlyStage |
| W1 accumulator | `acc_refines` | `Accumulator/` | 2,760 | EarlyStage |
| W2 transcript | `transcript_refines` | `Transcript`, `TranscriptRel`, `TranscriptCode`, `Transcript/` | 4,860 | TranscriptWords |
| W3 Lagrange | `lagrange_refines` | `Lagrange/` | 1,850 | EarlyStage |
| W4 quotient, with the interpreter | `quotient_refines` | `Quotient`, `Quotient{Rel,Plan,Families,Eval,Gates,Common,Adds,Sum}`, `Quotient/` | 9,100 | QuotientStage |
| W4 quotient, direct; it uses the permutation, lookup and trash proofs of the row above | `direct_refines` | `Direct/` | 2,940 | `midfall-direct`, `midfall-accumulator-proofs` |
| W5 linearization | `linearization_refines` | `Linearization` | 180 | QuotientStage (`linChecks`) |
| W6 opening | `opening_refines` | `Opening`, `OpeningRel`, `Opening/`; `OpeningRef/Shape` | 5,080 | StageOpeningCode, StageOpeningTrace |
| W7 batching, WV verdict | `batch_refines`, `verdict_refines` | `Opening/Pair{Alpha,Batch,Call,Store,Verdict}` | 1,030 | StageOpeningCode |
| W0 garbage | `garbage` | `Garbage`, `GarbageCode`, `Garbage/` | 5,090 | EarlyStage |
| V1 transcript | `mirror` | `TranscriptStep`, `TranscriptV*` | 2,690 | TranscriptStage |
| V2 Lagrange | `lagrange_none`, `lagrange_values` | `Entry/Lagrange` | 270 | EarlyStage |
| V3 accumulator | `accT_some`, `accT_check` | `Entry/{Accumulator,Names}` | 590 | EarlyStage |
| V4, V5 linearization, for both | `linearize_ok`, `linearize_err`; `linearize_panics_iff` (what A1 is) | `QuotientQueries`, `QuotientV/` | 2,130 | QuotientStage |
| V6 opening | `opening_sound`, `opening_complete` | `OpeningRef`, `OpeningGroups`, `OpeningMsm`, `OpeningRef/` without `Shape`; it uses `../../Grouping/` | 1,990 | StageOpening |
| (joining) | `goodPath_of_sections`, `goodPath_gen`, `stageAgrees_of`, `runFacts` | `Glue/` | 1,600 | — |

Together: 45,900 lines in 189 files. `Midfall/Proofs/Algebra/README.md` says what each file or
folder has, and in which order to read. What the groups share with the coverage proof is outside
them, in `Midfall/Proofs/` (2,800 lines): what the planner's success says (`Planned`), the point sets
of the opening (`Grouping/`), and `Addresses`, `Payload`, `Domain`, `Code`, `Lists`.

## 7. The composition

`Midfall/Proofs/Algebra/Main.lean` gets the plan and its facts from a successful run of the
generator (`assembled_of_gen`, `Generated.typedFacts`) and gives them to the theorems of the groups.

1. **The sections are joined** (`chain_refines`, `Glue/Chain.lean`). Each section's result must
   survive the sections after it. This is a statement `Stable`, seven in all (`chainFrames`,
   `Glue/ChainFrames.lean`): the sections write other regions, or other words of `data`. Only the
   frame of the Lagrange block needs a fact of the plan, that its table fits in its room. The
   opening writes over the words of the sections before it, so across it only the key and the
   accumulator's two points are kept.
2. **The good path** (`goodPath_gen`, `Glue/ChainGen.lean`): the entry fact, the chain, the verdict.
3. **Garbage** (`garbage_gen`, `Main.lean`): `garbage_of_linked` with the facts of the plan.
4. **The comparison** (`agrees_gen`, `Main.lean`): `stageAgrees_of` (`Glue/Agrees.lean`) for the
   stages, and the three theorems of V3 for the accumulator.
5. **The schedule** is the Reference's own, `schedule vk F`, cut at `scheduleCut vk F`. Its three
   facts are `schedRead_schedule`, `schedWire_schedule` and `schedPrefix_schedule`.
6. `gen_algebraParts` puts these together and `gen_algebra` applies `algebra_of_parts`.

## 8. Limits

What the theorem does not say:
* It is about a generator that succeeded. For which inputs it succeeds is `Statements.Coverage`
  (docs/COVERAGE.md). In particular an accumulator with scalars for fixed bases is refused
  (`.accumulatorTail`; docs/PLAN.md §3, decision 81).
* It is about the meaning of the annotated code; `gen_lowering` relates the printed Yul to it.
* Its hypotheses about groups, pairing and precompiles are for abstract groups. `exists_faithful`
  (`Proofs/Witness/Main.lean`) gives groups, a pairing and precompiles for which they hold, on the curve
  points that the model of the precompiles accepts. The pairing there is defined by discrete logarithms.
  No theorem says that the pairing of the real precompile is such a pairing.

What the tests do not cover:
* The typed opening runs over a toy group only, where a point is its logarithm. On points of the
  real curve, `StageOpeningTrace` compares the code with the recorded trace and with Rust's points,
  not the typed function. `midfall-accumulator-proofs` runs whole calls with the real curve and pairing
  through the port and through the meaning, and not through the typed functions.
* The recorded proofs are of one circuit; the other circuits run on made-up messages.
