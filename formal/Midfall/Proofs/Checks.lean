import Midfall.Proofs.Lowering.MayFail
import Midfall.Proofs.Lowering.Window
import Midfall.Proofs.Lowering.Assemble
import Midfall.Proofs.Main
import Midfall.Proofs.Rarity
import Midfall.Proofs.TextHeadline
import Midfall.Proofs.Witness.Headline
import Midfall.Proofs.Coverage.Cursor
import Midfall.Proofs.Algebra.Rules
import Midfall.Proofs.Text.Link
import Midfall.Proofs.Text.Stage
import Midfall.Proofs.Text.LoopHeads
import Midfall.Proofs.Text.Unique
import Midfall.Proofs.Coverage.Sections.Transcript.OfPlan
import Midfall.Proofs.Coverage.Sections.Key
import Midfall.Proofs.Coverage.Sections.Sites
import Midfall.Proofs.Coverage.Sections.Acc.OfPlan
import Midfall.Proofs.Coverage.Sections.Lagrange
import Midfall.Proofs.Coverage.Sections.Pairing
import Midfall.Proofs.Coverage.Sections.Opening
import Midfall.Proofs.Coverage.Sections.Opening.OfPlan
import Midfall.Proofs.Coverage.Text.Main
import Midfall.Proofs.Coverage.Sections.Facts
import Midfall.Proofs.Coverage.Sections.HelperTable
import Midfall.Proofs.Algebra.Stages.Chain
import Midfall.Proofs.Algebra.Stages.Split
import Midfall.Proofs.Algebra.Stages.Linearization
import Midfall.Proofs.Algebra.Stages.TranscriptV
import Midfall.Proofs.Algebra.Stages.Transcript.Section
import Midfall.Proofs.Algebra.Stages.Transcript.Frames
import Midfall.Proofs.Algebra.Stages.Opening.CallsWords
import Midfall.Proofs.Algebra.Stages.Opening.PairInputs
import Midfall.Proofs.Algebra.Stages.Opening.PairStable
import Midfall.Proofs.Algebra.Stages.Opening.Section
import Midfall.Proofs.Algebra.Stages.Glue.Facts
import Midfall.Proofs.Algebra.Stages.Entry.Run
import Midfall.Proofs.Algebra.Stages.Entry.Lagrange
import Midfall.Proofs.Algebra.Stages.Entry.Main
import Midfall.Proofs.Algebra.Stages.Entry.Accumulator
import Midfall.Proofs.Algebra.Stages.Quotient.PermRef
import Midfall.Proofs.Algebra.Stages.Quotient.Gates
import Midfall.Proofs.Algebra.Stages.Quotient.Prologue
import Midfall.Proofs.Algebra.Stages.Quotient.Finish
import Midfall.Proofs.Algebra.Stages.Glue.ChainGen
import Midfall.Proofs.Algebra.Stages.Glue.Agrees
import Midfall.Proofs.Algebra.Stages.OpeningRef
import Midfall.Proofs.Algebra.Stages.OpeningRef.Shape
import Midfall.Proofs.Algebra.Stages.Quotient.PermSets
import Midfall.Proofs.Algebra.Stages.Quotient.PermTables
import Midfall.Proofs.Algebra.Stages.QuotientV.Linearize
import Midfall.Proofs.Algebra.Stages.Quotient.Block
import Midfall.Proofs.Algebra.Stages.Garbage.Accepted
import Midfall.Proofs.Algebra.Stages.Accumulator.Refines
import Midfall.Proofs.Algebra.Stages.Lagrange.Refines
import Midfall.Proofs.Algebra.Stages.Lagrange.Calm
import Midfall.Examples.ExcC
import Midfall.Examples.Probe
import Midfall.Examples.Slice
import Midfall.Examples.FlagLoop
import Midfall.Proofs.Algebra.Word.Modexp
import Midfall.Examples.ParamMean
import Midfall.Examples.Guard
import Midfall.Examples.Rom
import Midfall.Examples.Qvm
import Midfall.Examples.HeadShape
import Midfall.Examples.ShellRun
import Midfall.Proofs.Text.Main
import Midfall.Proofs.Quotient.Correct
import Midfall.Proofs.Quotient.Lines
import Midfall.Proofs.Algebra.Meaning.FEval
import Midfall.Proofs.Algebra.Schedule.Facts
import Midfall.Proofs.Algebra.Schedule.Layout
import Midfall.Proofs.Algebra.Schedule.Codec
import Midfall.Proofs.Algebra.Schedule.Replay
import Midfall.Proofs.Quotient.Total
import Midfall.Proofs.Quotient.Example
import Midfall.Proofs.Coverage.Sections.Quotient
import Midfall.Proofs.Coverage.Sections.Quotient.Plan
import Midfall.Proofs.Coverage.Sections.QuotientPlan

/-!
# Midfall.Proofs.Checks: the axioms of the named theorems

## Purpose
Prints, at build time, the axioms each named theorem of the IR, lowering, coverage, algebra and
text layers and of the regression examples depends on. Every line must list at most `propext`,
`Classical.choice` and `Quot.sound` (SPEC §13.4); in particular no `sorryAx` and no
`Lean.ofReduceBool` (which `native_decide` would bring in).

## Main definitions
None.

## Main statements
None: the file only runs `#print axioms`.

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §13.4 (proof hygiene); PLAN §5.2.
-/

open Midfall.Ir Midfall.Proofs.Lowering Midfall.Proofs.Coverage Midfall.Proofs.Algebra
open Midfall.Proofs.Text
open Midfall.Examples

-- IR: the closed forms of the meaningful-slot set
#print axioms DSet.has_all
#print axioms DSet.has_write
#print axioms DSet.has_join
#print axioms DSet.has_kill
#print axioms DSet.has_write_iff
#print axioms DSet.has_join_iff
#print axioms DSet.has_kill_iff
-- Lowering: soundness and its corollaries
#print axioms sound
#print axioms soundL
#print axioms holds_of_check
#print axioms holds_ordinaryG
#print axioms holds_ordinary
#print axioms holds_ordinaryAny
#print axioms holds_mayFail
#print axioms failure_monotone_of_checkG
#print axioms failure_monotone_of_check
#print axioms failure_monotone_of_check_any
#print axioms window_of_check
#print axioms inv_entry
#print axioms windowUntouched_of_check
#print axioms windowUntouched_empty
#print axioms entryD_window
#print axioms entryD_rom
#print axioms has_killTabs
#print axioms entryD_tab
#print axioms windowUntouched_of_check_kill
#print axioms footprint_ofRegions
#print axioms memorySafe_of
-- Lowering: the same window where any precompile call may fail
#print axioms Midfall.Proofs.Yul.step_mono
#print axioms endsRet_next
#print axioms failingWindow_of_check
#print axioms failingWindowUntouched_empty
#print axioms failingWindowUntouched_of_check_kill
#print axioms memorySafeDespiteFailures_of
#print axioms linked_callState
-- Lowering: the whole contract (the shell and its two blocks), and five headline statements
#print axioms accepts_iff_blocks
#print axioms decoder_of_shape
#print axioms shell_lowering
#print axioms shell_failure_monotone
#print axioms guard_rejects
#print axioms every_run_returns_true
#print axioms lowering_of_facts
#print axioms everyRunAgrees_of_facts
#print axioms failureMonotone_of_facts
#print axioms guardFailsClosed_of_facts
#print axioms memorySafe_of_facts
#print axioms genFacts_of_assembleParts
#print axioms genFacts_of_assemble
#print axioms endsRet_of_assemble
#print axioms genFacts_of_stage
#print axioms mainMap_ok
-- Examples: why `HeadChecked` has the field `shape`; a complete small contract
#print axioms headWrites_facts
#print axioms headWrites_accepts
#print axioms headCalls_facts
#print axioms headCalls_differs
#print axioms headAlias_facts
#print axioms headAlias_differs
#print axioms run_facts
#print axioms run_lowering
#print axioms step_block
#print axioms holds_block
#print axioms isBlockOf_append
#print axioms isBlockOf_concat
#print axioms allRuns
#print axioms someRun
#print axioms rejects_iff
#print axioms ends_iff
-- Lowering: `pop`; the read-only region (its preservation, its reads, the key load), the fixed
-- tables and `switch`
#print axioms sound_pop
#print axioms Midfall.Proofs.Yul.tabOk_apply
#print axioms Midfall.Proofs.Yul.DInv.write
#print axioms sound_store
#print axioms Rom.wordAt_eq
#print axioms Midfall.Proofs.Yul.romOk_apply
#print axioms Midfall.Proofs.Yul.RomMem.write
#print axioms romKeep_store
#print axioms romKeep_copyCd
#print axioms romKeep_copyM
#print axioms romKeep_callOut
#print axioms romKeep_load
#print axioms sound_switch
#print axioms sound_codeCopy
-- Coverage: monotonicity, triples, the loop rules, sequencing, the frame lemma
#print axioms check_mono
#print axioms checkL_mono
#print axioms mono_pop
#print axioms romOk_mono
#print axioms tabOk_mono
#print axioms fits_mono
#print axioms Acc1.forN
#print axioms Acc.cons
#print axioms Acc.append
#print axioms checkL_append
#print axioms joinO_assoc
#print axioms check_frame
#print axioms checkL_frame
#print axioms Acc1.forCursorPostF
#print axioms Acc1.forCursorF
#print axioms Acc1.forCursorPost
#print axioms Acc1.forCursor
#print axioms check_ext
#print axioms Acc.ext
#print axioms Acc1.ext
#print axioms check_clean
#print axioms Acc.clean
#print axioms Acc1.clean
#print axioms Acc.rangeMap
#print axioms Acc.rangeFlat
#print axioms Acc1.store_lit
#print axioms Acc1.ret_lit
-- Coverage: the block families (triples, flag-freedom, sites, helper entries)
#print axioms g1I_erase
#print axioms sq_erase
#print axioms si_erase
#print axioms adv_loop
#print axioms advLoopP_accepts
#print axioms adv_noFlag
#print axioms adv_sites
#print axioms sq_triple
#print axioms sq_noFlag
#print axioms sq_sites
#print axioms x4_triple
#print axioms x4_noFlag
#print axioms x4_sites
#print axioms si_triple
#print axioms si_noFlag
#print axioms si_sites
-- Lowering: one block, both directions
#print axioms holds_block_any
#print axioms block_returns_iff
#print axioms block_rejects_iff
#print axioms block_next
-- Algebra: meaning rules
#print axioms forIter_inv
#print axioms forIter_exact
#print axioms semL_rangeMap
#print axioms semL_rangeFlat
#print axioms forCursor_sem
-- Algebra: the block families' meanings
#print axioms advLoopP_sem
#print axioms sq_sem
#print axioms x4_sem
#print axioms vFin_toNat
#print axioms powE_toNat
#print axioms si_sem
#print axioms frMod_eq_r
#print axioms wordBytes_eq
#print axioms siIn_frame
#print axioms siIn_honest
#print axioms si_inv_link
-- IR: names and erasures
#print axioms idxName_inj
#print axioms idxName_ne
#print axioms toACodeL_append
#print axioms toACodeL_map
#print axioms toACodeL_flatMap
#print axioms x4BlockPC_toACode
#print axioms g1LoopPC_toACode
#print axioms advLoopPC_toACode
#print axioms sqCallPC_toACode
#print axioms instBlockPC_toACode
#print axioms vkKeyPC_toACode
#print axioms vkHeaderPC_toACode
#print axioms vkAbiPC_toACode
#print axioms vkLoadPC_toACode
#print axioms accPrecheckPC_toACode
#print axioms linearizationPC_toACode
#print axioms pairPC_toACode
#print axioms subBlocks_toACode
#print axioms OpeningSchedule.openingPC_toACode
#print axioms OpeningSchedule.rolledPC_eq
#print axioms denominatorsPC_toACode
#print axioms accPointPF_pointPair_toACode
#print axioms accPointPF_pointAndScalar_toACode
-- IR: the reasons of a failed check come from the check
#print axioms ask_isOk
#print axioms bind_isOk
#print axioms AExpr.chk_eq
#print axioms ioChk_eq
#print axioms aroundChk_eq
-- Text: the printed tree erases to the code's Yul
#print axioms toAstL_toCstL
#print axioms PFn.toAst_toCst
#print axioms isBlockOf_of_trees
-- Examples
#print axioms excIR_ok
#print axioms excerpt_sound
#print axioms lint_excerpt
#print axioms excA_ordinary
#print axioms excA_mayFail
#print axioms excA_monotone
#print axioms excB_ordinary
#print axioms excB_mayFail
#print axioms excC_ordinary
#print axioms excC_mayFail
#print axioms probe_ok
#print axioms probe_needs_flag
#print axioms probe_ordinary
#print axioms probe_mayFail
#print axioms guard_accepted
#print axioms guard_rejected_of_kill_fmp
#print axioms guard_erase
#print axioms instBlockP_accepts
#print axioms instBlockP_sem
#print axioms instBlockP_rejects
#print axioms instances_below_r
#print axioms inst_loop
#print axioms advLoopP_excerpt
#print axioms fl_loop
#print axioms flP_accepts
#print axioms slP_triple
#print axioms slP_sites
#print axioms slP_sem
#print axioms slMean_returned_iff
#print axioms slP_holds
#print axioms slP_returns_iff
#print axioms slP_rejects_iff
#print axioms romCode_accepted
#print axioms romS0_inv
#print axioms romCode_holds
#print axioms romCode_window
-- The quotient interpreter: the builder's code, and the facts on the encoding it rests on
#print axioms Midfall.Ir.Qvm.selSw_op
#print axioms Midfall.Ir.Qvm.iterPC_toACode
#print axioms Midfall.Ir.Qvm.ma7PrePC_toACode
#print axioms Midfall.Ir.Qvm.qBlock_eq
#print axioms Midfall.Ir.Qvm.wfFrom_iff
#print axioms Midfall.Proofs.Quotient.romBytes_length
-- The quotient interpreter: acceptance, for every well-formed program
#print axioms Midfall.Proofs.Coverage.Qvm.modarith7_ok
#print axioms Midfall.Proofs.Coverage.Qvm.addConstMem_ok
#print axioms Midfall.Proofs.Coverage.Qvm.addProd_ok
#print axioms Midfall.Proofs.Coverage.Qvm.run_ok
#print axioms Midfall.Proofs.Coverage.Qvm.lin7_ok
#print axioms Midfall.Proofs.Coverage.Qvm.step_ok
#print axioms Midfall.Proofs.Coverage.Qvm.loop_ok
#print axioms Midfall.Proofs.Coverage.Qvm.block_ok
#print axioms Midfall.Proofs.Coverage.Qvm.natAcc_of_check
#print axioms Midfall.Proofs.Coverage.Qvm.QPre.of_above
#print axioms Midfall.Proofs.Coverage.Qvm.qBlock_sites
-- The quotient section: its code is accepted in the main contract, with the facts of the plan
#print axioms Midfall.Proofs.Coverage.quot_ok
#print axioms Midfall.Proofs.Coverage.QuotFacts.of_plan
#print axioms Midfall.Proofs.Coverage.commitment_of_plan
#print axioms Midfall.Proofs.Coverage.Qvm.start_ok
#print axioms Midfall.Proofs.Coverage.Qvm.nat_ok
#print axioms Midfall.Proofs.Coverage.Qvm.finish_ok
#print axioms Midfall.Proofs.Coverage.Qvm.quiet_block
#print axioms Midfall.Proofs.Coverage.Qvm.perm_ok
#print axioms Midfall.Proofs.Coverage.Qvm.lookup_ok
-- The quotient planner: both compilations, the test of the map and the key plan succeed
#print axioms Midfall.Proofs.Coverage.QuotientPlan.complete_ok
#print axioms Midfall.Proofs.Coverage.QuotientPlan.build_of_plan
#print axioms Midfall.Proofs.Coverage.QuotientPlan.compiled_total
#print axioms Midfall.Proofs.Coverage.QuotientPlan.compile_up
#print axioms Midfall.Proofs.Coverage.QuotientPlan.quotientProgram_up
#print axioms Midfall.Proofs.Coverage.QuotientPlan.quotientProgram_total
#print axioms Midfall.Proofs.Coverage.QuotientPlan.checkMap_plan
#print axioms Midfall.Proofs.Coverage.QuotientPlan.keyPlan_total
#print axioms Midfall.Proofs.Coverage.QuotientPlan.certificateHash_total
#print axioms Midfall.Gen.quotientSupportedCheck_iff
-- The readable conditions on the quotient and the compiler's tests give the planner's condition
#print axioms Midfall.Gen.compilerAcceptsCheck_iff
#print axioms Midfall.Proofs.Coverage.QuotientInput.keyFits_iff
#print axioms Midfall.Proofs.Coverage.QuotientInput.firstRun_of
#print axioms Midfall.Proofs.Coverage.QuotientInput.lower_ok
#print axioms Midfall.Proofs.Coverage.QuotientInput.compilable_ok
#print axioms Midfall.Proofs.Coverage.QuotientInput.quotientOk_of
#print axioms Midfall.Proofs.Coverage.QuotientInput.directOk_of
#print axioms Midfall.Proofs.Coverage.QuotientInput.quotientSupported_of
#print axioms Midfall.Proofs.Coverage.QuotientPlan.compilable_not_enough
-- The quotient interpreter: meaning
#print axioms Midfall.Proofs.Algebra.Qvm.ma7_sem
#print axioms Midfall.Proofs.Algebra.Qvm.lin7_sem
#print axioms Midfall.Proofs.Algebra.Qvm.run_sem
#print axioms Midfall.Proofs.Algebra.Qvm.iter_sem
#print axioms Midfall.Proofs.Algebra.Qvm.loop_sem
#print axioms Midfall.Proofs.Algebra.Qvm.block_sem
-- The quotient compiler: its lowering is the emitter's, with the columns forgotten, and has the
-- equations of the recursion it replaced
#print axioms Midfall.Proofs.Quotient.lower_eqns
-- The quotient compiler: the program computes the folds, is well-formed, and exists
#print axioms Midfall.Proofs.Quotient.gateIds_ref
#print axioms Midfall.Proofs.Quotient.compile_run
#print axioms Midfall.Proofs.Quotient.toQL_encode
#print axioms Midfall.Proofs.Quotient.compile_correct
#print axioms Midfall.Proofs.Quotient.program_closed
#print axioms Midfall.Proofs.Quotient.grouped_spec
#print axioms Midfall.Proofs.Quotient.compile_groups
#print axioms Midfall.Proofs.Quotient.foldAll_split
#print axioms Midfall.Proofs.Quotient.compile_wf
#print axioms Midfall.Proofs.Quotient.emitC_follows
#print axioms Midfall.Proofs.Quotient.compile_total
#print axioms Midfall.Proofs.Quotient.compilable_wf
#print axioms Midfall.Proofs.Quotient.Example.one
-- The quotient interpreter: the printed block's runs
#print axioms Qvm.qBlock_holds
#print axioms Qvm.qBlock_holds_run
#print axioms Qvm.p1_holds
-- Algebra: what the Reference reads from a proof, as a function of the key
#print axioms Midfall.Reference.Schedule.schedRead_schedule
#print axioms Midfall.Reference.Schedule.schedWire_schedule
#print axioms Midfall.Reference.Schedule.schedPrefix_schedule
#print axioms Midfall.Reference.schedule_eq_slots
-- Algebra: the excluded events A1 and A3 contain no call that the Rust verifier accepts
#print axioms Midfall.Reference.Schedule.prefixRunDetermined_schedule
#print axioms Midfall.Reference.Schedule.not_accepts_of_A1
#print axioms Midfall.Reference.Schedule.not_accepts_of_A3
-- Text: the main block's printed tree against its checked code
#print axioms Midfall.Proofs.Text.isBlockOf_parts
-- The native gates: the printed lines compute the gate's value
#print axioms Midfall.Proofs.Quotient.gateIdent_sem
-- An early trial: the evaluation of `f`
#print axioms Midfall.Proofs.Algebra.fEval_sem
#print axioms Midfall.Proofs.Algebra.fEval_ok_iff
#print axioms Midfall.Proofs.Algebra.fEval_reject_iff
-- The headline theorems about the certified generator
#print axioms Midfall.Proofs.gen_lowering
#print axioms Midfall.Proofs.gen_everyRunAgrees
#print axioms Midfall.Proofs.gen_failureMonotone
#print axioms Midfall.Proofs.gen_guardFailsClosed
#print axioms Midfall.Proofs.gen_memorySafe
#print axioms Midfall.Proofs.gen_memorySafeDespiteFailures
#print axioms Midfall.Proofs.gen_certified
#print axioms Midfall.Proofs.gen_certifiedText
#print axioms Midfall.Proofs.gen_soundDespiteFailures
-- The statements against the zero-safe verifier, and what relates it to the Rust one
#print axioms Midfall.Proofs.gen_soundDespiteFailuresZeroSafe
#print axioms Midfall.Proofs.gen_certifiedZeroSafe
#print axioms Midfall.Proofs.Algebra.gen_zeroSafeAlgebra
#print axioms Midfall.Proofs.ZeroSafe.soundDespiteFailures_of_zeroSafe
#print axioms Midfall.Proofs.ZeroSafe.certifiedGenerator_of_zeroSafe
#print axioms Midfall.Proofs.ZeroSafe.rustPartials_cases
#print axioms Midfall.Proofs.ZeroSafe.zeroSafe_accepts_of_accepts
#print axioms Midfall.Proofs.ZeroSafe.accepts_or_a1_of_zeroSafe
#print axioms Midfall.Proofs.ZeroSafe.zeroSafe_accPairingCancels_of_a3
#print axioms Midfall.Proofs.ZeroSafe.a3_or_a1_of_zeroSafe
#print axioms Midfall.Proofs.ZeroSafe.a2_or_a1_of_zeroSafe
#print axioms Midfall.Proofs.ZeroSafe.lookupExpressionsVia_rust
#print axioms Midfall.Proofs.ZeroSafe.partiallyEvaluateIdentitiesVia_rust
#print axioms Midfall.Proofs.ZeroSafe.linearizeVia_rust
#print axioms Midfall.Proofs.ZeroSafe.prepareFromAlgebraVia_rust
#print axioms Midfall.Proofs.ZeroSafe.prepareVia_rust
#print axioms Midfall.Proofs.ZeroSafe.prepareMsgsVia_rust
#print axioms Midfall.Proofs.ZeroSafe.verifyVia_rust
#print axioms Midfall.Proofs.ZeroSafe.readMsgsVia_rust
#print axioms Midfall.Proofs.ZeroSafe.repackVia_rust
#print axioms Midfall.Proofs.ZeroSafe.acceptsVia_rust
#print axioms Midfall.Proofs.ZeroSafe.carriesVia_rust
#print axioms Midfall.Proofs.ZeroSafe.pairingCancelsOnVia_rust
#print axioms Midfall.Proofs.ZeroSafe.accPairingCancelsVia_rust
#print axioms Midfall.Proofs.ZeroSafe.evalChallengeInDomainVia_rust
-- The other headlines
#print axioms Midfall.Proofs.Algebra.gen_algebra
#print axioms Midfall.Proofs.Algebra.linearize_panics_iff_gen
-- The counts behind the rarity of the events (no statement uses them)
#print axioms Midfall.Proofs.Rarity.a2_count
#print axioms Midfall.Proofs.Rarity.a1_beta_count
#print axioms Midfall.Proofs.Rarity.a1_x_count
#print axioms Midfall.Proofs.Rarity.a3_atMostOne
#print axioms Midfall.Proofs.Coverage.gen_coverage
#print axioms Midfall.Proofs.Coverage.supported_iff
-- The printed text: what the printer writes for a tree, the two contracts, the generator
#print axioms Midfall.Proofs.Text.lines_csts
#print axioms Midfall.Proofs.Text.readVerifier_shell
#print axioms Midfall.Proofs.Text.readKey_key
#print axioms Midfall.Proofs.Text.printed_of_textOk
#print axioms Midfall.Proofs.Text.printed_of_assemble
#print axioms Midfall.Proofs.Text.gen_printedText
-- Text: no loop is left from its init or post block, for which the Yul semantics has no rule
#print axioms Midfall.Proofs.Yul.leave_init_stuck
#print axioms Midfall.Proofs.Yul.noJump_outcome
#print axioms Midfall.Proofs.Yul.loopHead_outcome
#print axioms Midfall.Proofs.Text.headsOk_of_cstsOk
#print axioms Midfall.Proofs.Text.headsOk_of_assemble
#print axioms Midfall.Proofs.Text.gen_loopHeads
#print axioms Midfall.Proofs.Text.Unique.tokensOf_inj
#print axioms Midfall.Proofs.Text.Unique.tree_unique
#print axioms Midfall.Proofs.Text.Unique.gen_onlyTrees
-- Coverage, section by section
#print axioms Midfall.Proofs.Coverage.lin_loop
#print axioms Midfall.Proofs.Coverage.lin_ok
#print axioms Midfall.Proofs.Coverage.main_accepted
#print axioms Midfall.Proofs.Coverage.assemble_ok
#print axioms Midfall.Proofs.Coverage.tr_ok
#print axioms Midfall.Proofs.Coverage.TrFacts.of_plan
#print axioms Midfall.Proofs.Coverage.FirstRunFits.of_input
#print axioms Midfall.Proofs.Coverage.key_ok
#print axioms Midfall.Proofs.Coverage.KeyFacts.of_plan
#print axioms Midfall.Proofs.Coverage.build_inv
#print axioms Midfall.Proofs.Coverage.sitesOk_build
#print axioms Midfall.Proofs.Coverage.open_ok
#print axioms Midfall.Proofs.Coverage.OpenFacts.of_plan
#print axioms Midfall.Proofs.Checked.opening_wf
#print axioms Midfall.Proofs.Coverage.acc_ok
#print axioms Midfall.Proofs.Coverage.AccFacts.of_plan
#print axioms Midfall.Proofs.Coverage.AccLimbs.of_ok
#print axioms Midfall.Proofs.Coverage.LagFacts.of_plan
#print axioms Midfall.Proofs.Coverage.lag_ok
#print axioms Midfall.Proofs.Coverage.PairFacts.of_plan
#print axioms Midfall.Proofs.Coverage.pair_ok
#print axioms Midfall.Proofs.Coverage.Text.textOk_build
#print axioms Midfall.Proofs.Coverage.rotationsDiffer_iff
#print axioms Midfall.Proofs.Coverage.permQueried_iff
#print axioms Midfall.Proofs.Coverage.pointSets_spec
#print axioms Midfall.Proofs.Coverage.protocol_ok
#print axioms Midfall.Proofs.Coverage.openingSets_ok
#print axioms Midfall.Proofs.Coverage.plan_ok
#print axioms Midfall.Proofs.Coverage.BuildOf.records
#print axioms Midfall.Proofs.Coverage.program_le
#print axioms Midfall.Proofs.Coverage.BuildOf.small
#print axioms Midfall.Proofs.Coverage.BuildOf.sized
#print axioms Midfall.Proofs.Coverage.LinFacts.of_plan
#print axioms Midfall.Proofs.Coverage.acc_lookup
#print axioms Midfall.Proofs.Coverage.fns_inTable
-- The quotient, for the interpreter and for the direct quotient: what the rest needs of either
#print axioms Midfall.Proofs.QuotientOf.map_ok
#print axioms Midfall.Proofs.QuotientOf.names
#print axioms Midfall.Proofs.QuotientOf.sites
#print axioms Midfall.Proofs.QuotientOf.accepted
#print axioms Midfall.Proofs.QuotientOf.text
#print axioms Midfall.Proofs.QuotientOf.notes
#print axioms Midfall.Proofs.QuotientOf.common
#print axioms Midfall.Proofs.QuotientOf.refines
#print axioms Midfall.Proofs.QuotientOf.quotOk
-- The direct quotient: planner, check, meaning, text
#print axioms Midfall.Proofs.Coverage.QuotientPlan.directOf
#print axioms Midfall.Proofs.Coverage.QuotientPlan.directPlan_total
#print axioms Midfall.Proofs.Coverage.QuotientPlan.direct_small
#print axioms Midfall.Proofs.Coverage.direct_accepted
#print axioms Midfall.Proofs.Coverage.direct_sites
#print axioms Midfall.Proofs.Coverage.direct_names
#print axioms Midfall.Proofs.Coverage.Text.direct_text
#print axioms Midfall.Proofs.Algebra.Stages.direct_refines
#print axioms Midfall.Proofs.Algebra.Stages.direct_quotOk
-- Algebra, stage by stage: the frame of the composition, then the sections
#print axioms Midfall.Proofs.Algebra.Stages.algebra_of_parts
#print axioms Midfall.Proofs.Algebra.Stages.part1_of_halves
#print axioms Midfall.Proofs.Algebra.Stages.main_sound_of_stages
#print axioms Midfall.Proofs.Algebra.Stages.main_complete_of_stages
#print axioms Midfall.Proofs.Algebra.Stages.linearization_refines
#print axioms Midfall.Proofs.Algebra.Stages.transcript_refines
#print axioms Midfall.Proofs.Algebra.Stages.transcriptW_key
#print axioms Midfall.Proofs.Algebra.Stages.transcriptW_acc
#print axioms Midfall.Proofs.Algebra.Stages.traceKey_of
#print axioms Midfall.Proofs.Algebra.Stages.transcript_total
#print axioms Midfall.Proofs.Algebra.Stages.run_ok
#print axioms Midfall.Proofs.Algebra.Stages.mirror
#print axioms Midfall.Proofs.Algebra.Stages.msm_answer
#print axioms Midfall.Proofs.Algebra.Stages.add_answer
#print axioms Midfall.Proofs.Algebra.Stages.flagCall_point
#print axioms Midfall.Proofs.Algebra.Stages.pairingInputs_refines
#print axioms Midfall.Proofs.Algebra.Stages.batchAlpha_word
#print axioms Midfall.Proofs.Algebra.Stages.batch_refines
#print axioms Midfall.Proofs.Algebra.Stages.pairing_answer
#print axioms Midfall.Proofs.Algebra.Stages.verdict_refines
#print axioms Midfall.Proofs.Algebra.Stages.opening_stable
#print axioms Midfall.Proofs.Algebra.Stages.opening_stable_later
#print axioms Midfall.Proofs.Algebra.Stages.batch_stable_vk
#print axioms Midfall.Proofs.Algebra.Stages.opening_refines
#print axioms Midfall.Proofs.Algebra.Stages.calldata_head
#print axioms Midfall.Proofs.Algebra.Stages.instCd_of_calldataOf
#print axioms Midfall.Proofs.Algebra.Stages.cd_msg
#print axioms Midfall.Proofs.Algebra.Stages.planKinds_eq_schedule
#print axioms Midfall.Proofs.Algebra.Stages.entry_run
#print axioms Midfall.Proofs.Algebra.Stages.domain_of_plan
#print axioms Midfall.Proofs.Algebra.Stages.lagrange_values
#print axioms Midfall.Proofs.Algebra.Stages.assembled_of_gen
#print axioms Midfall.Proofs.Algebra.Stages.Generated.typedFacts
#print axioms Midfall.Proofs.payload_length
#print axioms Midfall.Proofs.Algebra.Stages.repKey_of_payload
#print axioms Midfall.Proofs.Algebra.Stages.RepKey.of_vk
#print axioms Midfall.Proofs.Algebra.Stages.entry
#print axioms Midfall.Proofs.Algebra.Stages.weight_of_plan
#print axioms Midfall.Proofs.Algebra.Stages.permQueried_of_plan
#print axioms Midfall.Proofs.Algebra.Stages.lagrFits_of_plan
#print axioms Midfall.Proofs.Algebra.Stages.lagrange_none
#print axioms Midfall.Proofs.Algebra.Stages.accT_none
#print axioms Midfall.Proofs.Algebra.Stages.accT_some
#print axioms Midfall.Proofs.Algebra.Stages.accT_check
#print axioms Midfall.Proofs.Algebra.Stages.evalWords_of_quotIn
#print axioms Midfall.Proofs.Algebra.Stages.ident_adds
#print axioms Midfall.Proofs.Algebra.Stages.inline_adds
#print axioms Midfall.Proofs.Algebra.Stages.native_adds
#print axioms Midfall.Proofs.Algebra.Stages.prologue_sem
#print axioms Midfall.Proofs.Algebra.Stages.finish_sem
#print axioms Midfall.Proofs.Algebra.Stages.permSizes
#print axioms Midfall.Proofs.Algebra.Stages.perm_ok
#print axioms Midfall.Proofs.Algebra.Stages.goodPath_gen
#print axioms Midfall.Proofs.Algebra.Stages.stageAgrees_of
#print axioms Midfall.Proofs.Algebra.Stages.chainFrames
#print axioms Midfall.Proofs.Algebra.Stages.agreesFacts_gen
#print axioms Midfall.Proofs.Algebra.Stages.chainFacts_gen
#print axioms Midfall.Proofs.Algebra.Stages.opening_sound
#print axioms Midfall.Proofs.Algebra.Stages.opening_complete
#print axioms Midfall.Proofs.Algebra.Stages.openShape_of_plan
#print axioms Midfall.Proofs.Algebra.Stages.permVals_eq
#print axioms Midfall.Proofs.Algebra.Stages.permTables_sem
#print axioms Midfall.Proofs.Algebra.Stages.permBoundary_adds
#print axioms Midfall.Proofs.Algebra.Stages.permLinks_adds
#print axioms Midfall.Proofs.Algebra.Stages.permSets_adds
#print axioms Midfall.Proofs.Algebra.Stages.lookup_ok
#print axioms Midfall.Proofs.Algebra.Stages.lookup_zeroSafe
#print axioms Midfall.Proofs.Algebra.Stages.linCom_ok
#print axioms Midfall.Proofs.Algebra.Stages.shapes_ok
#print axioms Midfall.Proofs.Algebra.Stages.collect_ok
#print axioms Midfall.Proofs.Algebra.Stages.partiallyVia_ok
#print axioms Midfall.Proofs.Algebra.Stages.linearize_ok
#print axioms Midfall.Proofs.Algebra.Stages.linearize_err
#print axioms Midfall.Proofs.Algebra.Stages.lkRels
#print axioms Midfall.Proofs.Algebra.Stages.lk_sizes
#print axioms Midfall.Proofs.Algebra.Stages.lookupIds_length
#print axioms Midfall.Proofs.Algebra.Stages.inputs_sem
#print axioms Midfall.Proofs.Algebra.Stages.lkChunk_adds
#print axioms Midfall.Proofs.Algebra.Stages.lkEnds_adds
#print axioms Midfall.Proofs.Algebra.Stages.lookup_adds
#print axioms Midfall.Proofs.Algebra.Stages.trashTerm_adds
#print axioms Midfall.Proofs.Algebra.Stages.trash_adds
#print axioms Midfall.Proofs.Algebra.Stages.permBody_adds
#print axioms Midfall.Proofs.Algebra.Stages.lookups_adds
#print axioms Midfall.Proofs.Algebra.Stages.counts_eq
#print axioms Midfall.Proofs.Algebra.Stages.quotient_sem
#print axioms Midfall.Proofs.Algebra.Stages.quotient_refines
#print axioms Midfall.Proofs.Algebra.Stages.quotOk_of_parts
#print axioms Midfall.Proofs.Algebra.Stages.sections_retFree
#print axioms Midfall.Proofs.Algebra.Stages.transcript_words
#print axioms Midfall.Proofs.Algebra.Stages.msm_points
#print axioms Midfall.Proofs.Algebra.Stages.finalMsm_takes
#print axioms Midfall.Proofs.Algebra.Stages.pairingInputs_takes
#print axioms Midfall.Proofs.Algebra.Stages.batch_truthy
#print axioms Midfall.Proofs.Algebra.Stages.mid_slots
#print axioms Midfall.Proofs.Algebra.Stages.calldata_of_facts
#print axioms Midfall.Proofs.Algebra.Stages.accepted_facts
#print axioms Midfall.Proofs.Algebra.Stages.garbage
#print axioms Midfall.Proofs.Algebra.Stages.garbage_of_linked
#print axioms Midfall.Proofs.Algebra.Stages.xPow_sem
#print axioms Midfall.Proofs.Algebra.Stages.batchInvert_sem
#print axioms Midfall.Proofs.Algebra.Stages.denominators_sem
#print axioms Midfall.Proofs.Algebra.Stages.values_sem
#print axioms Midfall.Proofs.Algebra.Stages.lBlind_sem
#print axioms Midfall.Proofs.Algebra.Stages.instanceEval_sem
#print axioms Midfall.Proofs.Algebra.Stages.results_sem
#print axioms Midfall.Proofs.Algebra.Stages.calm_next
#print axioms Midfall.Proofs.Algebra.Stages.lagrange_section
#print axioms Midfall.Proofs.Algebra.Stages.lagrange_refines
#print axioms Midfall.Proofs.Algebra.Stages.accCoord_sem
#print axioms Midfall.Proofs.Algebra.Stages.accLoad_core
#print axioms Midfall.Proofs.Algebra.Stages.msm1_answer
#print axioms Midfall.Proofs.Algebra.Stages.accT_eq
#print axioms Midfall.Proofs.Algebra.Stages.validate_sem
#print axioms Midfall.Proofs.Algebra.Stages.acc_sem
#print axioms Midfall.Proofs.Algebra.Stages.acc_refines
#print axioms Midfall.Witness.exists_faithful
#print axioms Midfall.Witness.hypotheses_hold
