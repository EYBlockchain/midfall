import Midfall.Proofs.Lowering.MayFail
import Midfall.Proofs.Lowering.Window
import Midfall.Proofs.Coverage.Cursor
import Midfall.Proofs.Algebra.Rules
import Midfall.Proofs.Text.Link
import Midfall.Examples.ExcC
import Midfall.Examples.Probe
import Midfall.Examples.Slice
import Midfall.Examples.FlagLoop
import Midfall.Proofs.Algebra.Word.Modexp
import Midfall.Examples.ParamMean
import Midfall.Examples.Guard
import Midfall.Examples.Rom
import Midfall.Examples.Qvm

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
#print axioms windowUntouched_of_check_kill
#print axioms footprint_ofRegions
#print axioms memorySafe_of
#print axioms linked_callState
#print axioms step_block
#print axioms holds_block
#print axioms isBlockOf_append
#print axioms isBlockOf_concat
#print axioms allRuns
#print axioms someRun
#print axioms rejects_iff
#print axioms ends_iff
-- Lowering: the read-only region (its preservation, its reads, the key load) and `switch`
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
#print axioms Midfall.Proofs.Coverage.Qvm.step_ok
#print axioms Midfall.Proofs.Coverage.Qvm.loop_ok
#print axioms Midfall.Proofs.Coverage.Qvm.block_ok
#print axioms Midfall.Proofs.Coverage.Qvm.natAcc_of_check
#print axioms Midfall.Proofs.Coverage.Qvm.QPre.of_above
#print axioms Midfall.Proofs.Coverage.Qvm.qBlock_sites
-- The quotient interpreter: meaning
#print axioms Midfall.Proofs.Algebra.Qvm.ma7_sem
#print axioms Midfall.Proofs.Algebra.Qvm.iter_sem
#print axioms Midfall.Proofs.Algebra.Qvm.loop_sem
#print axioms Midfall.Proofs.Algebra.Qvm.block_sem
-- The quotient interpreter: the printed block's runs
#print axioms Qvm.qBlock_holds
#print axioms Qvm.qBlock_holds_run
#print axioms Qvm.p1_holds
