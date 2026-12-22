import Midfall.Proofs.Coverage.Blocks.Quotient.Records
import Midfall.Proofs.Coverage.Blocks.Quotient.Ma7
import Midfall.Proofs.Coverage.Blocks.Quotient.Native
import Midfall.Proofs.Coverage.Blocks.Quotient.Fold

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Loop: the interpreter loop is accepted

## Purpose
The loop half of decision 47's acceptance: for **every** program `prog` with `Qvm.wf cfg prog`,
the check accepts the interpreter loop `qLoopPC cfg prog nb` from the bound at the initial abstract
state, and its normal exit is above the bound at the final abstract state. The proof is one
application of the loop rule `Acc1.forN` whose iteration triple is the per-arm lemma of the
instruction at that index, selected by `step_ok`. No hypothesis is used that `wf`
does not decide, besides the block's start facts `QPre` (fresh names, meaningful inputs) and the
acceptance of the native bodies (`NatAcc`).

## Main definitions
None: the loop is `qLoopPC` (`Midfall/Ir/Blocks/Quotient/Dispatch.lean`).

## Main statements
* `arm_erase`, `iter_erase`: every arm, every iteration erases to the same Yul (annotations do not
  reach the text).
* `step_ok`: one iteration, any instruction, from the bound at `a` to the bound at `stepAbs a i`.
* `loop_ok`: the loop theorem.

## Proof strategy
One case per instruction, each an arm's acceptance lemma, gives `step_ok`; `Acc1.forN` over the
abstract run gives `loop_ok`.

## Assumptions
`Qvm.wf`, `QPre`, and `hnb` for the native bodies.

## References
`Triples.lean` (`Acc1.forN`), `Arms.lean`, `Ma7.lean`, SPEC §7.1, PLAN §3 decision 47.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

/-- **An arm erases to the same Yul whatever its annotations**: they never reach the emitted
    text. -/
theorem arm_erase (cfg : QCfg) (len : Nat) (ro : Rom) (nb : NK → List PCode) (a a' : QAbs)
    (i i' : QInstr) (o : Nat) : emitL (toACodeL (qArmPC cfg len ro nb a i o)) =
      emitL (toACodeL (qArmPC cfg len ro nb a' i' o)) := by
  unfold qArmPC
  split <;>
  simp [emitL, ACode.emit, AExpr.toYul, toACodeL, toACodeL_append,
      PCode.toACode, PExpr.toAExpr, pushMemU16PC_toACode, pushConstU8PC_toACode, popPC_toACode,
      constU8PC_toACode, memU16PC_toACode, addConstMemPC_toACode, addProdPC_toACode,
      runPC_toACode, runItemPC_toACode, lin7PC_toACode,
      nativeIdentPC_toACode,
      foldSelectorPC_toACode, modarith7PC, ma7PrePC_toACode, ma7PostPC_toACode, ma7GroupsPC,
      linGroupPC, rowGroupPC, pairGroupPC, memGroupPC, prodGroupPC, cloopPC_toACode,
      term3PC_toACode, rowHeadPC_toACode, prodReadPC_toACode, accAddPC_toACode,
      linTermPX_toAExpr, prodTermPX_toAExpr, constReadPX_toAExpr, spillPC_toACode]

/-- **Every iteration erases to the same Yul**: annotations never reach the emitted text, so the
    comparison is reflexivity. -/
theorem iter_erase (cfg : QCfg) (len : Nat) (ro : Rom) (nb : NK → List PCode) (ops : List Nat)
    (a a' : QAbs) (i i' : QInstr) :
    SyntaxEq.stmtsBeq (emitL (toACodeL (iterPC cfg len ro nb ops a i)))
      (emitL (toACodeL (iterPC cfg len ro nb ops a' i'))) = true :=
  erase_same (by
    simp only [iterPC_toACode, emitL, ACode.emit, AExpr.toYul, arm_erase cfg len ro nb a a' i i'])

variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {nb : NK → List PCode} {F : Fns}

/-! ### One iteration, any instruction -/

/-- **One iteration is accepted**, whatever the instruction: the per-arm lemma of its opcode. The
    arms printed are those of `ops`, which has the instruction's opcode (`At.op`). -/
theorem step_ok {ops : List Nat} {S0 : SState} {a : QAbs} {i : QInstr}
    (A : At L cfg prog ops a i) (hP : QPre L cfg S0)
    (hnb : ∀ n, i = .native n → Acc (qC L F) none (NB L cfg prog S0 n (a.off + (n.width + 1)))
      (toACodeL (nb n)) (NB L cfg prog S0 n (a.off + (n.width + 1)))) :
    Acc1 (qC L F) none (QBound L cfg prog S0 a)
      (.block (toACodeL (iterPC cfg (qlen prog) (qRom cfg prog) nb ops a i)))
      (QBound L cfg prog S0 (stepAbs a i)) := by
  cases i with
  | pushMem p => exact pushMem_ok A hP
  | pushConstU8 c => exact pushConstU8_ok A hP
  | add => exact pop_ok (Or.inl rfl) A hP
  | mul => exact pop_ok (Or.inr rfl) A hP
  | neg => exact neg_ok A hP
  | addConstU8 c => exact constU8_ok (Or.inl rfl) A hP
  | mulConstU8 c => exact constU8_ok (Or.inr rfl) A hP
  | addMemU16 p => exact memU16_ok (Or.inl rfl) A hP
  | mulMemU16 p => exact memU16_ok (Or.inr rfl) A hP
  | addConstMem p c => exact addConstMem_ok A hP
  | addProd p q => exact addProd_ok A hP
  | runProdConst ts => exact run_ok A hP
  | lin7 ts => exact lin7_ok A hP
  | modarith7 m => exact modarith7_ok A hP
  | foldSelector x g => exact fold_ok A hP
  | native n => exact native_ok A hP (hnb n rfl)

/-! ### The loop -/

/-- The bound's known values survive leaving a block back to the bound's own scope. -/
theorem exit_bound (S0 : SState) (a : QAbs) :
    exitTo (QBound L cfg prog S0 a).ns (QBound L cfg prog S0 a) = .ok (QBound L cfg prog S0 a) := by
  rw [QBound, exitTo_mk]
  simp [scopeK, scopeF, Kq, regs]

/-- The loop condition `lt(q_pc, q_end)` at the bound. -/
theorem cond_at (h : Fit L cfg prog) (S0 : SState) (a : QAbs) (ho : a.off ≤ qlen prog) :
    (AExpr.op2 .lt (av "q_pc") (av "q_end")).ok L (QBound L cfg prog S0 a) = true ∧
    (AExpr.op2 .lt (av "q_pc") (av "q_end")).stat (QBound L cfg prog S0 a).K =
      some (if a.off < qlen prog then 1 else 0) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have hF := h.small
  refine ⟨by simp [AExpr.ok, QBound, regs], ?_⟩
  simp [AExpr.stat, QBound, Kq, look_cons, lt_eval_ofNat (cfg.progAddr + a.off)
    (cfg.progAddr + qlen prog) (by omega) (by omega), b2w]

/-- **The loop theorem**: for every well-formed program, the check accepts the interpreter loop
    from the bound at the start of the program, and its normal exit is above the bound at its end.
    Proof: the loop rule with `T j = U (j - 1) = QBound (absAt prog j)`; the iteration triple is
    `step_ok` at instruction `j`, whose side facts come from `wf` (`wfFrom_iff`, `depth_le`) and
    from the payload's layout (`off_le`, `prog_byte`). -/
theorem loop_ok (h : Fit L cfg prog) (hwf : Qvm.wf cfg prog = true) (S0 : SState)
    (hP : QPre L cfg S0)
    (hnb : NatAcc L cfg prog S0 F nb) :
    Acc1 (qC L F) none (QBound L cfg prog S0 QAbs.init) (qLoopPC cfg prog nb).toACode
      (QBound L cfg prog S0 (absAt prog prog.length)) := by
  simp only [Qvm.wf, Bool.and_eq_true, QCfg.ok, decide_eq_true_eq] at hwf
  obtain ⟨⟨⟨-, ht⟩, -⟩, hw⟩ := hwf
  have hw' := ((wfFrom_iff cfg _ prog).mp hw).1
  have hd := depth_le hw'
  let T : Nat → SState := fun j => QBound L cfg prog S0 (absAt prog j)
  rw [qLoopPC_toACode]
  refine Acc1.forN (n := prog.length) T (fun j => T (j + 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i
    simp only [iter_erase, Bool.true_and]
    exact stmtsBeq_refl _
  · exact Acc.nil (SLe.refl _ _)
  · intro j hj
    have := cond_at h S0 (absAt prog j) (by have := off_le j hj; simp only [qlen]; omega)
    refine ⟨this.1, _, this.2, ?_⟩
    have := off_le j hj
    have := size_pos prog[j]
    rw [ite_eq_left (c := (absAt prog j).off < qlen prog) (by simp only [qlen]; omega)]; decide
  · have := cond_at h S0 (absAt prog prog.length) (by rw [off_end]; exact Nat.le_refl _)
    rw [off_end, ite_eq_right (Nat.lt_irrefl _)] at this
    exact this
  · intro j hj
    have e : prog.getD j .neg = prog[j] := by simp [List.getD_eq_getElem?_getD, hj]
    simp only [T, e, absAt_succ prog j hj]
    refine step_ok ⟨h, ht, qOps_lt prog, op_mem (List.getElem_mem hj), hd j (by omega), hw' j hj,
      off_le j hj, fun t ht => prog_byte cfg prog j hj t ht⟩ hP fun n hn => ?_
    have hoff : (absAt prog (j + 1)).off = (absAt prog j).off + (n.width + 1) := by
      rw [absAt_succ prog j hj, stepAbs_off, hn]; rfl
    exact hoff ▸ hnb j hj n hn
  · intro j _
    exact Acc1.block (Acc.nil (SLe.refl _ _)) (exit_bound S0 _)
  · exact exit_bound (cfg := cfg) (prog := prog) S0 (absAt prog prog.length)

end Midfall.Proofs.Coverage.Qvm
