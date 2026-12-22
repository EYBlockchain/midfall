import Midfall.Proofs.Coverage.Qvm.Loop

/-!
# Midfall.Proofs.Coverage.Qvm.Block: the whole interpreter block is accepted

## Purpose
The acceptance half of decision 47 for the whole block `qBlock` (key check and load, registers,
loop, epilogue), for every well-formed program: the key load and the registers lead to the bound
at the initial abstract state, `loop_ok` carries it to the bound at the end, and the epilogue's
two guards (template 1191–1192) are decided there (they pass: the program counter is at the end
and `wf`'s end condition is "no live top"; the pin does not check the stack pointer).

## Main definitions
None: the block is `qBlock` of `Builder.lean`.

## Main statements
* `romBytes_length`: the payload is exactly the read-only region's words.
* `dle_start`: the meaningful slots after the key load and the accumulator's reset contain the
  bound's.
* `pro_ok`, `epi_ok`, `block_ok`.

## Proof strategy
The key load, the prologue, the loop (`loop_ok`) and the epilogue are chained with `Acc.append`.

## Assumptions
`Qvm.wf`, the start state's facts `QPre`, and `hnb`: the check accepts every native body from the
bound after the arm's reset back into it.

## References
`Loop.lean`, SPEC §7.1, PLAN §3 decision 47.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul

variable {cfg : QCfg} {prog : List QInstr} {nb : NK → List ACode}

/-- **The payload fills the read-only region exactly**: constants, program, zero padding to a
    word, the tail (whole words). -/
theorem romBytes_length (htl : cfg.tail.length % 32 = 0) :
    (cfg.romBytes prog).length = 32 * cfg.nrom (qlen prog) := by
  have := Nat.div_mul_le_self (qlen prog + 31) 32
  have := Nat.lt_div_mul_add (a := qlen prog + 31) (b := 32) (by decide)
  simp only [QCfg.romBytes, QCfg.nrom, List.length_append, words_length, List.length_replicate]
  simp only [qlen] at *
  omega

/-- **The start's meaningful slots, after the key load and the accumulator's reset, contain the
    bound's** (no word spilled): the buckets were meaningful at the start (`QPre`) and the two
    writes are to other regions. -/
theorem dle_start (h : Fit cfg prog) {S0 : SState} (hP : QPre cfg prog S0) :
    DLe (qLayout cfg prog) (Dh cfg prog S0 0)
      ((S0.D.write (qLayout cfg prog) "vk" 0 (cfg.nrom (qlen prog))).write (qLayout cfg prog)
        "numer" 0 1) := by
  -- Strategy: as `dle_rewrite`; the buckets' meaningful-at-start fact closes the sel case.
  intro r' i hi
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have v1 := qreg_vk h; have v2 := qreg_sel h; have v3 := qreg_numer h; have v4 := qreg_stack h
  simp only [Dh, DSet.has_write_iff, DSet.has_kill_iff, v1, v2, v3, v4] at hi ⊢
  by_cases hs : r' = "stack"
  · subst hs; simp [v4] at hi ⊢; grind
  by_cases hn : r' = "numer"
  · subst hn; simp [v3] at hi ⊢; grind
  by_cases hl : r' = "sel"
  · subst hl
    have := hP.hsel i
    simp [v2] at hi ⊢; grind
  · simp [hs, hn, hl] at hi ⊢; grind

/-- **The key check, the key load and the registers are accepted** from the block's start (with
    its flag information forgotten), and lead to the bound at the start of the program. -/
theorem pro_ok (h : Fit cfg prog) (hy : cfg.yIdx < cfg.ndata) (htl : cfg.tail.length % 32 = 0)
    (S0 : SState) (hP : QPre cfg prog S0) (hash : Nat) :
    Acc (qC cfg prog) none (botF S0) (qKeyLoad cfg prog hash ++ qPrologue cfg prog)
      (QBound cfg prog S0 QAbs.init) := by
  -- Strategy: one evaluation of the check; the key guard's condition is unknown (the code at
  -- the address `vk` holds is not static), the copy reads from that variable (in scope by
  -- `QPre`), its side conditions are the layout's, `y`'s word is meaningful.
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, -⟩ := hP.fr
  have hvk := hP.hvk
  have hl := romBytes_length (cfg := cfg) (prog := prog) htl
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have hF : cfg.endAddr (qlen prog) < 2 ^ 32 := h
  have v1 := qreg_vk h; have v2 := qreg_data h; have v3 := qreg_numer h
  have hyd : ((S0.D.write (qLayout cfg prog) "vk" 0 (cfg.nrom (qlen prog)))).has
      (qLayout cfg prog) "data" cfg.yIdx = true := by
    have h0 := hP.hdata cfg.yIdx hy
    simp only [DSet.has_write_iff, v1, v2]
    simp [h0]; omega
  have hle := dle_start h hP
  simp only [e8] at hyd hle
  refine Acc.of_check (OMono.empty _) ?_
  simp [checkL, ACode.check, qKeyLoad, qPrologue, qC, qrom, qRom, AExpr.ok, AExpr.stat, botF,
    bindE, atE, joinO, setFlag, isFlagE, kset, look_cons, Layout.addr, Layout.isRom,
    Layout.varFree, slotOk, skipS, skipClean, exitBlock, *]
  refine qle ?_ hle
  simp only [Kq, QAbs.init, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq]
  simp [look_cons, Op2.eval, bv_add]
  refine ⟨?_, ?_, ?_⟩ <;> congr 1

/-- The abstract state at the end of a program `wf` accepts: the program counter at the end, no
    live top, the spilled depth whatever the run left (the pin does not check it). -/
def QAbs.fin (prog : List QInstr) : QAbs := ⟨qlen prog, (absAt prog prog.length).depth, false⟩

/-- **The epilogue is accepted at the end of a well-formed program**: its two guards' conditions
    are statically zero (the program counter is at the end, no live top). -/
theorem epi_ok (_h : Fit cfg prog) (S0 : SState) :
    Acc (qC cfg prog) none (QBound cfg prog S0 (QAbs.fin prog)) qEpilogue
      (QBound cfg prog S0 (QAbs.fin prog)) := by
  refine Acc.of_check (OMono.empty _) ?_
  simp [checkL, ACode.check, qEpilogue, QBound, Kq, QAbs.fin, regs, AExpr.ok, AExpr.stat, bindE,
    atE, joinO, look_cons, Op2.eval, Op1.eval, b2w, skipS, skipClean, isFlagE]
  exact qle (fun p hp => by simp only [List.mem_cons] at hp; rcases hp with h | h | h | h | h |
    h | h <;> first | (subst h; simp [look_cons]) | simp at h) (DLe.refl _ _)

/-- **The interpreter block is accepted for every well-formed program**: from every state above
    the block's start `S0` (with the start facts `QPre`), the check accepts `qBlock` with no leave
    exit, and its normal exit is above the bound at the end of the program. -/
theorem block_ok (hwf : Qvm.wf cfg prog = true) (S0 : SState) (hP : QPre cfg prog S0)
    (hash : Nat)
    (hnb : ∀ n off, Acc (qC cfg prog) none (NB cfg prog S0 n off) (nb n) (NB cfg prog S0 n off)) :
    Acc (qC cfg prog) none S0 (qBlock cfg prog hash nb) (QBound cfg prog S0 (QAbs.fin prog)) := by
  have hwf' := hwf
  simp only [Qvm.wf, Bool.and_eq_true, QCfg.ok, decide_eq_true_eq] at hwf'
  obtain ⟨⟨⟨⟨h, hy⟩, -⟩, htl⟩, hw⟩ := hwf'
  have hend := ((wfFrom_iff cfg _ prog).mp hw).2
  have hfin : absAt prog prog.length = QAbs.fin prog := by
    simp only [Bool.not_eq_true'] at hend
    have ho := off_end (prog := prog)
    cases e : absAt prog prog.length
    simp_all [QAbs.fin, qlen]
  have hl := loop_ok hwf S0 hP hnb
  rw [hfin] at hl
  refine Acc.strengthen ?_ (SLe.botF _ S0)
  rw [qBlock, List.append_assoc]
  exact Acc.append (pro_ok h hy htl S0 hP hash) (Acc.cons hl (epi_ok h S0))

end Midfall.Proofs.Coverage.Qvm
