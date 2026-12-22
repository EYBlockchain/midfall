import Midfall.Proofs.Coverage.Text.Code

/-!
# Midfall.Proofs.Coverage.Text.Interpreter: the quotient's interpreter passes the text test

## Purpose
The quotient block has a loop that interprets the program stored in the key. This file shows that
its text can be printed and read back, whatever the program and the sizes. Layer: coverage (SPEC
§3).

## Main definitions
None.

## Main statements
* `okL_arm`: every case of the switch.
* `codeOk_loop`: the loop.
* `codeOk_quotient`: the quotient block, if the pieces that the compiler writes are good.

## Proof strategy
The trees depend on the program only through numbers, which no test looks at. A case split over the
instructions and `simp` settle the switch. Two constants are printed by name: the selectors' first
bucket and `y`; they are the hypotheses `hs` and `hy`.

## Assumptions
The hypotheses of `codeOk_quotient`, proved for the compiler's output in
`Midfall.Proofs.Coverage.Text.Quotient`.

## References
SPEC §9 ("Text"); `docs/COVERAGE.md` §3; `Midfall.Gen.Printable`;
`Midfall/Ir/Blocks/Quotient/`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Text
open Midfall.Gen Midfall.Ir Midfall.Ir.Qvm Midfall.Spec.Text
variable {m : LayoutPlan} {code cert : Nat} {X : MoreConsts}

/-- Comments before the first statement of a list. -/
@[text_ok] theorem okL_prePC {T : Table} {cm : Bool} (t : List Trivia) (l : List PCode)
    (ht : t.all (triviaOk cm) = true) : okL T cm (prePC t l) = okL T cm l := by
  cases l <;> simp only [prePC, text_ok, ht]

/-- A field of an instruction: a shift and a mask of the word `q_word`. -/
@[text_ok] theorem pOk_fld {T : Table} {cm : Bool} (h : nameOk T "q_word" = true) (f : Fld) :
    pOk T cm f.px = true := by
  unfold Fld.px; split <;> simp only [text_ok, h]

section
variable (cfg : QCfg) (len : Nat) (ro : Rom)

/-- A loop with a counter. -/
@[text_ok] theorem codeOk_cloop (n : Nat) (i : String) (b : PExpr) (body : Nat → List PCode)
    (hi : varOk i = true) : codeOk (tab m code cert X) true (cloopPC n i b body) =
      (pOk (tab m code cert X) true b && okL (tab m code cert X) true (body 0)) := by
  simp only [cloopPC, text_ok, hi]
/-- The top of the stack is stored. -/
@[text_ok] theorem codeOk_spill (d : Nat) : codeOk (tab m code cert X) true (spillPC d) = true := by
  simp only [spillPC, text_ok]
/-- The program counter moves. -/
@[text_ok] theorem codeOk_adv (k : Nat) : codeOk (tab m code cert X) true (advPC k) = true := by
  simp only [advPC, text_ok]
/-- A constant is read from the key. -/
@[text_ok] theorem pOk_constRead (c : Nat) :
    pOk (tab m code cert X) true (constReadPX cfg c) = true := by
  simp only [constReadPX, text_ok]

/-- The groups of the fused opcode `MODARITH7`. -/
theorem okL_ma7 (o d : Nat) (a : MA7) :
    okL (tab m code cert X) true (modarith7PC cfg len ro o d a) = true := by
  simp only [modarith7PC, ma7PrePC, ma7GroupsPC, ma7PostPC, linGroupPC, rowGroupPC, pairGroupPC,
    memGroupPC, prodGroupPC, term3PC, prodReadPC, recReadPC, rowHeadPC, accAddPC, accToPC,
    linTermPX, prodTermPX, text_ok]

/-- **One case of the interpreter's switch**, whatever the opcode, the instruction and the state,
    if the native bodies are good. -/
theorem okL_arm {cfg : QCfg} {len : Nat} (hs : m.selectorAccMptr = cfg.selAddr len) (ro : Rom)
    {nb : NK → List PCode} (hn : ∀ k, okL (tab m code cert X) true (nb k) = true) (a : QAbs)
    (i : QInstr) (o : Nat) : okL (tab m code cert X) true (qArmPC cfg len ro nb a i o) = true := by
  unfold qArmPC
  split
  case h_17 =>
    -- the switch between the native identities
    simp only [nativeIdentPC, natResetPC, String.reduceAppend, text_ok, Nat.lt_irrefl, ite_false,
      List.all_eq_true]
    intro j hj
    simp only [List.mem_range.1 hj, ite_true, List.not_mem_nil, false_implies, text_ok, hn]
  all_goals simp only [pushMemU16PC, popPC, negPC, pushConstU8PC, constU8PC, memU16PC, ptrPC,
    addConstMemPC, addProdPC, runPC, runItemPC, lin7PC, lin7PrePC, lin7LoopPC, term3PC, recReadPC,
    accAddPC, accToPC, linTermPX, prodTermPX, nativePermPC, nativeLookupPC, natResetPC,
    foldSelectorPC, okL_ma7, text_ok, hn, hs]

/-- The comments before a case. -/
theorem all_qPre (o : Nat) : (qPre o).all (triviaOk true) = true := by
  unfold qPre
  split <;> simp only [String.reduceAppend, text_ok]

/-- The comments before a case, with the note on the two opcodes for limbs. -/
theorem all_qFmt (ops : List Nat) (j : Nat) :
    (qFmt ops j).pre.all (triviaOk true) = true := by
  rw [qFmt, List.all_append, all_qPre, Bool.and_true]
  split
  · simp only [limbTrivia, text_ok]
  · rfl

/-- **The interpreter's loop.** -/
theorem codeOk_loop {cfg : QCfg} {prog : List QInstr}
    (hs : m.selectorAccMptr = cfg.selAddr (encodeProg prog).length)
    {nb : NK → List PCode} (hn : ∀ k, okL (tab m code cert X) true (nb k) = true) :
    codeOk (tab m code cert X) true (qLoopPC cfg prog nb) = true := by
  have hf : ∀ ops j, (qFmt ops j).key = .hexEven ∧ (qFmt ops j).flat = false :=
    fun _ _ => ⟨rfl, rfl⟩
  simp only [qLoopPC, iterPC, fetchPC, text_ok, okL_arm hs _ hn, all_qFmt, hf, List.all_eq_true]

/-- The registers, if `Y_MPTR` is the word that the interpreter reads `y` from. -/
theorem okL_qRegs {cfg : QCfg} {len : Nat} (hy : m.slot .y = cfg.dataAddr len + 32 * cfg.yIdx) :
    okL (tab m code cert X) true (qRegsPC cfg len) = true := by
  simp only [qRegsPC, text_ok, hy]
/-- The registers of the interpreter's loop. -/
theorem okL_qVmRegs (cfg : QCfg) (len : Nat) :
    okL (tab m code cert X) true (qVmRegsPC cfg len) = true := by
  simp only [qVmRegsPC, text_ok]

/-- **The quotient block**, if the pieces that the compiler writes are good. -/
theorem codeOk_quotient {cfg : QCfg} {prog : List QInstr} {q : QParts}
    (hs : m.selectorAccMptr = cfg.selAddr (encodeProg prog).length)
    (hy : m.slot .y = cfg.dataAddr (encodeProg prog).length + 32 * cfg.yIdx)
    (he : m.slot .quotientEval = q.quotEval)
    (hi : okL (tab m code cert X) true q.inline = true)
    (hn : ∀ k, okL (tab m code cert X) true (q.native k) = true)
    (ht : okL (tab m code cert X) true q.trash = true) :
    codeOk (tab m code cert X) true (quotientBlockPC cfg prog q) = true := by
  have fl : ∀ l : List PCode, okL (tab m code cert X) true (l.map .flush) =
      okL (tab m code cert X) true l := fun l => by
    induction l with
    | nil => rfl
    | cons c l ih => rw [List.map_cons, okL_cons, okL_cons, ih, codeOk_flush]
  have hb : okL (tab m code cert X) true (qBucketsPC cfg (encodeProg prog).length) = true := by
    unfold qBucketsPC; split <;> simp only [selPE, text_ok, hs]
  have hp : okL (tab m code cert X) true (qPowersPC cfg (encodeProg prog).length) = true := by
    unfold qPowersPC; split <;> simp only [text_ok]
  have hf : okL (tab m code cert X) true
      (qFinishPC cfg (encodeProg prog).length q.tails q.quotEval) = true := by
    unfold qFinishPC
    split <;> simp only [qTailsTrivia, qExpectedPC, qTailsPC, selPE, text_ok, hs, he]
  have hl := codeOk_loop (m := m) (code := code) (cert := cert) hs
    (nb := fun k => (q.native k).map .flush) fun k => (fl _).trans (hn k)
  simp only [quotientBlockPC, qBannerTrivia, qProloguePC, qInlineTrivia, qLoopTrivia, qEpiloguePC,
    qSuffixPC, qSuffixTrivia, bar, text_ok, okL_qRegs hy, okL_qVmRegs, hb, hp, hf, hl, fl, hi, ht]
end
end Midfall.Proofs.Coverage.Text
