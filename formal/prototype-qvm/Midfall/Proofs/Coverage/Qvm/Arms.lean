import Midfall.Proofs.Coverage.Qvm.Arith

/-!
# Midfall.Proofs.Coverage.Qvm.Arms: acceptance of the small arms, and the iteration's frame

## Purpose
One lemma per small arm of the interpreter (template 488–611): the check accepts the iteration of
an instruction `wfStep` admits, from the bound `QBound a` into `QBound (stepAbs a i)`. Then the
frame (`fetch_acc`, `iter_frame`) that reduces an iteration to its arm, for the arms proved
piecewise (`modarith7`, `fold_selector`, the native arms).

## Main definitions
* `armIdx`: the arm an instruction selects.
* `Sq`: the state at the head of an arm.

## Main statements
* `selSw_op`: the switch selects the instruction's arm.
* `fetch_ok`, `u16_ok`, `u8_ok`, `const_ok`: the opcode, operand and constant reads.
* `neg_ok`, `add_ok`, `mulConstU8_ok`, `memU16_ok`, `pushMem_ok`: the arms.
* `fetch_acc`, `iter_frame`: the frame.

## Proof strategy
A small arm is one evaluation of the check at the bound (`Acc1.of_check`, the macro `qcheck`),
with the payload facts and the word arithmetic in context; `qle` compares the result with the
next bound.

## Assumptions
`Fit` (the layout below `2^32`), `QPre` (the start facts).

## References
`Setup.lean`, `Arith.lean`; template `QuotientNumeratorBlock.yul` at the pin.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul

/-- The encoding's first byte is the opcode. -/
theorem encode_byte0 (i : QInstr) : byteFrom i.encode 0 = UInt8.ofNat i.op := by
  cases i with
  | native n => cases n <;> rfl
  | _ => rfl

/-- The arm an instruction selects. -/
def armIdx : QInstr → Nat
  | .pushMem _ => 0 | .add => 1 | .neg => 2 | .mulConstU8 _ => 3 | .addMemU16 _ => 4
  | .mulMemU16 _ => 5 | .modarith7 _ => 6 | .native .perm => 7
  | .native .lookup => 8 | .native (.ident _) => 9 | .foldSelector _ _ => 10

/-- **The switch selects the instruction's arm**: its opcode is that arm's key and no earlier
    one's. -/
theorem selSw_op (i : QInstr) : selSw 11 qKeys (BitVec.ofNat 256 i.op) = armIdx i := by
  cases i with
  | native n => cases n <;> rfl
  | _ => rfl

/-- `selSw_op` on the literals `simp` produces. -/
theorem selSw_lits : selSw 11 qKeys 5#256 = 0 ∧ selSw 11 qKeys 6#256 = 1 ∧
    selSw 11 qKeys 8#256 = 2 ∧
    selSw 11 qKeys 13#256 = 3 ∧ selSw 11 qKeys 16#256 = 4 ∧ selSw 11 qKeys 17#256 = 5 ∧
    selSw 11 qKeys 33#256 = 6 ∧ selSw 11 qKeys 11#256 = 10 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Closing an arm**: the bound is below the check's state when each of its known values is
    known there with the same value and its slots are meaningful there. -/
theorem qle {L : Layout} {ns : List String} {K K' : List (String × U256)} {D D' : DSet}
    {c : Bool} {fl : List String} (hK : ∀ p ∈ K, look K' p.1 = some p.2) (hD : DLe L D D') :
    OLe L (some ⟨ns, K, D, false, []⟩) (some ⟨ns, K', D', c, fl⟩) :=
  ⟨rfl, fun x v hx => by have := hK _ (look_mem hx); exact this, hD, FLe.of_bot rfl rfl⟩

section
variable {cfg : QCfg} {prog : List QInstr} {nb : NK → List ACode}

/-- **The opcode fetch is accepted** at the bound. -/
theorem fetch_ok (h : Fit cfg prog) (S0 : SState) (a : QAbs) (i : QInstr)
    (hoff : a.off + i.size ≤ qlen prog)
    (hb : ∀ t, t < i.size → byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + (a.off + t)) =
      byteFrom i.encode t) :
    romOk (qLayout cfg prog) (Dh cfg prog S0 a.depth) (BitVec.ofNat 256 (cfg.progAddr + a.off))
      .byte0
      i.op = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  have hs : 1 ≤ i.size := size_pos i
  refine romOk_q h S0 a.depth (by decide) (by omega) (by simp only [RomOp.len]; omega) ?_
  rw [rom_byte0, show cfg.progAddr + a.off - cfg.base = 32 * cfg.pre.length + (a.off + 0) by
    omega, hb 0 hs, encode_byte0]
  have : i.op < 256 := by
    cases i with
    | native n => cases n <;> simp [QInstr.op, NK.op]
    | _ => simp [QInstr.op]
  simp [Nat.mod_eq_of_lt this]

/-- **A `u16` operand read is accepted** at the bound: the two bytes after the opcode are the
    operand's big-endian bytes. -/
theorem u16_ok (h : Fit cfg prog) (S0 : SState) (a : QAbs) (i : QInstr) (v : Nat)
    (hoff : a.off + i.size ≤ qlen prog) (hsz : 3 ≤ i.size) (hv : v < 65536)
    (hb : ∀ t, t < i.size → byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + (a.off + t)) =
      byteFrom i.encode t)
    (he : byteFrom i.encode 1 = UInt8.ofNat (v / 256) ∧ byteFrom i.encode 2 = UInt8.ofNat v) :
    romOk (qLayout cfg prog) (Dh cfg prog S0 a.depth) (BitVec.ofNat 256 (cfg.progAddr + a.off + 1))
      (.top 2) v = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  refine romOk_q h S0 a.depth (by decide) (by omega) (by simp only [RomOp.len]; omega) ?_
  rw [rom_top _ _ 2 (by decide)]
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append,
    List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
  rw [show cfg.progAddr + a.off + 1 - cfg.base = 32 * cfg.pre.length + (a.off + 1) by
      omega, show 32 * cfg.pre.length + (a.off + 1) + 1 = 32 * cfg.pre.length + (a.off + 2)
      by omega, hb 1 (by omega), hb 2 (by omega), he.1, he.2]
  simp only [UInt8.toNat_ofNat']
  apply congrArg (BitVec.ofNat 256); omega

/-- **A `u8` operand read is accepted** at the bound: the byte after the opcode. -/
theorem u8_ok (h : Fit cfg prog) (S0 : SState) (a : QAbs) (i : QInstr) (v : Nat)
    (hoff : a.off + i.size ≤ qlen prog) (hsz : 2 ≤ i.size) (hv : v < 256)
    (hb : ∀ t, t < i.size → byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + (a.off + t)) =
      byteFrom i.encode t)
    (he : byteFrom i.encode 1 = UInt8.ofNat v) :
    romOk (qLayout cfg prog) (Dh cfg prog S0 a.depth) (BitVec.ofNat 256 (cfg.progAddr + a.off + 1))
      .byte0 v = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  refine romOk_q h S0 a.depth (by decide) (by omega) (by simp only [RomOp.len]; omega) ?_
  rw [rom_byte0, show cfg.progAddr + a.off + 1 - cfg.base = 32 * cfg.pre.length + (a.off + 1)
    by omega, hb 1 (by omega), he]
  simp [Nat.mod_eq_of_lt hv]

/-- **A constant read is accepted** at the bound: the word at constant `c` is the constant. -/
theorem const_ok (h : Fit cfg prog) (S0 : SState) (d c : Nat)
    (hc : cfg.chead + c < cfg.pre.length) :
    romOk (qLayout cfg prog) (Dh cfg prog S0 d) (BitVec.ofNat 256 (cfg.constAddr + c * 32)) .word
      (cAt cfg c) = true := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
  refine romOk_q h S0 d (by decide) (by simp only [QCfg.constAddr]; omega)
    (by simp only [RomOp.len, QCfg.constAddr]; omega) ?_
  rw [show cfg.constAddr + c * 32 - cfg.base = 32 * (cfg.chead + c) by
    simp only [QCfg.constAddr]; omega]
  simp only [RomOp.apply, pre_word cfg prog _ hc, cAt, QCfg.const, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hc, Option.getD_some, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **Evaluating an arm's check at the bound**: unfold the check, the arm, the bound, and compute
    with every fact in context (the read-only reads, the freshness of the arm's names, the word
    arithmetic). -/
macro "qcheck" : tactic => `(tactic| simp [ACode.check, checkL, iterBody, QBound, Kq, regs,
  armNames, AExpr.ok, AExpr.stat, qC, look_cons, bindE, atE, selSw_lits, joinO, Except.map,
  stepAbs, qArms, armNeg, armAdd, armPushMem, armMulConstU8, armMemU16, armFold, foldArgs, spill,
  constRead, dIdx, QInstr.op, QInstr.size, QAbs.pushD, bv_add, Op2.eval, Op1.eval, Op3.eval,
  setFlag,
  isFlagE, skipS, bodyS, skipClean, exitBlock, exitTo, kset, slotOk, Layout.isRom, Layout.addr,
  Layout.varFree, qrom, qRom, b2w, *])

/-- `neg`. -/
theorem neg_ok (h : Fit cfg prog) (S0 : SState) (hP : QPre cfg prog S0) (a : QAbs)
    (hoff : a.off + 1 ≤ qlen prog)
    (hb : ∀ t, t < QInstr.size .neg → byteFrom (cfg.romBytes prog)
      (32 * cfg.pre.length + (a.off + t)) = byteFrom (QInstr.encode .neg) t) :
    Acc1 (qC cfg prog) none (QBound cfg prog S0 a)
      (.block (iterBody cfg (qlen prog) (cfg.romBytes prog) nb a .neg))
      (QBound cfg prog S0 (stepAbs a .neg)) := by
  have hf := fetch_ok h S0 a .neg hoff hb
  simp only [QInstr.op] at hf
  have fr := hP.fr
  have hr := hP.hr
  clear hb
  refine Acc1.of_check (OMono.empty _) ?_
  qcheck
  refine qle ?_ (DLe.refl _ _)
  simp [look_cons, Nat.add_assoc]

/-- `add`. -/
theorem add_ok (h : Fit cfg prog) (S0 : SState) (hP : QPre cfg prog S0) (a : QAbs)
    (hd : a.depth ≤ cfg.nstack) (hw : wfStep cfg (qlen prog) a .add = true)
    (hoff : a.off + 1 ≤ qlen prog)
    (hb : ∀ t, t < QInstr.size .add → byteFrom (cfg.romBytes prog)
      (32 * cfg.pre.length + (a.off + t)) = byteFrom (QInstr.encode .add) t) :
    Acc1 (qC cfg prog) none (QBound cfg prog S0 a)
      (.block (iterBody cfg (qlen prog) (cfg.romBytes prog) nb a .add))
      (QBound cfg prog S0 (stepAbs a .add)) := by
  have hf := fetch_ok h S0 a .add hoff hb
  simp only [QInstr.op] at hf
  have hw' : a.top = true ∧ 1 ≤ a.depth := by simpa [wfStep] using hw
  obtain ⟨ht, h1⟩ := hw'
  have fr := hP.fr
  have hr := hP.hr
  have rs := qreg_stack h
  have hs := hasQ_stack h S0 a.depth (a.depth - 1) (by omega)
  have hlt : a.depth - 1 < cfg.nstack := by omega
  have h32 : cfg.stackAddr (qlen prog) + 32 * a.depth < 2 ^ 32 := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
    simp only [Fit] at h; omega
  have hsub : BitVec.ofNat 256 (cfg.stackAddr (qlen prog) + 32 * a.depth) - BitVec.ofNat 256 32 =
      BitVec.ofNat 256 (cfg.stackAddr (qlen prog) + 32 * (a.depth - 1)) := by
    rw [bv_sub (by omega) h32]; congr 1; omega
  clear hb hw
  refine Acc1.of_check (OMono.empty _) ?_
  qcheck
  refine qle ?_ (dle_pop h S0 a.depth hd)
  simp [look_cons, Nat.add_assoc]

/-- `mul_const_u8`. -/
theorem mulConstU8_ok (h : Fit cfg prog) (S0 : SState) (hP : QPre cfg prog S0) (a : QAbs)
    (c : Nat) (hw : wfStep cfg (qlen prog) a (.mulConstU8 c) = true)
    (hoff : a.off + 2 ≤ qlen prog)
    (hb : ∀ t, t < QInstr.size (.mulConstU8 c) → byteFrom (cfg.romBytes prog)
      (32 * cfg.pre.length + (a.off + t)) = byteFrom (QInstr.encode (.mulConstU8 c)) t) :
    Acc1 (qC cfg prog) none (QBound cfg prog S0 a)
      (.block (iterBody cfg (qlen prog) (cfg.romBytes prog) nb a (.mulConstU8 c)))
      (QBound cfg prog S0 (stepAbs a (.mulConstU8 c))) := by
  have hf := fetch_ok h S0 a (.mulConstU8 c) hoff hb
  simp only [QInstr.op] at hf
  have hw' : a.top = true ∧ cfg.chead + c < cfg.pre.length ∧ c < 256 := by
    simpa [wfStep, QCfg.c8] using hw
  obtain ⟨ht, hc, hc8⟩ := hw'
  have hq := u8_ok h S0 a (.mulConstU8 c) c hoff (by simp [QInstr.size]) hc8 hb rfl
  have hk : romOk (qLayout cfg prog) (Dh cfg prog S0 a.depth)
      (BitVec.ofNat 256 cfg.constAddr + BitVec.ofNat 256 c <<< 5) .word (cAt cfg c) = true := by
    rw [bv_shl, bv_add]
    exact const_ok h S0 a.depth c hc
  have fr := hP.fr
  have hr := hP.hr
  clear hb hw
  refine Acc1.of_check (OMono.empty _) ?_
  qcheck
  refine qle ?_ (DLe.refl _ _)
  simp [look_cons, Nat.add_assoc]

/-- `add_mem_u16` and `mul_mem_u16`. -/
theorem memU16_ok (h : Fit cfg prog) (S0 : SState) (hP : QPre cfg prog S0) (a : QAbs)
    (i : QInstr) (p : Nat) (hi : i = .addMemU16 p ∨ i = .mulMemU16 p)
    (hw : wfStep cfg (qlen prog) a i = true) (hoff : a.off + 3 ≤ qlen prog)
    (hb : ∀ t, t < i.size → byteFrom (cfg.romBytes prog)
      (32 * cfg.pre.length + (a.off + t)) = byteFrom i.encode t) :
    Acc1 (qC cfg prog) none (QBound cfg prog S0 a)
      (.block (iterBody cfg (qlen prog) (cfg.romBytes prog) nb a i))
      (QBound cfg prog S0 (stepAbs a i)) := by
  have hsz : i.size = 3 := by rcases hi with rfl | rfl <;> rfl
  have hf := fetch_ok h S0 a i (by omega) hb
  have hw' : a.top = true ∧ cfg.dptr (qlen prog) p = true := by
    rcases hi with rfl | rfl <;> simpa [wfStep] using hw
  obtain ⟨ht, hp⟩ := hw'
  simp only [QCfg.dptr, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hp16, hp1⟩, hp2⟩, hp3⟩ := hp
  have hq := u16_ok h S0 a i p (by omega) (by omega) hp16 hb
    (by rcases hi with rfl | rfl <;> exact ⟨rfl, rfl⟩)
  have hpa : cfg.dataAddr (qlen prog) + 32 * ((p - cfg.dataAddr (qlen prog)) / 32) = p := by omega
  have hdd := hasQ_data h hP a.depth _ hp3
  have fr := hP.fr
  have hr := hP.hr
  have rd := qreg_data h
  clear hb hw
  refine Acc1.of_check (OMono.empty _) ?_
  rcases hi with rfl | rfl
  all_goals
    simp only [QInstr.op] at hf
    qcheck
    refine qle ?_ (DLe.refl _ _)
    simp [look_cons, Nat.add_assoc]

/-- `push_mem_u16`. -/
theorem pushMem_ok (h : Fit cfg prog) (S0 : SState) (hP : QPre cfg prog S0) (a : QAbs) (p : Nat)
    (hw : wfStep cfg (qlen prog) a (.pushMem p) = true)
    (hoff : a.off + 3 ≤ qlen prog)
    (hb : ∀ t, t < QInstr.size (.pushMem p) → byteFrom (cfg.romBytes prog)
      (32 * cfg.pre.length + (a.off + t)) = byteFrom (QInstr.encode (.pushMem p)) t) :
    Acc1 (qC cfg prog) none (QBound cfg prog S0 a)
      (.block (iterBody cfg (qlen prog) (cfg.romBytes prog) nb a (.pushMem p)))
      (QBound cfg prog S0 (stepAbs a (.pushMem p))) := by
  have hf := fetch_ok h S0 a (.pushMem p) hoff hb
  simp only [QInstr.op] at hf
  have hw' : cfg.dptr (qlen prog) p = true ∧ (a.top = false ∨ a.depth < cfg.nstack) := by
    simpa [wfStep] using hw
  obtain ⟨hp, hsp⟩ := hw'
  simp only [QCfg.dptr, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨hp16, hp1⟩, hp2⟩, hp3⟩ := hp
  have hq := u16_ok h S0 a (.pushMem p) p hoff (by simp [QInstr.size]) hp16 hb ⟨rfl, rfl⟩
  have hpa : cfg.dataAddr (qlen prog) + 32 * ((p - cfg.dataAddr (qlen prog)) / 32) = p := by omega
  have hdd := hasQ_data h hP a.depth _ hp3
  have fr := hP.fr
  have hr := hP.hr
  have rs := qreg_stack h
  have rd := qreg_data h
  clear hb hw
  refine Acc1.of_check (OMono.empty _) ?_
  cases ht : a.top
  · qcheck
    refine qle ?_ (DLe.refl _ _)
    simp [look_cons, Nat.add_assoc]
  · have hds : a.depth < cfg.nstack := by simpa [ht] using hsp
    have hle := dle_spill h S0 a.depth
    have hdd2 := hle _ _ (hasQ_data h hP (a.depth + 1) _ hp3)
    qcheck
    refine qle ?_ hle
    simp [look_cons, Nat.add_assoc, Nat.mul_add]

/-! ### The iteration frame, for arms proved compositionally -/

/-- **The state at the head of an arm**: the opcode `op` known, the pc one past it. -/
def Sq (S0 : SState) (a : QAbs) (op : Nat) : SState :=
  ⟨"q_op" :: regs ++ S0.ns,
    ("q_op", BitVec.ofNat 256 op) :: Kq cfg prog ⟨a.off + 1, a.depth, a.top⟩,
    Dh cfg prog S0 a.depth, false, []⟩

/-- **The fetch is accepted**: from the bound, `let q_op := byte(0, mload(q_pc))` and
    `q_pc := add(q_pc, 1)` lead to the head of the arm. -/
theorem fetch_acc (h : Fit cfg prog) (S0 : SState) (hP : QPre cfg prog S0) (a : QAbs)
    (i : QInstr) (hoff : a.off + i.size ≤ qlen prog)
    (hb : ∀ t, t < i.size → byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + (a.off + t)) =
      byteFrom i.encode t) :
    Acc (qC cfg prog) none (QBound cfg prog S0 a)
      [.letE "q_op" (.rom .byte0 (av "q_pc") i.op), .assign "q_pc" (.op2 .add (av "q_pc") (al 1))]
      (Sq (cfg := cfg) (prog := prog) S0 a i.op) := by
  have hf := fetch_ok h S0 a i hoff hb
  have fr := hP.fr
  clear hb
  refine Acc.of_check (OMono.empty _) ?_
  simp [ACode.check, checkL, QBound, Kq, regs, AExpr.ok, AExpr.stat, qC, look_cons, bindE, atE,
    bv_add, Op2.eval, setFlag, isFlagE, kset, Layout.varFree, qrom, qRom, joinO, *]
  refine qle ?_ (DLe.refl _ _)
  simp [Kq, look_cons, Nat.add_assoc]

/-- **An iteration from its arm**: if the instruction's arm is accepted from the head of the arm
    and ends in a state of the arm's scope that knows the registers of `stepAbs a i` and has the
    bound's slots, the whole iteration is accepted from the bound at `a` into the bound at
    `stepAbs a i`. -/
theorem iter_frame (h : Fit cfg prog) (S0 : SState) (hP : QPre cfg prog S0) (a : QAbs)
    (i : QInstr) (hoff : a.off + i.size ≤ qlen prog)
    (hb : ∀ t, t < i.size → byteFrom (cfg.romBytes prog) (32 * cfg.pre.length + (a.off + t)) =
      byteFrom i.encode t) (T : SState) (xs : List String)
    (harm : Acc (qC cfg prog) none (Sq (cfg := cfg) (prog := prog) S0 a i.op)
      (qArms cfg (qlen prog) (cfg.romBytes prog) nb a i (armIdx i)) T)
    (hns : T.ns = xs ++ "q_op" :: regs ++ S0.ns)
    (hK : ∀ p ∈ Kq cfg prog (stepAbs a i), look T.K p.1 = some p.2)
    (hD : DLe (qLayout cfg prog) (Dh cfg prog S0 (stepAbs a i).depth) T.D) :
    Acc1 (qC cfg prog) none (QBound cfg prog S0 a)
      (.block (iterBody cfg (qlen prog) (cfg.romBytes prog) nb a i))
      (QBound cfg prog S0 (stepAbs a i)) := by
  -- Strategy: the fetch (`fetch_acc`), the switch selects arm `armIdx i` (`selSw_op`), the arm's
  -- triple; leaving the arm's block drops the arm's names `xs`, leaving the iteration's drops
  -- `q_op`; the registers' values are kept by the filters (they are names of the bound's scope).
  have fr := hP.fr
  let ns1 := "q_op" :: regs ++ S0.ns
  have hsw : Acc1 (qC cfg prog) none (Sq (cfg := cfg) (prog := prog) S0 a i.op)
      (.switch (av "q_op") 11 qKeys (qArms cfg (qlen prog) (cfg.romBytes prog) nb a i))
      ⟨ns1, scopeK ns1 T.K, T.D, T.clean, scopeF ns1 T.flags⟩ := by
    refine Acc1.switch_sel (T := T) (v := BitVec.ofNat 256 i.op) (by simp [AExpr.ok, Sq])
      (by simp [AExpr.stat, Sq, look_cons]) ?_ (exitTo_cons (xs := xs) (by simpa [Sq] using hns))
    rw [selSw_op]; exact harm
  have hacc := Acc.append (fetch_acc h S0 hP a i hoff hb) (Acc.cons hsw (Acc.nil (SLe.refl _ _)))
  have hex := exitTo_cons (ns := (QBound cfg prog S0 a).ns) (xs := ["q_op"])
    (S := ⟨ns1, scopeK ns1 T.K, T.D, T.clean, scopeF ns1 T.flags⟩) (by simp [QBound, ns1])
  refine Acc1.weaken (Acc1.block hacc hex) ⟨rfl, ?_, hD, FLe.of_bot rfl rfl⟩
  intro x v hx
  have hm := look_mem hx
  have hxr : x ∈ regs := by
    simp only [QBound, Kq, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  simp only [look_scopeK, QBound, List.mem_append, hxr, true_or, ite_true, ns1, List.mem_cons,
    or_true]
  exact hK _ hm

end

end Midfall.Proofs.Coverage.Qvm
