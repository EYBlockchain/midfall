import Midfall.Proofs.Coverage.Blocks.Quotient.Reads

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Arms: the frame of an iteration, and the small arms

## Purpose
An iteration of the interpreter is the opcode's fetch and a switch. This file proves once that the
iteration is accepted when the arm of its instruction is (`iter_frame`, `iter_arm`), whatever arms
are printed beside it; and it proves the small arms (template 487–607), one lemma per shape of arm,
each instruction `wfStep` admits. Layer: coverage (SPEC §3, §11).

## Main definitions
* `IterOk`: the iteration of an instruction leads from its bound to the next one.
* `Sq`: the state at the head of an arm.
* `qcheck`: evaluating an arm's check.

## Main statements
* `fetch_acc`, `iter_frame`, `iter_arm`: the frame.
* `neg_ok`, `pop_ok` (`add`, `mul`), `constU8_ok` (`add_const_u8`, `mul_const_u8`), `memU16_ok`
  (`add_mem_u16`, `mul_mem_u16`), `pushMem_ok`, `pushConstU8_ok`: the arms.

## Proof strategy
A small arm is one evaluation of the check at the arm's head (`Acc.of_check`, the macro `qcheck`),
with the payload facts and the word arithmetic in context; `qle` compares the result with the
next bound. A push splits on whether the top is live.

## Assumptions
`At` (all of it from `Qvm.wf`), `QPre` (the start facts).

## References
`Setup.lean`, `Reads.lean`; the arms' text is that of `Midfall/Ir/Blocks/Quotient/Arms.lean`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

/-- **Closing an arm**: the bound is below the check's state when each of its known values is
    known there with the same value and its slots are meaningful there. -/
theorem qle {L : Layout} {ns : List String} {K K' : List (String × U256)} {D D' : DSet}
    {c : Bool} {fl : List String} (hK : ∀ p ∈ K, look K' p.1 = some p.2) (hD : DLe L D D') :
    OLe L (some { ns := ns, K := K, D := D, clean := false, flags := [] })
      (some { ns := ns, K := K', D := D', clean := c, flags := fl }) :=
  ⟨rfl, fun x v hx => by have := hK _ (look_mem hx); exact this, hD, FLe.of_bot rfl rfl⟩

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {nb : NK → List PCode} {F : Fns}
  {ops : List Nat}
  {S0 : SState} {a : QAbs} {i : QInstr}

/-! ### The iteration's frame -/

variable (L cfg prog nb F ops S0 a i) in
/-- **The iteration of `i` at abstract state `a` is accepted**: the check goes from the bound at
    `a` to the bound at `stepAbs a i`, whatever was known besides. -/
abbrev IterOk : Prop :=
  Acc1 (qC L F) none (QBound L cfg prog S0 a)
    (.block (toACodeL (iterPC cfg (qlen prog) (qRom cfg prog) nb ops a i)))
    (QBound L cfg prog S0 (stepAbs a i))

/-- **The state at the head of an arm**: the opcode `op` known, the pc one past it. -/
def Sq (S0 : SState) (a : QAbs) (op : Nat) : SState :=
  { ns := "q_op" :: regs ++ S0.ns,
    K := ("q_op", BitVec.ofNat 256 op) :: Kq cfg prog ⟨a.off + 1, a.depth, a.top⟩,
    D := Dh L cfg prog S0 a.depth, clean := false, flags := [] }

/-- **The fetch is accepted**: from the bound, `let q_op := byte(0, mload(q_pc))` and
    `q_pc := add(q_pc, 1)` lead to the head of the arm. -/
theorem fetch_acc (A : At L cfg prog ops a i) (hP : QPre L cfg S0) :
    Acc (qC L F) none (QBound L cfg prog S0 a)
      [.letE "q_op" (.rom .byte0 (av "q_pc") i.op), .assign "q_pc" (.op2 .add (av "q_pc") (al 1))]
      (Sq (L := L) (cfg := cfg) (prog := prog) S0 a i.op) := by
  have hs := size_pos i
  have ho := A.off
  have hf := byte_ok A.fit S0 a.depth a.off i.op (by omega) (op_lt i)
    ((A.bytes 0 hs).trans (encode_byte0 i))
  have fr := hP.fr
  have hL := A.fit.side
  clear A
  refine Acc.of_check ?_
  simp [ACode.check, checkL, QBound, Kq, regs, AExpr.ok, AExpr.stat, look_cons, bindE, atE,
    bv_add, Op2.eval, setFlag, isFlagE, kset, Layout.varFree, qRom_var, joinO, *]
  refine qle ?_ (DLe.refl _ _)
  simp [Kq, look_cons, Nat.add_assoc]

/-- **An iteration from its arm**: if the instruction's arm is accepted from the head of the arm
    and ends in a state of the arm's scope that knows the registers of `stepAbs a i` and has the
    bound's slots, the whole iteration is accepted from the bound at `a` into the bound at
    `stepAbs a i`. -/
theorem iter_frame (A : At L cfg prog ops a i) (hP : QPre L cfg S0) (T : SState)
    (xs : List String)
    (harm : Acc (qC L F) none (Sq (L := L) (cfg := cfg) (prog := prog) S0 a i.op)
      (toACodeL (qArmPC cfg (qlen prog) (qRom cfg prog) nb a i i.op)) T)
    (hns : T.ns = xs ++ "q_op" :: regs ++ S0.ns)
    (hK : ∀ p ∈ Kq cfg prog (stepAbs a i), look T.K p.1 = some p.2)
    (hD : DLe L (Dh L cfg prog S0 (stepAbs a i).depth) T.D) :
    IterOk L cfg prog nb F ops S0 a i := by
  -- Strategy: the fetch (`fetch_acc`), the switch selects the opcode's arm (`selSw_op`), the arm's
  -- triple; leaving the arm's block drops the arm's names `xs`, leaving the iteration's drops
  -- `q_op`; the registers' values are kept by the filters (they are names of the bound's scope).
  have fr := hP.fr
  let ns1 := "q_op" :: regs ++ S0.ns
  have hsw : Acc1 (qC L F) none (Sq (L := L) (cfg := cfg) (prog := prog) S0 a i.op)
      (.switch (av "q_op") ops.length (ops.getD · 0)
        (fun j => toACodeL (qArmPC cfg (qlen prog) (qRom cfg prog) nb a i (ops.getD j 0))))
      { ns := ns1, K := scopeK ns1 T.K, D := T.D, clean := T.clean, flags := scopeF ns1 T.flags } :=
        by
    refine Acc1.switch_sel (T := T) (v := BitVec.ofNat 256 i.op) (by simp [AExpr.ok, Sq])
      (by simp [AExpr.stat, Sq, look_cons]) ?_ (exitTo_cons (xs := xs) (by simpa [Sq] using hns))
    rw [selSw_op A.opsLt A.op]; exact harm
  have hacc := Acc.append (fetch_acc A hP) (Acc.cons hsw (Acc.nil (SLe.refl _ _)))
  have hex := exitTo_cons (ns := (QBound L cfg prog S0 a).ns) (xs := ["q_op"])
    (S :=
        { ns := ns1, K := scopeK ns1 T.K, D := T.D, clean := T.clean, flags := scopeF ns1 T.flags })
      (by simp [QBound, ns1])
  refine Acc1.weaken (Acc1.block hacc hex) ⟨rfl, ?_, hD, FLe.of_bot rfl rfl⟩
  intro x v hx
  have hm := look_mem hx
  have hxr : x ∈ regs := by
    simp only [QBound, Kq, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
    rcases hm with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> decide
  simp only [look_scopeK, QBound, List.mem_append, hxr, true_or, ite_true, ns1, List.mem_cons,
    or_true]
  exact hK _ hm

/-- **An iteration from one evaluation of its arm**: the arm declares `xs`, and the check's result
    is above the next bound with these names. -/
theorem iter_arm (A : At L cfg prog ops a i) (hP : QPre L cfg S0) (xs : List String)
    (harm : ∃ R, checkL (qC L F) none (Sq (L := L) (cfg := cfg) (prog := prog) S0 a i.op) 0
        (toACodeL (qArmPC cfg (qlen prog) (qRom cfg prog) nb a i i.op)) = .ok R ∧ R.lv = none ∧
      OLe L
        (some
          { ns := xs ++ "q_op" :: regs ++ S0.ns, K := Kq cfg prog (stepAbs a i),
            D := Dh L cfg prog S0 (stepAbs a i).depth, clean := false, flags := [] }) R.nx) :
    IterOk L cfg prog nb F ops S0 a i := by
  refine iter_frame A hP _ xs (Acc.of_check harm) rfl (fun p hp => ?_) (DLe.refl _ _)
  simp only [Kq, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Kq, look_cons]

/-! ### The small arms -/

/-- **Evaluating an arm's check at the arm's head**: unfold the check, the arm, the bound, and
    compute with every fact in context (the read-only reads, the freshness of the arm's names, the
    word arithmetic). -/
macro "qcheck" : tactic => `(tactic| simp [ACode.check, checkL, Sq, Kq, regs,
  AExpr.ok, AExpr.stat, look_cons, bindE, atE, joinO, Except.map,
  stepAbs, qArmPC, negPC_toACode, popPC_toACode, pushMemU16PC_toACode, pushConstU8PC_toACode,
  constU8PC_toACode, memU16PC_toACode, foldArgs, foldSelectorPC_toACode, dIdx, QInstr.op,
  QInstr.size, QAbs.pushD, bv_add, Op2.eval, Op1.eval, Op3.eval, setFlag, isFlagE, skipS, bodyS,
  skipClean, exitBlock, exitTo, kset, slotOk, Layout.isRom, Layout.addr, Layout.varFree,
  qRom_name, qRom_var, b2w, *])

/-- `neg`. -/
theorem neg_ok (A : At L cfg prog ops a .neg) (hP : QPre L cfg S0) :
    IterOk L cfg prog nb F ops S0 a .neg := by
  refine iter_arm A hP [] ?_
  have hr := hP.hr
  have hL := A.fit.side
  clear A
  qcheck
  refine qle ?_ (DLe.refl _ _)
  simp [look_cons]

/-- `add` and `mul`: the spilled word below the top is popped. -/
theorem pop_ok (hi : i = .add ∨ i = .mul) (A : At L cfg prog ops a i) (hP : QPre L cfg S0) :
    IterOk L cfg prog nb F ops S0 a i := by
  refine iter_arm A hP [] ?_
  have ⟨ht, h1⟩ : a.top = true ∧ 1 ≤ a.depth := by
    rcases hi with rfl | rfl <;> simpa [wfStep] using A.wf
  have h := A.fit
  have hd := A.depth
  have hr := hP.hr
  have rs := h.stack
  have hs := hasQ_stack (L := L) (cfg := cfg) (prog := prog) S0 a.depth (a.depth - 1) (by omega)
  have hlt : a.depth - 1 < cfg.nstack := by omega
  have h32 : cfg.stackAddr (qlen prog) + 32 * a.depth < 2 ^ 32 := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
    have := h.small; omega
  have hsub : BitVec.ofNat 256 (cfg.stackAddr (qlen prog) + 32 * a.depth) - BitVec.ofNat 256 32 =
      BitVec.ofNat 256 (cfg.stackAddr (qlen prog) + 32 * (a.depth - 1)) := by
    rw [bv_sub (by omega)]; congr 1; omega
  have hL := A.fit.side
  clear A
  rcases hi with rfl | rfl <;>
  · qcheck
    refine qle ?_ (dle_pop h S0 a.depth hd)
    simp [look_cons]

/-- **The constant operand's two reads are accepted** at the arm's head: its index, one byte, and
    the table's word there. -/
theorem constU8_reads {c : Nat} (A : At L cfg prog ops a i) (h2 : 2 ≤ i.size)
    (hc : cfg.c8 c = true) (he : byteFrom i.encode 1 = UInt8.ofNat c) :
    romOk L (Dh L cfg prog S0 a.depth)
      (BitVec.ofNat 256 (cfg.progAddr + (a.off + 1))) .byte0 c = true ∧
    ∀ d, romOk L (Dh L cfg prog S0 d)
      (BitVec.ofNat 256 cfg.constAddr + BitVec.ofNat 256 c <<< 5) .word (cAt cfg c) = true := by
  simp only [QCfg.c8, Bool.and_eq_true, decide_eq_true_eq] at hc
  have ho := A.off
  refine ⟨byte_ok A.fit S0 a.depth _ c (by omega) hc.2 ((A.bytes 1 h2).trans he), fun d => ?_⟩
  rw [bv_shl, bv_add]
  exact const_ok A.fit S0 d c hc.1

/-- `add_const_u8` and `mul_const_u8`. -/
theorem constU8_ok {c : Nat} (hi : i = .addConstU8 c ∨ i = .mulConstU8 c)
    (A : At L cfg prog ops a i) (hP : QPre L cfg S0) : IterOk L cfg prog nb F ops S0 a i := by
  refine iter_arm A hP ["qconst"] ?_
  have ⟨ht, hc⟩ : a.top = true ∧ cfg.c8 c = true := by
    rcases hi with rfl | rfl <;> simpa [wfStep] using A.wf
  obtain ⟨hq, hk⟩ := constU8_reads (S0 := S0) A
    (by rcases hi with rfl | rfl <;> exact Nat.le_refl _) hc
    (by rcases hi with rfl | rfl <;> rfl)
  have fr := hP.fr
  have hr := hP.hr
  have hL := A.fit.side
  clear A
  rcases hi with rfl | rfl <;>
  · qcheck
    refine qle ?_ (DLe.refl _ _)
    simp [look_cons, Nat.add_assoc]

/-- `add_mem_u16` and `mul_mem_u16`. -/
theorem memU16_ok {p : Nat} (hi : i = .addMemU16 p ∨ i = .mulMemU16 p)
    (A : At L cfg prog ops a i) (hP : QPre L cfg S0) : IterOk L cfg prog nb F ops S0 a i := by
  refine iter_arm A hP ["q_ptr"] ?_
  have ⟨ht, hp⟩ : a.top = true ∧ cfg.dptr (qlen prog) p = true := by
    rcases hi with rfl | rfl <;> simpa [wfStep] using A.wf
  obtain ⟨hp16, hpa, hp3, hdd⟩ := dptr_facts A.fit hP hp
  have hq := A.u16_ok (S0 := S0) (by rcases hi with rfl | rfl <;> exact Nat.le_refl _) hp16
    (by rcases hi with rfl | rfl <;> exact ⟨rfl, rfl⟩)
  have hdd := hdd a.depth
  have fr := hP.fr
  have hr := hP.hr
  have rd := A.fit.dat
  have hL := A.fit.side
  clear A
  rcases hi with rfl | rfl <;>
  · qcheck
    refine qle ?_ (DLe.refl _ _)
    simp [look_cons, Nat.add_assoc]

/-- `push_mem_u16`. -/
theorem pushMem_ok {p : Nat} (A : At L cfg prog ops a (.pushMem p)) (hP : QPre L cfg S0) :
    IterOk L cfg prog nb F ops S0 a (.pushMem p) := by
  refine iter_arm A hP ["q_ptr"] ?_
  have ⟨hp, hsp⟩ : cfg.dptr (qlen prog) p = true ∧ (a.top = false ∨ a.depth < cfg.nstack) := by
    simpa [wfStep] using A.wf
  obtain ⟨hp16, hpa, hp3, hdd⟩ := dptr_facts A.fit hP hp
  have hq := A.u16_ok (S0 := S0) (Nat.le_refl _) hp16 ⟨rfl, rfl⟩
  have fr := hP.fr
  have hr := hP.hr
  have rs := A.fit.stack
  have rd := A.fit.dat
  have hle := dle_spill A.fit S0 a.depth
  have hdd1 := hdd a.depth
  have hdd2 := hle _ _ (hdd (a.depth + 1))
  have hL := A.fit.side
  clear A hdd
  cases ht : a.top
  · qcheck
    refine qle ?_ (DLe.refl _ _)
    simp [look_cons, Nat.add_assoc]
  · have hds : a.depth < cfg.nstack := by simpa [ht] using hsp
    qcheck
    refine qle ?_ hle
    simp [look_cons, Nat.add_assoc, Nat.mul_add]

/-- `push_const_u8`. -/
theorem pushConstU8_ok {c : Nat} (A : At L cfg prog ops a (.pushConstU8 c)) (hP : QPre L cfg S0) :
    IterOk L cfg prog nb F ops S0 a (.pushConstU8 c) := by
  -- Strategy: as `pushMem_ok`; the constant is read after the spill, whose write keeps the slots.
  refine iter_arm A hP ["qconst"] ?_
  have ⟨hc, hsp⟩ : cfg.c8 c = true ∧ (a.top = false ∨ a.depth < cfg.nstack) := by
    simpa [wfStep] using A.wf
  obtain ⟨hq, hk⟩ := constU8_reads (S0 := S0) A (Nat.le_refl _) hc rfl
  have fr := hP.fr
  have hr := hP.hr
  have rs := A.fit.stack
  have hle := dle_spill A.fit S0 a.depth
  have hk1 := hk a.depth
  have hk2 := romOk_mono hle (hk (a.depth + 1))
  have hL := A.fit.side
  clear A hk
  cases ht : a.top
  · qcheck
    refine qle ?_ (DLe.refl _ _)
    simp [look_cons, Nat.add_assoc]
  · have hds : a.depth < cfg.nstack := by simpa [ht] using hsp
    qcheck
    refine qle ?_ hle
    simp [look_cons, Nat.add_assoc, Nat.mul_add]

end

end Midfall.Proofs.Coverage.Qvm
