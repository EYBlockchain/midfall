import Midfall.Proofs.Coverage.Qvm.Ma7Groups

/-!
# Midfall.Proofs.Coverage.Qvm.Ma7: acceptance of `modarith7`

## Purpose
The check accepts the `modarith7` arm (template 889–1052) for every instruction `Qvm.wf` admits:
the header (flags, condition pointer, seed, the counts word, the spill), the five block groups
(`Ma7Groups.lean`), the condition and the push.

## Main definitions
* `m7check`: evaluating a straight-line part of the arm by the check.

## Main statements
* `hdr_counts`, `hdr_cond`, `hdr_seed`: the header's payload facts.
* `pre_ok`, `post_ok`: the header and the tail of the arm.
* `modarith7_ok`: the iteration of a `modarith7`.

## Proof strategy
The straight-line parts are evaluated by the check itself (`Acc.of_check`, `simp`), with the
payload facts (`Ma7Bytes.lean`) given as rewrite rules on the folded operators (`Op2.eval` is
not unfolded, so a fact about `byte(0, w)` matches as stated).

## Assumptions
`Ma7At` (all of it from `Qvm.wf`) and the start facts `QPre`.

## References
`Arms.lean` (the frame `iter_frame`), `Ma7Groups.lean`, `Ma7Bytes.lean`.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul

section
variable {cfg : QCfg} {prog : List QInstr} {nb : NK → List ACode} {S0 : SState} {a : QAbs}
  {m : MA7}

/-- **Evaluating a part of `modarith7` by the check**: as `qcheck`, but with `Op2.eval` folded
    except for `add` (the payload facts in context are stated on the folded operators). -/
macro "m7check" : tactic => `(tactic| simp [ACode.check, checkL, Sq, Kq, SX, KM, nsM, regs,
  AExpr.ok, AExpr.stat, qC, look_cons, bindE, atE, joinO, Except.map, ev_add, bv_add, setFlag,
  isFlagE, skipS, bodyS, skipClean, exitBlock, exitTo, kset, slotOk, Layout.isRom, Layout.addr,
  Layout.varFree, qrom, qRom, b2w, ma7Pre, ma7Post, constRead, dIdx, MA7.kCounts,
  Option.isSome, Nat.add_assoc, *])

/-- `and(flags, 1)` and `and(flags, 2)`: the condition and seed bits. -/
theorem flags_bits (m : MA7) :
    Op2.and.eval (BitVec.ofNat 256 m.flags) (BitVec.ofNat 256 1) =
      BitVec.ofNat 256 (if m.cond.isSome then 1 else 0) ∧
    Op2.and.eval (BitVec.ofNat 256 m.flags) (BitVec.ofNat 256 2) =
      BitVec.ofNat 256 (if m.seed.isSome then 2 else 0) := by
  cases hc : m.cond <;> cases hs : m.seed <;>
    simp only [MA7.flags, hc, hs, Option.isSome, ite_true, ite_false, Bool.false_eq_true] <;>
    constructor <;> decide

/-! ### The header's payload facts -/

/-- The header is inside the instruction. -/
theorem hdr_le (m : MA7) : 1 + m.head.length ≤ (QInstr.modarith7 m).size := by
  simp only [QInstr.size, MA7.encode, List.length_append]; omega

/-- **The five counts** (template 928–934): byte `t` of the counts word is the count of group
    `t`. -/
theorem hdr_counts (A : Ma7At cfg prog a m) : m.kCounts a.off < qlen prog ∧ ∀ t, t < 5 →
    Op2.byte.eval (BitVec.ofNat 256 t)
      (BitVec.ofNat 256 (wAt cfg (cfg.romBytes prog) (m.kCounts a.off))) =
      BitVec.ofNat 256 ([m.lin.length, m.rows.length, m.pairs.length, m.mems.length,
        m.prods.length].getD t 0) := by
  obtain ⟨-, -, ⟨h1, h2, h3, h4, h5⟩, -⟩ := MA7.ok_parts A.ok
  have hs := hdr_le m
  have ho := A.off
  have hh := MA7.head_length m
  refine ⟨by simp only [MA7.kCounts]; omega, fun t ht => fld8 (by omega) ?_ ?_⟩
  · have : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simpa
  · rw [← ma7_counts m t ht, ← A.bytes _ (by omega)]
    congr 1; simp only [MA7.kCounts]; omega

/-- **The condition pointer's read** (template 918), when present. -/
theorem hdr_cond (A : Ma7At cfg prog a m) (S0 : SState) {p : Nat} (hp : m.cond = some p) :
    romOk (qLayout cfg prog) (Dh cfg prog S0 a.depth)
      (BitVec.ofNat 256 (cfg.progAddr + (a.off + 2))) (.top 2) p = true := by
  have hs := hdr_le m
  have ho := A.off
  have hh := MA7.head_length m
  simp only [hp, Option.isSome, ite_true] at hh
  have hd := (MA7.ok_parts A.ok).1
  simp only [hp, QCfg.dptr, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨-, hy, -⟩ := ma7_head_bytes m
  exact top2_ok A.fit S0 a.depth (a.off + 2) p (by omega) hd.1.1.1
    ((A.bytes 2 (by omega)).trans (hy p hp).1) ((A.bytes 3 (by omega)).trans (hy p hp).2)

/-- **The seed's reads** (template 926–928), when present: its index, and the constant. -/
theorem hdr_seed (A : Ma7At cfg prog a m) (S0 : SState) {c : Nat} (hc : m.seed = some c) :
    romOk (qLayout cfg prog) (Dh cfg prog S0 a.depth) (BitVec.ofNat 256 (cfg.progAddr +
        (a.off + (2 + if m.cond.isSome then 2 else 0)))) .byte0 c = true ∧
    romOk (qLayout cfg prog) (Dh cfg prog S0 a.depth) (BitVec.ofNat 256 (cfg.constAddr + c * 32))
        .word (cAt cfg c) = true ∧
    Op2.add.eval (BitVec.ofNat 256 cfg.constAddr) (Op2.shl.eval (BitVec.ofNat 256 5)
        (BitVec.ofNat 256 c)) = BitVec.ofNat 256 (cfg.constAddr + c * 32) := by
  have hs := hdr_le m
  have ho := A.off
  have hh := MA7.head_length m
  simp only [hc, Option.isSome_some, ite_true] at hh
  have hd := (MA7.ok_parts A.ok).2.1
  simp only [hc, QCfg.c8, Bool.and_eq_true, decide_eq_true_eq] at hd
  obtain ⟨-, -, hy⟩ := ma7_head_bytes m
  refine ⟨byte_ok A.fit S0 a.depth _ c (by omega) hd.2 ((A.bytes _ (by omega)).trans (hy c hc)),
    const_ok A.fit S0 a.depth c hd.1, ?_⟩
  simp only [Op2.eval, toNat_ofNat_small (show 5 < 2 ^ 32 by decide)]
  rw [bv_shl, bv_add]

/-! ### The header and the tail -/

set_option hygiene false in
/-- **Closing a case of the header**: split on the live top, evaluate, compare with the middle
    bound (the spill's slot by `dle_spill`, in context as `hle`). -/
macro "pre_close" : tactic => `(tactic| (
  cases htop : a.top
  · m7check
    refine qle ?_ (by simp only [QAbs.pushD, htop]; exact DLe.refl _ _)
    simp [KM, look_cons, MA7.kLin, MA7.kCounts, hcq, hsq, MA7.flags, htop, QAbs.pushD,
      Nat.add_assoc]
  · have hds : a.depth < cfg.nstack := by simpa [htop] using hsp
    m7check
    refine qle ?_ (by simpa only [QAbs.pushD, htop, ite_true] using hle)
    simp [KM, look_cons, MA7.kLin, MA7.kCounts, hcq, hsq, MA7.flags, htop, QAbs.pushD,
      Nat.add_assoc, Nat.mul_add]))

/-- **The header of `modarith7` is accepted** (template 904–938): from the head of the arm to the
    middle bound with `q_pc` at the `LIN7` group, through the flags, the optional condition
    pointer and seed, the counts word and the spill. -/
theorem pre_ok (A : Ma7At cfg prog a m) (hP : QPre cfg prog S0) :
    Acc (qC cfg prog) none (Sq (cfg := cfg) (prog := prog) S0 a 0x21)
      (ma7Pre cfg (cfg.romBytes prog) a.off a.depth m) (SM cfg prog S0 a m (m.kLin a.off)) := by
  -- Strategy: the payload facts above, then a split on the two flags and the live top, and in
  -- each case the check evaluates the header.
  have hs := hdr_le m
  have ho := A.off
  have hsp := A.spill
  have hh := MA7.head_length m
  have hfl : m.flags < 4 := by simp only [MA7.flags]; split <;> split <;> omega
  have hF := byte_ok A.fit S0 a.depth (a.off + 1) m.flags (by omega) (by omega)
    ((A.bytes 1 (by omega)).trans (ma7_head_bytes m).1)
  obtain ⟨hkc, hcnt⟩ := hdr_counts A
  have hW := word_ok A.fit A.tail S0 a.depth (m.kCounts a.off) hkc
  have hc0 := hcnt 0 (by decide)
  have hc1 := hcnt 1 (by decide)
  have hc2 := hcnt 2 (by decide)
  have hc3 := hcnt 3 (by decide)
  have hc4 := hcnt 4 (by decide)
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hc0 hc1 hc2 hc3 hc4
  obtain ⟨hb1, hb2⟩ := flags_bits m
  have fr := hP.fr
  have hr := hP.hr
  have rs := qreg_stack A.fit
  have hle := dle_spill A.fit S0 a.depth
  have hC := fun p => hdr_cond A S0 (p := p)
  have hS := fun c => hdr_seed A S0 (c := c)
  clear hcnt hs ho hh hkc A
  refine Acc.of_check (OMono.empty _) ?_
  rcases hcq : m.cond with _ | p <;> rcases hsq : m.seed with _ | c
  all_goals
    simp only [MA7.kCounts, hcq, hsq, Option.isSome, ite_true, ite_false, Bool.false_eq_true,
      Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at hW hc0 hc1 hc2 hc3 hc4 hb1 hb2 ⊢
  -- The four cases of the flags; in each, the live top or not.
  rotate_left 1
  · obtain ⟨hs1, hs2, hs3⟩ := hS c hsq
    simp only [hcq, Option.isSome, ite_false, Bool.false_eq_true, Nat.reduceAdd] at hs1
    pre_close
  · have hc1' := hC p hcq
    pre_close
  · obtain ⟨hs1, hs2, hs3⟩ := hS c hsq
    have hc1' := hC p hcq
    simp only [hcq, Option.isSome, ite_true, Nat.reduceAdd] at hs1
    pre_close
  · pre_close

/-- **The tail of `modarith7` is accepted** (template 1038–1051): the optional condition word, the
    push; the end state knows the registers of the next iteration's head. -/
theorem post_ok (A : Ma7At cfg prog a m) (hP : QPre cfg prog S0) :
    Acc (qC cfg prog) none (SM cfg prog S0 a m (a.off + (QInstr.modarith7 m).size))
      (ma7Post cfg (qlen prog) m)
      ⟨nsM S0, Kq cfg prog (stepAbs a (.modarith7 m)), Dh cfg prog S0 a.pushD, false, []⟩ := by
  -- Strategy: the three statements are evaluated by the check, split on the condition.
  have hcd := (MA7.ok_parts A.ok).1
  obtain ⟨hb1, -⟩ := flags_bits m
  have fr := hP.fr
  have hr := hP.hr
  have rd := qreg_data A.fit
  refine Acc.of_check (OMono.empty _) ?_
  rcases hcq : m.cond with _ | p
  · simp only [hcq, Option.isSome, ite_false, Bool.false_eq_true] at hb1
    m7check
    refine qle ?_ (DLe.refl _ _)
    simp [stepAbs, look_cons]
  · have hcp : cfg.dptr (qlen prog) p = true := by simpa [hcq] using hcd
    simp only [QCfg.dptr, Bool.and_eq_true, decide_eq_true_eq] at hcp
    obtain ⟨⟨⟨hp16, hp1⟩, hp2⟩, hp3⟩ := hcp
    have hpa : cfg.dataAddr (qlen prog) + 32 * ((p - cfg.dataAddr (qlen prog)) / 32) = p := by
      omega
    have hdd := hasQ_data A.fit hP a.pushD _ hp3
    simp only [hcq, Option.isSome, ite_true] at hb1
    m7check
    refine qle ?_ (DLe.refl _ _)
    simp [stepAbs, look_cons]

/-- **The `modarith7` iteration is accepted** for every instruction `Qvm.wf` admits: the header,
    the five groups, the tail, in the iteration's frame (`iter_frame`). -/
theorem modarith7_ok (A : Ma7At cfg prog a m) (hP : QPre cfg prog S0) :
    Acc1 (qC cfg prog) none (QBound cfg prog S0 a)
      (.block (iterBody cfg (qlen prog) (cfg.romBytes prog) nb a (.modarith7 m)))
      (QBound cfg prog S0 (stepAbs a (.modarith7 m))) := by
  refine iter_frame A.fit S0 hP a (.modarith7 m) A.off A.bytes _ ["q_product_count",
    "q_mem_count", "q_pairwise_count", "q_row_count", "q_lin_count", "q_counts_word", "q_acc",
    "q_cond_ptr", "q_flags"] (Acc.append (Acc.append (pre_ok A hP) (groups_ok A hP)) (post_ok A hP))
    (by simp [nsM]) ?_ (DLe.refl _ _)
  intro p hp
  simp only [Kq, stepAbs, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Kq, stepAbs, look_cons]

end

end Midfall.Proofs.Coverage.Qvm
