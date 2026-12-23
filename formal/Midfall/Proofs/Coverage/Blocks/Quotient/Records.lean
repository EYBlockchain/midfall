import Midfall.Proofs.Coverage.Blocks.Quotient.Record
import Midfall.Proofs.Coverage.Blocks.Quotient.Arms

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Records: the arms made of records are accepted

## Purpose
The check accepts one iteration of each arm of `Ir/Blocks/Quotient/Records.lean`, at any state the
bound describes, for any operands `wfStep` accepts. None of these arms is in the deployed Nightfall
contract; other recorded circuits use them. Layer: coverage (SPEC §3).

## Main definitions
* `KQ`: the known values at the head of an arm, as a function of the program counter.

## Main statements
* `mid_Q`: the head of an arm keeps what its records need (`Mid`), with the accumulator `q_top`.
* `fused_ok`: an arm that is one record added to the top.
* `addConstMem_ok`: `add_mul_const_u8_mem_u16`; `addProd_ok`: `add_mul_mem_mem`;
  `run_ok`: `run_add_mul_mem_mem_const_u8`; `lin7_ok`: `lin7`.

## Proof strategy
A fused addition is `record_ok` (`Record.lean`) from the head of the arm; `lin7` is `counted_ok`
(`Mid.lean`) between two pieces that the check evaluates, and a run is
`cursor_ok` after one such piece (`runPre_ok`). `iter_frame` (`Arms.lean`) makes an iteration of it.
What is left per arm is its fields, from the instruction's bytes, and the reads of its term.

## Assumptions
`At`: a well-formed instruction in the program; `QPre`.

## References
Template `QuotientNumeratorBlock.yul` lines 632–644 (`0x13`), 647–656 (`0x14`), 659–683
(`0x15`), 771–801 (`0x1c`); SPEC §18.10.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {nb : NK → List PCode} {F : Fns}
  {ops : List Nat}
  {S0 : SState} {a : QAbs} {i : QInstr}

/-! ### The head of an arm -/

variable (cfg prog) in
/-- The known values at the head of an arm of opcode `o`, with `q_pc` at program byte `pc`. -/
def KQ (a : QAbs) (o pc : Nat) : List (String × U256) :=
  ("q_op", BitVec.ofNat 256 o) :: Kq cfg prog ⟨pc, a.depth, a.top⟩

/-- **The head of an arm keeps what records need**, with `q_top` as the accumulator. -/
theorem mid_Q (hP : QPre L cfg S0) (o : Nat) :
    Mid cfg prog "q_top" ("q_op" :: regs ++ S0.ns) (KQ cfg prog a o) := by
  refine ⟨fun pc p hp => ?_, fun pc pc' x hx => ?_, fun pc => by simp [KQ, Kq, look_cons],
    fun pc => by simp [KQ, Kq, look_cons], by simp [regs, hP.hr]⟩
  · simp only [KQ, Kq, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [regs, KQ, Kq, look_cons]
  · simp only [KQ, Kq, look_cons, ite_eq_right (Ne.symm hx)]

/-- **An arm that adds one record to the top is accepted**: its record of `w` bytes, with the fields
    `fs`, is the whole operand (`habs`), and its term is accepted wherever the fields are known
    (`htm`, as in `record_ok`). -/
theorem fused_ok (A : At L cfg prog ops a i) (hP : QPre L cfg S0)
    (fs : List (String × Fld × Nat)) {w : Nat} {adv t : PExpr} (hadv : adv.toAExpr = al w)
    (harm : toACodeL (qArmPC cfg (qlen prog) (qRom cfg prog) nb a i i.op) =
      toACodeL (recReadPC cfg (qRom cfg prog) (a.off + 1) (fs.map fun f => (f.1, f.2.1)) adv ++
        [accToPC "q_top" t]))
    (hw : 0 < w) (hsz : i.size = 1 + w) (habs : stepAbs a i = ⟨a.off + i.size, a.depth, a.top⟩)
    (hf : ∀ f ∈ fs, FldAt cfg prog (a.off + 1) f.2.2 f.2.1)
    (hn : ("q_word" :: fs.map (·.1)).Nodup)
    (hfr : ∀ x ∈ "q_word" :: fs.map (·.1), x ∉ "q_op" :: regs ++ S0.ns ∧ x ≠ "vk")
    (htm : ∀ T : SState, T.D = Dh L cfg prog S0 a.depth → (∀ x ∈ "q_op" :: regs ++ S0.ns, x ∈ T.ns)
      →
      look T.K "q_const_mptr" = some (BitVec.ofNat 256 cfg.constAddr) →
      (∀ f ∈ fs, f.1 ∈ T.ns ∧ look T.K f.1 = some (BitVec.ofNat 256 f.2.2)) →
      t.toAExpr.ok L T = true) :
    IterOk L cfg prog nb F ops S0 a i := by
  -- Strategy: `record_ok` from the head of the arm; `q_pc` ends at the next instruction, and no
  -- field has a register's name, so the registers are known as before.
  have M := mid_Q (prog := prog) (a := a) hP i.op
  have ho := A.off
  refine iter_frame A hP _ (List.map Prod.fst (fldVals [("q_word",
    BitVec.ofNat 256 (wAt cfg (qRom cfg prog) (a.off + 1)))] fs)) (by
    rw [harm]; exact record_ok M A.fit A.tail (by omega) fs hadv hf hn hfr htm)
    (by simp [decls, SB]) (fun p hp => ?_) (by rw [habs]; exact DLe.refl _ _)
  rw [habs] at hp
  obtain ⟨h1, -, h3⟩ := M.keys (a.off + i.size) p (List.mem_cons_of_mem _ hp)
  have hx : p.1 ∉ "q_word" :: fs.map (·.1) := fun hx => (hfr _ hx).1 h1
  simp only [List.mem_cons, not_or] at hx
  simp only [decls, SB, List.cons_append, look_cons]
  split
  · rename_i e
    rw [← h3, ← e, M.pcv, hsz, Nat.add_assoc]
  · rename_i e
    rw [look_fldVals _ _ _ hx.2, List.cons_append, look_cons, ite_eq_right (Ne.symm hx.1),
      List.nil_append, M.only (a.off + i.size) (a.off + 1) _ (Ne.symm e)]
    exact h3

/-! ### The arms -/

/-- `add_mul_const_u8_mem_u16`. -/
theorem addConstMem_ok {p c : Nat} (A : At L cfg prog ops a (.addConstMem p c))
    (hP : QPre L cfg S0) : IterOk L cfg prog nb F ops S0 a (.addConstMem p c) := by
  obtain ⟨-, hp, hc⟩ : a.top = true ∧ cfg.dptr (qlen prog) p = true ∧ cfg.c8 c = true := by
    simpa [wfStep] using A.wf
  have H := fun s hs => A.bytes (1 + s) (Nat.add_lt_add_left (m := 3) hs 1)
  simp only [← Nat.add_assoc] at H
  have fr := hP.fr
  refine fused_ok A hP [("q_ptr", .w 0, p), ("qconst", .b 2, c)] (w := 3) rfl rfl (by decide) rfl
    rfl ?_ (by simp) (by simp [regs, fr]) fun T hD hs hk hf => ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨by decide, (dptr_facts A.fit hP hp).1, H 0 (by decide), H 1 (by decide)⟩, by decide,
      c8_lt hc, H 2 (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
    exact mul_ok (load_ok A.fit hP hD hp hf.1.1 hf.1.2)
      (constRead_ok A.fit hD hc hf.2.1 (hs _ (by simp [regs])) hf.2.2 hk) (hs _ (by simp [hP.hr]))

/-- `add_mul_mem_mem`. -/
theorem addProd_ok {p q : Nat} (A : At L cfg prog ops a (.addProd p q))
    (hP : QPre L cfg S0) : IterOk L cfg prog nb F ops S0 a (.addProd p q) := by
  obtain ⟨-, hp, hq⟩ : a.top = true ∧ cfg.dptr (qlen prog) p = true ∧
      cfg.dptr (qlen prog) q = true := by simpa [wfStep] using A.wf
  have H := fun s hs => A.bytes (1 + s) (Nat.add_lt_add_left (m := 4) hs 1)
  simp only [← Nat.add_assoc] at H
  have fr := hP.fr
  refine fused_ok A hP [("q_lhs", .w 0, p), ("q_rhs", .w 2, q)] (w := 4) (adv := ph 4) rfl rfl
    (by decide) rfl rfl ?_ (by simp) (by simp [regs, fr]) fun T hD hs hk hf => ?_
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨by decide, (dptr_facts A.fit hP hp).1, H 0 (by decide), H 1 (by decide)⟩, by decide,
      (dptr_facts A.fit hP hq).1, H 2 (by decide), H 3 (by decide)⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
    exact mul_ok (load_ok A.fit hP hD hp hf.1.1 hf.1.2) (load_ok A.fit hP hD hq hf.2.1 hf.2.2)
      (hs _ (by simp [hP.hr]))

/-- **What a run does before its loop is accepted**: the number of terms is read, and the end of the
    terms computed; both are known from then on. -/
theorem runPre_ok {n k' : Nat} (h : Fit L cfg prog) (hP : QPre L cfg S0)
    (hr : romOk L (Dh L cfg prog S0 a.depth)
      (BitVec.ofNat 256 (cfg.progAddr + (a.off + 1))) (.top 2) n = true)
    (hk : k' = a.off + 3 + 5 * n) :
    Acc (qC L F) none (Sq (L := L) (cfg := cfg) (prog := prog) S0 a 0x15)
      [.letE "q_count" (.rom (.top 2) (av "q_pc") n), .assign "q_pc" (aadd (av "q_pc") (al 2)),
       .letE "q_run_end" (aadd (av "q_pc") (.op2 .mul (av "q_count") (al 5)))]
      (SB L cfg prog S0 ("q_run_end" :: "q_count" :: "q_op" :: regs ++ S0.ns)
        (fun pc => ("q_run_end", BitVec.ofNat 256 (cfg.progAddr + k')) ::
          ("q_count", BitVec.ofNat 256 n) :: KQ cfg prog a 0x15 pc) a.depth (a.off + 3)) := by
  have fr := hP.fr
  have hm : BitVec.ofNat 256 n * 5#256 = BitVec.ofNat 256 (5 * n) := by
    rw [Nat.mul_comm, BitVec.ofNat_mul]
  have hL := h.side
  subst hk
  refine Acc.of_check ?_
  simp only [SB, KQ]
  qcheck
  refine qle ?_ (DLe.refl _ _)
  simp [look_cons, Nat.add_assoc]

/-- `run_add_mul_mem_mem_const_u8`. -/
theorem run_ok {ts : List (Nat × Nat × Nat)} (A : At L cfg prog ops a (.runProdConst ts))
    (hP : QPre L cfg S0) : IterOk L cfg prog nb F ops S0 a (.runProdConst ts) := by
  -- Strategy: the count and the end of the terms (`runPre_ok`); the loop is `cursor_ok` over the
  -- terms, each `product_ok`, whose bytes are those of the term in the instruction.
  have hw := A.wf
  simp only [wfStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hw
  obtain ⟨-, hn, hts⟩ := hw
  have hl : (QInstr.runProdConst ts).size = 5 * ts.length + 3 := by
    rw [QInstr.size, length_flatMap_const _ _ 5 fun _ _ => rfl]
  have ho := A.off
  have fr := hP.fr
  rw [hl] at ho
  have hcnt := top2_ok A.fit S0 a.depth (a.off + 1) ts.length (by omega) hn
    (A.bytes 1 (by omega)) (A.bytes 2 (by omega))
  have M := ((mid_Q (prog := prog) (a := a) hP 0x15).cons (x := "q_count")
      (BitVec.ofNat 256 ts.length)
    (by simp [regs, fr])).cons (x := "q_run_end")
      (BitVec.ofNat 256 (cfg.progAddr + (a.off + 3 + 5 * ts.length))) (by simp [regs, fr])
  have hb : cfg.progAddr + (a.off + 3 + 5 * ts.length) < 2 ^ 256 := by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := qaddrs (cfg := cfg) (prog := prog)
    have := A.fit.small; omega
  have hloop := cursor_ok (F := F) (S0 := S0) (d := a.depth) (n := ts.length) (fmt := .lineSp)
    (e := "q_run_end")
    (body := fun j => runItemPC cfg (qlen prog) (qRom cfg prog) (a.off + 3 + 5 * j)
      (ts.getD j (0, 0, 0))) M 5 (a.off + 3) (by decide) hb (fun _ => by simp [look_cons])
    (fun _ => erase_same (by
      simp [emitL, ACode.emit, AExpr.toYul, runItemPC_toACode, constReadPX_toAExpr])) fun j hj => by
      obtain ⟨⟨hp, hq⟩, hc⟩ := by
        simpa only [Bool.and_eq_true] using hts _ (getD_mem hj (0, 0, 0)).2
      have H : ∀ s, s < 5 → pbyte cfg prog (a.off + 3 + 5 * j + s) =
          byteFrom (prodItem (ts.getD j (0, 0, 0))) s := fun s hs => by
        have h := byteFrom_flatMap ts prodItem 5 (fun _ _ => rfl) j s hj hs []
        rw [List.append_nil, ← (getD_mem hj (0, 0, 0)).1] at h
        rw [← h]
        exact (congrArg (pbyte cfg prog) (by omega)).trans (A.bytes (5 * j + s + 3) (by omega))
      generalize ts.getD j (0, 0, 0) = t at hp hq hc H
      refine product_ok (t := (t.2.2, t.1, t.2.1)) M A.fit A.tail hP (by omega) hc hp hq
        [("q_lhs", .w 0, t.1), ("q_rhs", .w 2, t.2.1), ("qconst", .b 4, t.2.2)] ?_ (by simp)
        (by simp [regs, fr]) (jc := .b 4) (jl := .w 0) (jr := .w 2) (by simp) (by simp) (by simp)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨⟨by decide, (dptr_facts A.fit hP hp).1, H 0 (by decide), H 1 (by decide)⟩,
        ⟨by decide, (dptr_facts A.fit hP hq).1, H 2 (by decide), H 3 (by decide)⟩,
        by decide, c8_lt hc, H 4 (by decide)⟩
  refine iter_frame A hP _ ["q_run_end", "q_count"] (Acc.append (runPre_ok A.fit hP hcnt rfl)
    (Acc.cons hloop (Acc.nil (SLe.refl _ _)))) rfl (fun p hp => ?_) (DLe.refl _ _)
  simp only [Kq, stepAbs, hl, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [SB, KQ, Kq, look_cons, Nat.add_assoc, Nat.add_comm 3]

/-- **The state in the middle of `lin7`**, `q_pc` at program byte `pc`: the accumulator declared,
    the top spilled. -/
abbrev SL (L : Layout) (cfg : QCfg) (prog : List QInstr) (S0 : SState) (a : QAbs) (pc : Nat) :
    SState :=
  SB L cfg prog S0 ("q_acc" :: "q_op" :: regs ++ S0.ns) (KQ cfg prog ⟨0, a.pushD, a.top⟩ 0x1c)
    a.pushD pc

/-- **What `lin7` does before its loop is accepted**: the spill of a live top, `let q_acc := 0`. -/
theorem lin7Pre_ok {ts : List (Nat × Nat)} (A : At L cfg prog ops a (.lin7 ts))
    (hP : QPre L cfg S0) (hsp : a.top = false ∨ a.depth < cfg.nstack) :
    Acc (qC L F) none (Sq (L := L) (cfg := cfg) (prog := prog) S0 a 0x1c)
      (toACodeL (lin7PrePC a.depth)) (SL L cfg prog S0 a (a.off + 1)) := by
  have fr := hP.fr
  have rs := A.fit.stack
  have hle := dle_spill A.fit S0 a.depth
  have hL := A.fit.side
  clear A
  refine Acc.of_check ?_
  simp only [lin7PrePC, prePC, toACodeL, PCode.toACode, spillPC, PExpr.toAExpr, SB, KQ]
  cases ht : a.top
  · qcheck
    refine qle ?_ (DLe.refl _ _)
    simp [look_cons]
  · have hds : a.depth < cfg.nstack := by simpa [ht] using hsp
    qcheck
    refine qle ?_ hle
    simp [look_cons, Nat.add_assoc, Nat.mul_add]

/-- `lin7`. -/
theorem lin7_ok {ts : List (Nat × Nat)} (A : At L cfg prog ops a (.lin7 ts))
    (hP : QPre L cfg S0) : IterOk L cfg prog nb F ops S0 a (.lin7 ts) := by
  -- Strategy: the spill and the accumulator (`lin7Pre_ok`); the loop is `counted_ok` over the seven
  -- records, each `linear_ok`; the push is evaluated.
  have hw := A.wf
  simp only [wfStep, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hw
  obtain ⟨⟨h7, hts⟩, hsp⟩ := hw
  have hl := linBytes_length ts h7
  have ho := A.off
  have fr := hP.fr
  have hL := A.fit.side
  have M : Mid cfg prog "q_acc" _ (KQ cfg prog ⟨0, a.pushD, a.top⟩ 0x1c) :=
    (mid_Q (prog := prog) (a := ⟨0, a.pushD, a.top⟩) hP 0x1c).newAcc (x := "q_acc")
      (by simp [regs, fr])
      (by decide)
  have hrec : ∀ j, j < 7 → Rec3 cfg prog (a.off + 1 + 3 * j) (ts.getD j (0, 0)) := fun j hj => by
    simp only [QInstr.size, hl] at ho
    refine ⟨by omega, hts _ (getD_mem (by omega) _).2, fun s hs => ?_⟩
    have h := A.bytes (3 * j + s + 1) (by simp only [QInstr.size]; omega)
    rw [← linBytes_byte ts j s (by omega) hs]
    exact (congrArg (pbyte cfg prog) (by omega)).trans h
  have hloop := counted_ok (F := F) M A.fit (S0 := S0) (d := a.pushD) 3 (a.off + 1) (i := "q_i")
    (bound := pd 7) (body := fun j => term3PC cfg (qRom cfg prog) (a.off + 1 + 3 * j) "q_ptr" ++
      [accAddPC (linTermPX cfg (qlen prog) (ts.getD j (0, 0)))]) (n := 7)
    (by simp [regs, fr]) (by decide) (by decide) (Or.inl rfl) (by same_yul) fun j hj =>
      linear_ok (M.cons _ (by simp [regs, fr])) A.fit A.tail hP (hrec j hj) (by simp [regs, fr])
  have hoff : a.off + 1 + 3 * 7 = a.off + (QInstr.lin7 ts).size := by
    simp only [QInstr.size, hl]
  rw [hoff] at hloop
  refine iter_frame A hP
    { ns := "q_acc" :: "q_op" :: regs ++ S0.ns, K := Kq cfg prog (stepAbs a (.lin7 ts)),
      D := Dh L cfg prog S0 a.pushD, clean := false, flags := [] } ["q_acc"]
    (Acc.append (lin7Pre_ok A hP hsp)
      (Acc.cons hloop (Acc.of_check ?_))) rfl (fun p hp => ?_) (DLe.refl _ _)
  · clear hrec hloop A
    simp only [toACodeL, PCode.toACode, PExpr.toAExpr, SB, KQ]
    qcheck
    refine qle ?_ (DLe.refl _ _)
    simp [look_cons]
  · simp only [Kq, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Kq, look_cons]

end

end Midfall.Proofs.Coverage.Qvm
