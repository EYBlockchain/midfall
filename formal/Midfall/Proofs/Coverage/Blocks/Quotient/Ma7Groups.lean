import Midfall.Proofs.Coverage.Blocks.Quotient.Record
import Midfall.Proofs.Coverage.Blocks.Quotient.Ma7Bytes

/-!
# Midfall.Proofs.Coverage.Blocks.Quotient.Ma7Groups: the loop groups of `modarith7` are accepted

## Purpose
The check accepts each of the five block groups of `modarith7` (template 943–1035), for every
number of records below 256: `LIN7`, `BILIN7_ROW`, the extra linear terms and the extra products,
and `BILIN7_PAIRWISE` for zero blocks only (`Qvm.wf` rejects it otherwise).

## Main definitions
* `nsM`, `KM`, `SM`: the scope, the known values and the bound in the middle of the arm.

## Main statements
* `mid_M`: the middle of the arm keeps what its loops need (`Mid`).
* `lin_ok`, `row_ok`, `mem_ok`, `prod_ok`, `pair_ok`: the groups.
* `groups_ok`: the five in sequence.

## Proof strategy
Each group is `counted_ok` (`Mid.lean`) over its records; each record is `recordB_ok` over its
fields and its term (`Record.lean`). What is left here is, per group, where its bytes are
(`Ma7Bytes.lean`) and which reads its term makes.

## Assumptions
`Ma7At`: a well-formed `modarith7` in the program (all of it from `Qvm.wf`); `QPre`.

## References
`Midfall/Ir/Blocks/Quotient/Modarith7.lean` (`linGroupPC` and the others), SPEC §18.10.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul Midfall.Proofs.Quotient

/-! ### The middle of `modarith7` -/

section
variable {L : Layout} {cfg : QCfg} {prog : List QInstr} {F : Fns} {S0 : SState} {a : QAbs} {m : MA7}

/-- **The scope in the middle of `modarith7`**: the arm's nine names, the opcode, the registers,
    the start state's. -/
def nsM (S0 : SState) : List String :=
  ["q_product_count", "q_mem_count", "q_pairwise_count", "q_row_count", "q_lin_count",
    "q_counts_word", "q_acc", "q_cond_ptr", "q_flags", "q_op"] ++ regs ++ S0.ns

variable (cfg prog) in
/-- **The known values in the middle of `modarith7`**, `q_pc` at program byte `pc`: the counts, the
    flags, the condition pointer, the opcode, and the registers after the spill (`q_has_top`
    unchanged, `q_top` and `q_acc` unknown). -/
def KM (a : QAbs) (m : MA7) (pc : Nat) : List (String × U256) :=
  [("q_pc", BitVec.ofNat 256 (cfg.progAddr + pc)),
   ("q_lin_count", BitVec.ofNat 256 m.lin.length),
   ("q_row_count", BitVec.ofNat 256 m.rows.length),
   ("q_pairwise_count", BitVec.ofNat 256 m.pairs.length),
   ("q_mem_count", BitVec.ofNat 256 m.mems.length),
   ("q_product_count", BitVec.ofNat 256 m.prods.length), ("q_flags", BitVec.ofNat 256 m.flags),
   ("q_cond_ptr", BitVec.ofNat 256 (m.cond.getD 0)), ("q_op", BitVec.ofNat 256 0x21),
   ("q_has_top", BitVec.ofNat 256 a.top.toNat),
   ("q_sp", BitVec.ofNat 256 (cfg.stackAddr (qlen prog) + 32 * a.pushD)),
   ("q_end", BitVec.ofNat 256 (cfg.progAddr + qlen prog)),
   ("q_program_mptr", BitVec.ofNat 256 cfg.progAddr),
   ("q_const_mptr", BitVec.ofNat 256 cfg.constAddr)]

variable (L cfg prog) in
/-- **The bound in the middle of `modarith7`**, `q_pc` at program byte `pc`. -/
abbrev SM (S0 : SState) (a : QAbs) (m : MA7) (pc : Nat) : SState :=
  SB L cfg prog S0 (nsM S0) (KM cfg prog a m) a.pushD pc

/-- The middle of the arm keeps what its loops need. -/
theorem mid_M (hP : QPre L cfg S0) : Mid cfg prog "q_acc" (nsM S0) (KM cfg prog a m) := by
  refine ⟨fun pc p hp => ?_, fun pc pc' x hx => ?_, fun pc => by simp [KM, look_cons],
    fun pc => by simp [KM, look_cons], by simp [nsM, hP.hr]⟩
  · simp only [KM, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl <;> simp [nsM, regs, KM, look_cons]
  · simp only [KM, look_cons, ite_eq_right (Ne.symm hx)]

set_option hygiene false in
/-- A name of a loop or of a record is fresh in the middle of the arm (`hP` in context). -/
macro "fresh_M" : tactic => `(tactic| (have fr := hP.fr; simp [nsM, regs, fr]))

/-! ### The groups -/

/-- **The `LIN7` group is accepted** (template 943–956). -/
theorem lin_ok (A : Ma7At L cfg prog a m) (hP : QPre L cfg S0) :
    Acc1 (qC L F) none (SM L cfg prog S0 a m (m.kLin a.off))
      (linGroupPC cfg (qlen prog) (qRom cfg prog) (m.kLin a.off) m.lin).toACode
      (SM L cfg prog S0 a m (m.kRow a.off)) := by
  obtain ⟨-, -, hn, -⟩ := MA7.ok_parts A.ok
  refine counted_ok (mid_M (prog := prog) hP) A.fit 21 _ (by fresh_M) (by decide) hn.1
    (Or.inr ⟨_, rfl, fun _ => by simp [KM, look_cons]⟩) (by same_yul) fun b hb => ?_
  have M := (mid_M (prog := prog) (a := a) (m := m) hP).cons (x := "q_lin_block")
      (BitVec.ofNat 256 b)
    (by fresh_M)
  exact Acc1.block_to [] (Acc.cons (counted_ok M A.fit 3 _ (by fresh_M) (by decide) (by decide)
    (Or.inl rfl) (by same_yul) fun i hi => linear_ok (M.cons _ (by fresh_M)) A.fit A.tail hP
      (A.lin_rec hb hi) (by fresh_M)) (Acc.nil (SLe.refl _ _))) rfl rfl rfl rfl M.exit
    (DLe.refl _ _)

/-- **A row's head is accepted** (template 960–962): the left pointer is read, `q_pc` moves by
    two, the left value is loaded. -/
theorem row_head_ok (A : Ma7At L cfg prog a m) (hP : QPre L cfg S0) {b : Nat}
    (hb : b < m.rows.length) :
    let k := m.kRow a.off + 23 * b
    let p := (m.rows.getD b (0, [])).1
    Acc (qC L F) none
      (SB L cfg prog S0 ("q_row_block" :: nsM S0)
        (fun pc => ("q_row_block", BitVec.ofNat 256 b) :: KM cfg prog a m pc) a.pushD k)
      (toACodeL (rowHeadPC cfg (qlen prog) p))
      (SB L cfg prog S0 ("q_lhs_value" :: "q_lhs" :: "q_row_block" :: nsM S0)
        (fun pc => ("q_lhs", BitVec.ofNat 256 p) :: ("q_row_block", BitVec.ofNat 256 b) ::
          KM cfg prog a m pc) a.pushD (k + 2)) := by
  -- Strategy: three one-line rules; the bytes from `Ma7At.row_head`.
  intro k p
  obtain ⟨hlt, h0, h1⟩ := A.row_head hb
  obtain ⟨-, -, -, -, hr, -⟩ := MA7.ok_parts A.ok
  have hp : cfg.dptr (qlen prog) p = true := (hr _ (getD_mem hb _).2).1
  have hrd := top2_ok A.fit S0 a.pushD k p hlt (dptr_facts A.fit hP hp).1 h0 h1
  have fr := hP.fr
  rw [rowHeadPC_toACode]
  refine Acc.cons (Acc1.letE_known (v := BitVec.ofNat 256 p) ?_ rfl
    (by simp [SB, nsM, regs, fr]) (A.fit.varFree (by decide))) ?_
  · simp [AExpr.ok, AExpr.stat, SB, KM, look_cons, nsM, regs]; exact Or.inl hrd
  refine Acc.cons (Acc1.assign_low (K' := [("q_lhs", BitVec.ofNat 256 p),
    ("q_row_block", BitVec.ofNat 256 b)] ++ KM cfg prog a m (k + 2))
    (by simp [AExpr.ok, SB, nsM, regs])
    (by simp [SB, nsM, regs]) (A.fit.varFree (by decide)) ?_) ?_
  · intro x v hx
    rw [look_kset]
    split
    · rename_i e
      subst e
      simpa [AExpr.stat, SB, KM, look_cons, ev_add, bv_add, Nat.add_assoc] using hx
    · rename_i e
      simp only [SB, List.cons_append, List.nil_append, look_cons,
        (mid_M (prog := prog) (a := a) (m := m) hP).only k (k + 2) _ (Ne.symm e)] at hx ⊢
      exact hx
  refine Acc.cons (Acc1.letE_low (load_ok A.fit hP rfl hp (by simp) (by simp [look_cons]))
    (by simp [SB, nsM, regs, fr]) (A.fit.varFree (by decide)) (KLe.kset_fresh _ ?_))
    (Acc.nil (SLe.refl _ _))
  simp [KM, look_cons]

/-- **The `BILIN7_ROW` group is accepted** (template 958–978). -/
theorem row_ok (A : Ma7At L cfg prog a m) (hP : QPre L cfg S0) :
    Acc1 (qC L F) none (SM L cfg prog S0 a m (m.kRow a.off))
      (rowGroupPC cfg (qlen prog) (qRom cfg prog) (m.kRow a.off) m.rows).toACode
      (SM L cfg prog S0 a m (m.kPair a.off)) := by
  -- Strategy: `counted_ok`; a row is its head, then a counted loop whose record is a product with
  -- the left value.
  obtain ⟨-, -, hn, -⟩ := MA7.ok_parts A.ok
  refine counted_ok (mid_M (prog := prog) hP) A.fit 23 _ (by fresh_M) (by decide) hn.2.1
    (Or.inr ⟨_, rfl, fun _ => by simp [KM, look_cons]⟩) (by same_yul) fun b hb => ?_
  dsimp only
  rw [toACodeL_append]
  have M := (mid_M (prog := prog) (a := a) (m := m) hP).cons (x := "q_row_block")
      (BitVec.ofNat 256 b)
    (by fresh_M)
  have M' := (M.cons (x := "q_lhs") (BitVec.ofNat 256 (m.rows.getD b (0, [])).1)
    (by fresh_M)).name "q_lhs_value"
  refine Acc1.block_to ["q_lhs_value", "q_lhs"] (Acc.append (row_head_ok A hP hb)
    (Acc.cons (counted_ok M' A.fit 3 _ (by fresh_M) (by decide) (by decide) (Or.inl rfl)
      (by same_yul)
      fun i hi => ?_) (Acc.nil (SLe.refl _ _)))) rfl rfl rfl rfl (fun p hp => ⟨(M.exit p hp).1, ?_⟩)
    (DLe.refl _ _)
  · have M2 := M'.cons (x := "q_i") (BitVec.ofNat 256 i) (by fresh_M)
    have hR := A.row_rec hb hi
    generalize (m.rows.getD b (0, [])).2.getD i (0, 0) = t at hR
    refine recordB_ok M2 (w := 3) (adv := pd 3) A.fit A.tail hR.lt
      [("qconst", .b 0, t.1), ("q_rhs", .w 1, t.2)] rfl (by simpa using hR.flds) (by simp)
      (by fresh_M) fun T hD hs hc hf => by
        simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hf
        have hr := hs _ M2.scope.1
        exact mul_ok (mul_ok (by simp [PExpr.toAExpr, AExpr.ok, hs "q_lhs_value" (by simp)])
          (load_ok A.fit hP hD hR.args.2 hf.2.1 hf.2.2) hr)
          (constRead_ok A.fit hD hR.args.1 hf.1.1 (hs _ (M2.mem (M2.cst 0)).1) hf.1.2 hc) hr
  · have h := (M.exit p hp).2
    simp only [SB, look_cons] at h ⊢
    split
    · rename_i e
      simp [← e, KM, look_cons] at h
    · exact h

/-- **The extra linear terms are accepted** (template 1006–1017). -/
theorem mem_ok (A : Ma7At L cfg prog a m) (hP : QPre L cfg S0) :
    Acc1 (qC L F) none (SM L cfg prog S0 a m (m.kMem a.off))
      (memGroupPC cfg (qlen prog) (qRom cfg prog) (m.kMem a.off) m.mems).toACode
      (SM L cfg prog S0 a m (m.kProd a.off)) := by
  obtain ⟨-, -, hn, -⟩ := MA7.ok_parts A.ok
  exact counted_ok (mid_M (prog := prog) hP) A.fit 3 _ (by fresh_M) (by decide) hn.2.2.2.1
    (Or.inr ⟨_, rfl, fun _ => by simp [KM, look_cons]⟩) (by same_yul)
    fun b hb => linear_ok ((mid_M (prog := prog) hP).cons _ (by fresh_M)) A.fit A.tail hP
      (A.mem_rec hb)
      (by fresh_M)

/-- **The pairwise group is accepted for zero blocks** (template 980–1004). -/
theorem pair_ok (A : Ma7At L cfg prog a m) (hP : QPre L cfg S0) :
    Acc1 (qC L F) none (SM L cfg prog S0 a m (m.kPair a.off))
      (pairGroupPC cfg (qlen prog) (qRom cfg prog) (m.kPair a.off) m.pairs).toACode
      (SM L cfg prog S0 a m (m.kMem a.off)) :=
  counted_ok (mid_M (prog := prog) hP) A.fit 17 _ (by fresh_M) (by decide) (by simp [A.pairs])
    (Or.inr ⟨_, rfl, fun _ => by simp [KM, look_cons]⟩) (by same_yul)
    fun b hb => absurd hb (by simp [A.pairs])

/-- **The extra products are accepted** (template 1019–1035). -/
theorem prod_ok (A : Ma7At L cfg prog a m) (hP : QPre L cfg S0) :
    Acc1 (qC L F) none (SM L cfg prog S0 a m (m.kProd a.off))
      (prodGroupPC cfg (qlen prog) (qRom cfg prog) (m.kProd a.off) m.prods).toACode
      (SM L cfg prog S0 a m (m.kProd a.off + 5 * m.prods.length)) := by
  obtain ⟨-, -, hn, -, -, -, hq⟩ := MA7.ok_parts A.ok
  refine counted_ok (mid_M (prog := prog) hP) A.fit 5 _ (by fresh_M) (by decide) hn.2.2.2.2
    (Or.inr ⟨_, rfl, fun _ => by simp [KM, look_cons]⟩) (by same_yul) fun b hb => ?_
  obtain ⟨hc, hl, hr⟩ := hq _ (getD_mem hb (0, 0, 0)).2
  have H := fun s hs => (A.prod_byte hb (s := s) hs).2
  have M := (mid_M (prog := prog) (a := a) (m := m) hP).cons (x := "q_product_block")
      (BitVec.ofNat 256 b)
    (by fresh_M)
  have hk := (A.prod_byte hb (by decide : 0 < 5)).1
  dsimp only
  generalize m.prods.getD b (0, 0, 0) = t at hc hl hr H
  refine product_ok M A.fit A.tail hP hk hc hl hr
    [("qconst", .b 0, t.1), ("q_lhs", .w 1, t.2.1), ("q_rhs", .w 3, t.2.2)] ?_ (by simp)
    (by fresh_M) (jc := .b 0) (jl := .w 1) (jr := .w 3) (by simp) (by simp) (by simp)
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨by decide, c8_lt hc, H 0 (by decide)⟩,
    ⟨by decide, (dptr_facts A.fit hP hl).1, H 1 (by decide), H 2 (by decide)⟩,
    by decide, (dptr_facts A.fit hP hr).1, H 3 (by decide), H 4 (by decide)⟩

/-- **The five groups are accepted** (template 943–1035): `q_pc` ends past the instruction. -/
theorem groups_ok (A : Ma7At L cfg prog a m) (hP : QPre L cfg S0) :
    Acc (qC L F) none (SM L cfg prog S0 a m (m.kLin a.off))
      (toACodeL (ma7GroupsPC cfg (qlen prog) (qRom cfg prog) a.off m))
      (SM L cfg prog S0 a m (a.off + (QInstr.modarith7 m).size)) := by
  have h5 := prod_ok (F := F) A hP
  rw [kEnd_eq A.ok A.pairs] at h5
  exact Acc.cons (lin_ok A hP) (Acc.cons (row_ok A hP) (Acc.cons (pair_ok A hP)
    (Acc.cons (mem_ok A hP) (Acc.cons h5 (Acc.nil (SLe.refl _ _))))))

end

end Midfall.Proofs.Coverage.Qvm
