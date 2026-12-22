import Midfall.Proofs.Coverage.Qvm.Record

/-!
# Midfall.Proofs.Coverage.Qvm.Ma7Groups: the loop groups of `modarith7` are accepted

## Purpose
The check accepts each of the five block groups of `modarith7` (template 940–1036), for every
number of records below 256: `LIN7`, `BILIN7_ROW`, the extra linear terms and the extra products,
and `BILIN7_PAIRWISE` for zero blocks only (`Qvm.wf` rejects it otherwise).

## Main definitions
* `same_yul`: the tactic that closes erasure equalities between two records.

## Main statements
* `linear_ok`: one linear term `q_acc += c · data[p]` (a limb of `LIN7`, an extra term).
* `limbs_ok`: a seven-limb inner loop, from its limb.
* `lin_ok`, `row_ok`, `mem_ok`, `prod_ok`, `pair_ok`: the groups.
* `groups_ok`: the five in sequence.

## Proof strategy
Each group is `grp_ok` over its records; each record is `rec_ok` over its field reads and its
term (`Record.lean`). What is left here is, per group, where its bytes are (`Ma7Bytes.lean`) and
which reads its term makes.

## Assumptions
`Ma7At`: a well-formed `modarith7` in the program (all of it from `Qvm.wf`); `QPre`.

## References
`Builder.lean` (`linGroup` and the others), SPEC §18.10.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Qvm
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Ir.Qvm Midfall.Proofs.Yul

section
variable {cfg : QCfg} {prog : List QInstr} {S0 : SState} {a : QAbs} {m : MA7}

/-- The bodies of a group's loop erase to the same Yul (annotations do not reach the text). -/
macro "same_yul" : tactic => `(tactic| exact fun _ => erase_same (by
  simp [emitL, ACode.emit, AExpr.toYul, cloop, term3Read, accAdd, constRead]))

/-- **A record that is one (constant, pointer) term** (template 943–952, 963–977, 1009–1017):
    from its three bytes at `q_pc`, `q_acc += tm` and `q_pc += 3`, for any term `tm` that the check
    accepts wherever the constant and the data word can be read (`ht`). -/
theorem rec3_ok (A : Ma7At cfg prog a m) (hP : QPre cfg prog S0) {xs : List String}
    {ks : List (String × U256)} (ho : Own xs ks) {k : Nat} {t : Nat × Nat}
    (hR : Rec3 cfg prog k t) (ptr : String) (hptr : ptr = "q_ptr" ∨ ptr = "q_rhs") {tm : AExpr}
    (ht : ∀ T : SState, (constRead cfg t.1).ok (qLayout cfg prog) T = true →
      (AExpr.load (av ptr) "data" (dIdx cfg (qlen prog) t.2)).ok (qLayout cfg prog) T = true →
      "r" ∈ T.ns → (∀ x ∈ xs, x ∈ T.ns) → tm.ok (qLayout cfg prog) T = true) :
    Acc1 (qC cfg prog) none (SX cfg prog S0 a m xs ks k)
      (.block (term3Read cfg (cfg.romBytes prog) k ptr ++ [accAdd tm]))
      (SX cfg prog S0 a m xs ks (k + 3)) := by
  have hr := hP.hr
  have hxs : ∀ x, x ∉ loopNs → x ∉ xs := fun x hx hm => hx (ho.1 x hm)
  have hk : look (ks ++ KM cfg prog a m k) "q_const_mptr" =
      some (BitVec.ofNat 256 cfg.constAddr) := (ho.look (by decide)).trans (by simp [KM, look_cons])
  have hok : cfg.c8 t.1 = true ∧ cfg.dptr (qlen prog) t.2 = true := by
    simpa [QCfg.t3] using hR.ok
  refine rec_ok hP ho _ ?_ (read3_ok hP A.fit A.tail ho hR ptr hptr) (ht _ ?_ ?_ ?_ ?_)
  · rcases hptr with rfl | rfl <;> simp [recNs, hxs "q_ptr" (by decide), hxs "q_rhs" (by decide),
      hxs "qconst" (by decide), hxs "q_word" (by decide)]
  · refine constRead_ok A.fit rfl hok.1 (by simp [decls]) (by simp [decls, SX, nsM, regs]) ?_ ?_ <;>
      rcases hptr with rfl | rfl <;> simp [decls, look_cons, SX, hk]
  · refine load_ok A.fit hP rfl hok.2 (by simp [decls]) ?_
    rcases hptr with rfl | rfl <;> simp [decls, look_cons]
  · simp [decls, SX, nsM, hr]
  · intro x hx; simp [decls, SX, hx]

/-- **One linear term**: `q_acc += const · data` (template 943–952, 1009–1017). -/
theorem linear_ok (A : Ma7At cfg prog a m) (hP : QPre cfg prog S0) {xs : List String}
    {ks : List (String × U256)} (ho : Own xs ks) {k : Nat} {t : Nat × Nat}
    (hR : Rec3 cfg prog k t) :
    Acc1 (qC cfg prog) none (SX cfg prog S0 a m xs ks k)
      (.block (term3Read cfg (cfg.romBytes prog) k "q_ptr" ++
        [accAdd (.op3 .mulmod (constRead cfg t.1)
          (.load (av "q_ptr") "data" (dIdx cfg (qlen prog) t.2)) (av "r"))]))
      (SX cfg prog S0 a m xs ks (k + 3)) :=
  rec3_ok A hP ho hR "q_ptr" (Or.inl rfl) fun T h1 h2 h3 _ => by
    simp only [AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    exact ⟨⟨h1, h2⟩, h3⟩

/-- **A seven-limb inner loop** (template 942, 961): limb `i` is at `k + 3 i`. -/
theorem limbs_ok (hP : QPre cfg prog S0) {xs : List String} {ks : List (String × U256)}
    (ho : Own xs ks) (hx : "q_i" ∉ xs) (k : Nat) {body : Nat → List ACode}
    (herase : ∀ j, SyntaxEq.stmtsBeq (emitL (qC cfg prog).OT (body j))
      (emitL (qC cfg prog).OT (body 0)) = true)
    (hbody : ∀ i, i < 7 → Own ("q_i" :: xs) (("q_i", BitVec.ofNat 256 i) :: ks) →
      Acc1 (qC cfg prog) none
        (SX cfg prog S0 a m ("q_i" :: xs) (("q_i", BitVec.ofNat 256 i) :: ks) (k + 3 * i))
        (.block (body i))
        (SX cfg prog S0 a m ("q_i" :: xs) (("q_i", BitVec.ofNat 256 i) :: ks) (k + 3 * i + 3))) :
    Acc1 (qC cfg prog) none (SX cfg prog S0 a m xs ks k) (cloop 7 "q_i" (al 7) body)
      (SX cfg prog S0 a m xs ks (k + 21)) :=
  grp_ok hP a m ho 3 k (by decide) hx (by decide) (Or.inl rfl) herase
    fun i hi => hbody i hi (ho.cons (by decide) hx)

/-- **The `LIN7` group is accepted** (template 940–955). -/
theorem lin_ok (A : Ma7At cfg prog a m) (hP : QPre cfg prog S0) :
    Acc1 (qC cfg prog) none (SM cfg prog S0 a m (m.kLin a.off))
      (linGroup cfg (qlen prog) (cfg.romBytes prog) (m.kLin a.off) m.lin)
      (SM cfg prog S0 a m (m.kRow a.off)) := by
  obtain ⟨-, -, hn, -⟩ := MA7.ok_parts A.ok
  refine grp_ok hP a m Own.nil 21 _ (by decide) (by simp) hn.1
    (Or.inr ⟨_, rfl, by decide, by simp [nsM], fun _ => by simp [KM, look_cons]⟩) (by same_yul) ?_
  intro b hb
  have ho := Own.nil.cons (x := "q_lin_block") (v := BitVec.ofNat 256 b) (by decide) (by simp)
  exact Acc1.block_to [] (Acc.cons (limbs_ok hP ho (by decide) _ (by same_yul)
    fun i hi ho' => linear_ok A hP ho' (A.lin_rec hb hi)) (Acc.nil (SLe.refl _ _))) rfl rfl rfl rfl
    (SX_keys ho _) (DLe.refl _ _)

/-- **A row's head is accepted** (template 958–960): the left pointer is read, `q_pc` moves by
    two, the left value is loaded. -/
theorem row_head_ok (A : Ma7At cfg prog a m) (hP : QPre cfg prog S0) {b : Nat}
    (hb : b < m.rows.length) :
    let k := m.kRow a.off + 23 * b
    let p := (m.rows.getD b (0, [])).1
    Acc (qC cfg prog) none
      (SX cfg prog S0 a m ["q_row_block"] [("q_row_block", BitVec.ofNat 256 b)] k)
      [.letE "q_lhs" (.rom (.top 2) (av "q_pc") p), .assign "q_pc" (.op2 .add (av "q_pc") (al 2)),
        .letE "q_lhs_value" (.load (av "q_lhs") "data" (dIdx cfg (qlen prog) p))]
      (SX cfg prog S0 a m ["q_lhs_value", "q_lhs", "q_row_block"]
        [("q_lhs", BitVec.ofNat 256 p), ("q_row_block", BitVec.ofNat 256 b)] (k + 2)) := by
  -- Strategy: three one-line rules; the bytes from `Ma7At.row_head`.
  intro k p
  obtain ⟨hlt, h0, h1⟩ := A.row_head hb
  obtain ⟨-, -, -, -, hr, -⟩ := MA7.ok_parts A.ok
  have hp : cfg.dptr (qlen prog) p = true := (hr _ (getD_mem hb _).2).1
  have hp16 : p < 65536 := by
    simp only [QCfg.dptr, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.1
  have hrd := top2_ok A.fit S0 a.pushD k p hlt hp16 h0 h1
  have fl := (fresh_nsM hP).1
  have hO := OMono.empty (qC cfg prog).L
  refine Acc.cons (Acc1.letE_known hO (v := BitVec.ofNat 256 p) ?_ rfl
    (by simp [SX, fl "q_lhs" (by decide)]) (varFree_q (by decide))) ?_
  · simp [AExpr.ok, AExpr.stat, SX, KM, look_cons, nsM, regs]; exact hrd
  refine Acc.cons (Acc1.assign_low hO (K' := [("q_lhs", BitVec.ofNat 256 p),
    ("q_row_block", BitVec.ofNat 256 b)] ++ KM cfg prog a m (k + 2))
    (by simp [AExpr.ok, SX, nsM, regs])
    (by simp [SX, nsM, regs]) (varFree_q (by decide)) ?_) ?_
  · intro x v hx
    rw [look_kset]
    split
    · rename_i e
      subst e
      simpa [AExpr.stat, SX, KM, look_cons, ev_add, bv_add, Nat.add_assoc] using hx
    · rename_i e
      simp only [SX, List.cons_append, List.nil_append, look_cons, KM_pc a m k (k + 2)
        (Ne.symm e)] at hx ⊢
      exact hx
  refine Acc.cons (Acc1.letE_low hO (load_ok A.fit hP rfl hp (by simp) (by simp [look_cons]))
    (by simp [SX, fl "q_lhs_value" (by decide)]) (varFree_q (by decide)) (KLe.kset_fresh _ ?_))
    (Acc.nil (SLe.refl _ _))
  simp [KM, look_cons]

/-- **The `BILIN7_ROW` group is accepted** (template 957–980). -/
theorem row_ok (A : Ma7At cfg prog a m) (hP : QPre cfg prog S0) :
    Acc1 (qC cfg prog) none (SM cfg prog S0 a m (m.kRow a.off))
      (rowGroup cfg (qlen prog) (cfg.romBytes prog) (m.kRow a.off) m.rows)
      (SM cfg prog S0 a m (m.kPair a.off)) := by
  -- Strategy: `grp_ok`; a row is its head, then `limbs_ok` whose limb is `rec3_ok`.
  obtain ⟨-, -, hn, -⟩ := MA7.ok_parts A.ok
  refine grp_ok hP a m Own.nil 23 _ (by decide) (by simp) hn.2.1
    (Or.inr ⟨_, rfl, by decide, by simp [nsM], fun _ => by simp [KM, look_cons]⟩) (by same_yul) ?_
  intro b hb
  have ho := Own.nil.cons (x := "q_row_block") (v := BitVec.ofNat 256 b) (by decide) (by simp)
  have ho' := (ho.cons (x := "q_lhs") (v := BitVec.ofNat 256 (m.rows.getD b (0, [])).1)
    (by decide) (by decide)).name (x := "q_lhs_value") (by decide)
  refine Acc1.block_to ["q_lhs_value", "q_lhs"] (Acc.append (row_head_ok A hP hb)
    (Acc.cons (limbs_ok hP ho' (by decide) _ (by same_yul) fun i hi ho2 =>
      rec3_ok A hP ho2 (A.row_rec hb hi) "q_rhs" (Or.inr rfl) fun T h1 h2 h3 h4 => ?_)
      (Acc.nil (SLe.refl _ _)))) rfl rfl rfl rfl (fun p hp => ⟨(SX_keys ho _ p hp).1, ?_⟩)
    (DLe.refl _ _)
  · have h5 := h4 "q_lhs_value" (by simp)
    simp only [AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
    exact ⟨⟨⟨⟨h5, h2⟩, h3⟩, h1⟩, h3⟩
  · have h := (SX_keys ho _ p hp).2
    simp only [SX, List.cons_append, List.nil_append, look_cons] at h ⊢
    split
    · rename_i e
      simp [← e, KM, look_cons] at h
    · exact h

/-- **One extra product** (template 1022–1035): from its five bytes at `q_pc`,
    `q_acc += data · data · const` and `q_pc += 5`. -/
theorem prod_rec_ok (A : Ma7At cfg prog a m) (hP : QPre cfg prog S0) {xs : List String}
    {ks : List (String × U256)} (ho : Own xs ks) (hx : "q_lhs" ∉ xs) {k : Nat}
    {t : Nat × Nat × Nat} (hk : k < qlen prog) (hc : cfg.c8 t.1 = true)
    (hl : cfg.dptr (qlen prog) t.2.1 = true) (hr : cfg.dptr (qlen prog) t.2.2 = true)
    (hbt : ∀ s, s < 5 → pbyte cfg prog (k + s) =
      byteFrom (UInt8.ofNat t.1 :: (u16 t.2.1 ++ u16 t.2.2)) s) :
    Acc1 (qC cfg prog) none (SX cfg prog S0 a m xs ks k)
      (.block ([.letE "q_word" (.rom .word (av "q_pc") (wAt cfg (cfg.romBytes prog) k)),
        .letE "qconst" (.op2 .byte (al 0) (av "q_word")),
        .letE "q_lhs" (.op2 .and (.op2 .shr (al 232) (av "q_word")) (al 0xffff)),
        .letE "q_rhs" (.op2 .and (.op2 .shr (al 216) (av "q_word")) (al 0xffff)),
        .assign "q_pc" (.op2 .add (av "q_pc") (al 5))] ++
        [accAdd (.op3 .mulmod (.op3 .mulmod (.load (av "q_lhs") "data" (dIdx cfg (qlen prog) t.2.1))
          (.load (av "q_rhs") "data" (dIdx cfg (qlen prog) t.2.2)) (av "r"))
          (constRead cfg t.1) (av "r"))])) (SX cfg prog S0 a m xs ks (k + 5)) := by
  -- Strategy: `rec_ok`; the reads by one-line rules, the fields by `fld8`, `fld16` at bytes 1, 3.
  obtain ⟨c, l, r⟩ := t
  have hc8 : c < 256 := by
    simp only [QCfg.c8, Bool.and_eq_true, decide_eq_true_eq] at hc; exact hc.2
  have h16 : ∀ {p}, cfg.dptr (qlen prog) p = true → p < 65536 := fun hp => by
    simp only [QCfg.dptr, Bool.and_eq_true, decide_eq_true_eq] at hp; exact hp.1.1.1
  have h1 := fld8 (k := k) (t := 0) (by decide) hc8 ((hbt 0 (by decide)).trans (by simp [byteFrom]))
  have h2 := fld16 (k := k) 1 (by decide) (h16 hl) ((hbt 1 (by decide)).trans (by
    simp [u16, byteFrom])) ((hbt 2 (by decide)).trans (by simp [u16, byteFrom]))
  have h3 := fld16 (k := k) 3 (by decide) (h16 hr) ((hbt 3 (by decide)).trans (by
    simp [u16, byteFrom])) ((hbt 4 (by decide)).trans (by simp [u16, byteFrom]))
  have hw := word_ok A.fit A.tail S0 a.pushD k hk
  obtain ⟨fl, f1, f2, -, f4⟩ := fresh_nsM hP
  have fl := fl "q_lhs" (by decide)
  have hxs : ∀ x, x ∉ loopNs → x ∉ xs := fun x hx hm => hx (ho.1 x hm)
  have g1 := hxs "q_word" (by decide)
  have g2 := hxs "qconst" (by decide)
  have g3 := hxs "q_rhs" (by decide)
  have hpc : look (ks ++ KM cfg prog a m k) "q_pc" = some (BitVec.ofNat 256 (cfg.progAddr + k)) :=
    (ho.look (by decide)).trans (by simp [KM, look_cons])
  have hcm : look (ks ++ KM cfg prog a m k) "q_const_mptr" =
      some (BitVec.ofNat 256 cfg.constAddr) := (ho.look (by decide)).trans (by simp [KM, look_cons])
  have hpm : "q_pc" ∈ nsM S0 := by simp [nsM, regs]
  have hO := OMono.empty (qC cfg prog).L
  have key : ∀ T : SState, (constRead cfg c).ok (qLayout cfg prog) T = true →
      (AExpr.load (av "q_lhs") "data" (dIdx cfg (qlen prog) l)).ok (qLayout cfg prog) T = true →
      (AExpr.load (av "q_rhs") "data" (dIdx cfg (qlen prog) r)).ok (qLayout cfg prog) T = true →
      "r" ∈ T.ns → AExpr.ok (qLayout cfg prog) T (.op3 .mulmod (.op3 .mulmod
        (.load (av "q_lhs") "data" (dIdx cfg (qlen prog) l))
        (.load (av "q_rhs") "data" (dIdx cfg (qlen prog) r)) (av "r")) (constRead cfg c) (av "r")) =
        true := fun T h1 h2 h3 h4 => by
    simp only [AExpr.ok, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 h3 ⊢
    exact ⟨⟨⟨⟨h2, h3⟩, h4⟩, h1⟩, h4⟩
  refine rec_ok hP ho [("q_rhs", BitVec.ofNat 256 r), ("q_lhs", BitVec.ofNat 256 l),
    ("qconst", BitVec.ofNat 256 c), ("q_word", BitVec.ofNat 256 (wAt cfg (cfg.romBytes prog) k))]
    (by simp [recNs, hx, g1, g2, g3]) ?_ (key _ ?_ ?_ ?_ (by simp [decls, SX, nsM, hP.hr]))
  · refine Acc.cons (Acc1.letE_known hO (v := BitVec.ofNat 256 (wAt cfg (cfg.romBytes prog) k))
      (by simp [AExpr.ok, AExpr.stat, SX, hpc, hpm]; exact hw) rfl (by simp [SX, f1, g1])
      (varFree_q (by decide))) ?_
    refine Acc.cons (Acc1.letE_known hO (v := BitVec.ofNat 256 c) (by simp [AExpr.ok])
      (by simpa [AExpr.stat, look_cons] using h1) (by simp [SX, f2, g2])
      (varFree_q (by decide))) ?_
    refine Acc.cons (Acc1.letE_known hO (v := BitVec.ofNat 256 l) (by simp [AExpr.ok])
      (by simpa [AExpr.stat, look_cons] using h2) (by simp [SX, fl, hx])
      (varFree_q (by decide))) ?_
    refine Acc.cons (Acc1.letE_known hO (v := BitVec.ofNat 256 r) (by simp [AExpr.ok])
      (by simpa [AExpr.stat, look_cons] using h3) (by simp [SX, f4, g3])
      (varFree_q (by decide))) ?_
    exact Acc.cons (Acc1.assign_known hO (v := BitVec.ofNat 256 (cfg.progAddr + (k + 5)))
      (by simp [AExpr.ok, SX, hpm])
      (by simp [AExpr.stat, SX, look_cons, hpc, ev_add, bv_add, Nat.add_assoc])
      (by simp [SX, hpm]) (varFree_q (by decide))) (Acc.nil (SLe.refl _ _))
  · exact constRead_ok A.fit rfl hc (by simp [decls]) (by simp [decls, SX, nsM, regs])
      (by simp [decls, look_cons]) (by simp [decls, SX, look_cons, hcm])
  · exact load_ok A.fit hP rfl hl (by simp [decls]) (by simp [decls, look_cons])
  · exact load_ok A.fit hP rfl hr (by simp [decls]) (by simp [decls, look_cons])

/-- **The extra linear terms are accepted** (template 1007–1018). -/
theorem mem_ok (A : Ma7At cfg prog a m) (hP : QPre cfg prog S0) :
    Acc1 (qC cfg prog) none (SM cfg prog S0 a m (m.kMem a.off))
      (memGroup cfg (qlen prog) (cfg.romBytes prog) (m.kMem a.off) m.mems)
      (SM cfg prog S0 a m (m.kProd a.off)) := by
  obtain ⟨-, -, hn, -⟩ := MA7.ok_parts A.ok
  exact grp_ok hP a m Own.nil 3 _ (by decide) (by simp) hn.2.2.2.1
    (Or.inr ⟨_, rfl, by decide, by simp [nsM], fun _ => by simp [KM, look_cons]⟩) (by same_yul)
    fun b hb => linear_ok A hP (Own.nil.cons (by decide) (by simp)) (A.mem_rec hb)

/-- **The pairwise group is accepted for zero blocks** (template 982–1005). -/
theorem pair_ok (A : Ma7At cfg prog a m) (hP : QPre cfg prog S0) :
    Acc1 (qC cfg prog) none (SM cfg prog S0 a m (m.kPair a.off))
      (pairGroup cfg (qlen prog) (cfg.romBytes prog) (m.kPair a.off) m.pairs)
      (SM cfg prog S0 a m (m.kMem a.off)) :=
  grp_ok hP a m Own.nil 17 _ (by decide) (by simp) (by simp [A.pairs])
    (Or.inr ⟨_, rfl, by decide, by simp [nsM], fun _ => by simp [KM, look_cons]⟩) (by same_yul)
    fun b hb => absurd hb (by simp [A.pairs])

/-- **The extra products are accepted** (template 1020–1036). -/
theorem prod_ok (A : Ma7At cfg prog a m) (hP : QPre cfg prog S0) :
    Acc1 (qC cfg prog) none (SM cfg prog S0 a m (m.kProd a.off))
      (prodGroup cfg (qlen prog) (cfg.romBytes prog) (m.kProd a.off) m.prods)
      (SM cfg prog S0 a m (m.kProd a.off + 5 * m.prods.length)) := by
  obtain ⟨-, -, hn, -, -, -, hq⟩ := MA7.ok_parts A.ok
  exact grp_ok hP a m Own.nil 5 _ (by decide) (by simp) hn.2.2.2.2
    (Or.inr ⟨_, rfl, by decide, by simp [nsM], fun _ => by simp [KM, look_cons]⟩) (by same_yul)
    fun b hb => prod_rec_ok A hP (Own.nil.cons (by decide) (by simp)) (by decide)
      (A.prod_byte hb (by decide : 0 < 5)).1 (hq _ (getD_mem hb _).2).1 (hq _ (getD_mem hb _).2).2.1
      (hq _ (getD_mem hb _).2).2.2 fun s hs => (A.prod_byte hb hs).2

/-- **The five groups are accepted** (template 940–1036): `q_pc` ends past the instruction. -/
theorem groups_ok (A : Ma7At cfg prog a m) (hP : QPre cfg prog S0) :
    Acc (qC cfg prog) none (SM cfg prog S0 a m (m.kLin a.off))
      (ma7Groups cfg (qlen prog) (cfg.romBytes prog) a.off m)
      (SM cfg prog S0 a m (a.off + (QInstr.modarith7 m).size)) := by
  have h5 := prod_ok A hP
  rw [kEnd_eq A.ok A.pairs] at h5
  exact Acc.cons (lin_ok A hP) (Acc.cons (row_ok A hP) (Acc.cons (pair_ok A hP)
    (Acc.cons (mem_ok A hP) (Acc.cons h5 (Acc.nil (SLe.refl _ _))))))

end

end Midfall.Proofs.Coverage.Qvm
