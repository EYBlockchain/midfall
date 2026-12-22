import Proto.Code.ParamInst

/-!
# Proto.Code.ParamAdv: the check accepts the advice loop, for every parameter value

## Purpose
G1 of round 4, second loop: the advice loop (one `common_uncompressed_g1` call per point, which
writes 4 transcript words by `calldatacopy`, then a `calldatacopy` of the same 4 words to the
advice region; no post block). Proved for every number of points `n`, calldata pointer `p0`,
transcript start `t0`, advice start `a0` and layout, from every start state satisfying `AdvPre`.

## Main definitions
* `advLoopP n t0 a0` (`advLoopP_excerpt`: the excerpt's loop is `advLoopP 15 25 0`).
* `AdvPre`; `advQ … j`: the lower bound at the head of iteration `j`; `advEnd`.

## Main statements
* `g1_check`: the check of a `common_uncompressed_g1` call site, for any state.
* `adv_body`, `adv_init`, `adv_cond`; `adv_loop` (triple); `advLoopP_accepts` (readable).

## Proof strategy
As `Proto.Code.ParamInst`. Two regions are written per iteration; the slot-set bound is a run of
writes to `tr` followed by a run to `adv`, and moving one iteration's `tr` write past the earlier
`adv` writes needs the two ranges byte-disjoint (`DLe.run_comm`, hypothesis `AdvPre.dis`).

## Assumptions
`AdvPre`.

## References
Deployed contract lines 941–950; round 3's `Proto.Code.Excerpt`.
-/

namespace Proto.AC
open YulSemantics YulSemantics.EVM Proto

/-- `common_uncompressed_g1`'s table entry. -/
theorem excF_g1 : excF.lookup "common_uncompressed_g1" = some ⟨["buf_len", "cptr"], ["ret"], g1Yul⟩ := by
  simp [excF, List.lookup]

open YulSemantics.SyntaxEq in
/-- Every annotated instance of `common_uncompressed_g1` erases to its body. -/
theorem g1I_erase (OT : OTable) (i : Nat) : stmtsBeq (emitL OT (g1I i)) g1Yul = true := by
  rw [show emitL OT (g1I i) = g1Yul from rfl]
  decide +kernel

/-- **The check of a `common_uncompressed_g1` call site**, for any state: the buffer argument must
    be statically the address of `tr[i]`, and `tr[i … i+3]` inside the region. -/
theorem g1_check (L : Layout) (fs : Option (List String)) (S : SState) (i : Nat) (a e : AExpr)
    (x : String) (hx : x ∈ S.ns) (hao : a.ok L S = true) (heo : e.ok L S = true)
    (ha : a.stat S.K = some (BitVec.ofNat 256 (L.addr "tr" i))) (hi : i + 4 ≤ (L.region "tr").words) :
    (ACode.call false [x] "common_uncompressed_g1" [a, e] (g1I i)).check (pC L) fs S =
      .ok ⟨some ⟨S.ns, kset S.K x (some (BitVec.ofNat 256 (L.addr "tr" i) + 0x80)),
        S.D.write L (L.addr "tr" i, 32 * 4) ((List.range 4).map fun k => ("tr", i + k))⟩, none⟩ := by
  simp only [ACode.check, pC, excF_g1, g1I_erase]
  simp [hao, heo, hx]
  generalize e.stat S.K = o
  cases o <;>
  simp [g1I, checkL, ACode.check, AExpr.ok, AExpr.stat, ha, fnStart, known, kset, look_cons, bindE, atE, exitBlock, exitTo, joinO, Except.map, Op2.eval, rangeI, hi, ksetMany]

/-- Iteration `j` of the parametric advice loop: point `j` goes to transcript words `t0 + 4j …`
    and to advice words `a0 + 4j …`. -/
def advBodyP (t0 a0 j : Nat) : List ACode :=
  [.call false ["buf_len"] "common_uncompressed_g1" [av "buf_len", av "proof_cptr"] (g1I (t0 + 4 * j)),
   .copyCd (av "advice_walk") "adv" (a0 + 4 * j) (av "proof_cptr") 4,
   .assign "advice_walk" (aadd (av "advice_walk") (al 0x80)),
   .assign "proof_cptr" (aadd (av "proof_cptr") (al 0x80))]

/-- The parametric advice loop (`n` points; no post block). -/
def advLoopP (n t0 a0 : Nat) : ACode :=
  .forN n [.letE "end" (aadd (av "proof_cptr") (al (128 * n)))]
    (.op2 .lt (av "proof_cptr") (av "end")) (fun _ => []) (advBodyP t0 a0)

/-- The excerpt's advice loop is the parametric one at `n = 15`, `t0 = 25`, `a0 = 0`. -/
theorem advLoopP_excerpt : excIR[6]? = some (advLoopP 15 25 0) := by
  simp only [excIR, advLoopP, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq]
  congr 1
  funext j
  simp [advBody, advBodyP]

/-- Names the advice loop changes. -/
def advNames : List String := ["buf_len", "proof_cptr", "advice_walk", "end"]

/-- Hypotheses on the start state of the advice loop. -/
structure AdvPre (L : Layout) (S : SState) (n p0 t0 a0 : Nat) : Prop where
  /-- `buf_len` is assigned. -/
  bl : "buf_len" ∈ S.ns
  /-- `proof_cptr` is assigned. -/
  pc : "proof_cptr" ∈ S.ns
  /-- `advice_walk` is assigned. -/
  aw : "advice_walk" ∈ S.ns
  /-- `let end` needs a fresh name. -/
  en : "end" ∉ S.ns
  /-- The helper's `calldatacopy` destination must be statically `tr[t0 + 4 j]`. -/
  Kb : look S.K "buf_len" = some (BitVec.ofNat 256 (L.addr "tr" t0))
  /-- The loop condition must be statically known. -/
  Kp : look S.K "proof_cptr" = some (BitVec.ofNat 256 p0)
  /-- The second `calldatacopy` destination must be statically `adv[a0 + 4 j]`. -/
  Ka : look S.K "advice_walk" = some (BitVec.ofNat 256 (L.addr "adv" a0))
  /-- The transcript words written lie in `tr`. -/
  tr : t0 + 4 * n ≤ (L.region "tr").words
  /-- The advice words written lie in `adv`. -/
  adv : a0 + 4 * n ≤ (L.region "adv").words
  /-- The loop condition compares without wrap-around. -/
  cp : p0 + 128 * n < 2 ^ 256
  /-- The two written ranges are byte-disjoint (else an `adv` write could kill a `tr` slot the
      bound claims). -/
  dis : L.addr "tr" t0 + 32 * (4 * n) ≤ L.addr "adv" a0 ∨ L.addr "adv" a0 + 32 * (4 * n) ≤ L.addr "tr" t0

/-- The lower bound at the head of iteration `j` (the post block is empty, so it is also the bound
    after the body of iteration `j - 1`). -/
def advQ (L : Layout) (S : SState) (n p0 t0 a0 j : Nat) : SState :=
  ⟨"end" :: S.ns,
   [("proof_cptr", BitVec.ofNat 256 (p0 + 128 * j)),
    ("end", BitVec.ofNat 256 (p0 + 128 * n)),
    ("buf_len", BitVec.ofNat 256 (L.addr "tr" (t0 + 4 * j))),
    ("advice_walk", BitVec.ofNat 256 (L.addr "adv" (a0 + 4 * j)))] ++ keepK advNames S,
   (S.D.run L "tr" t0 (4 * j)).run L "adv" a0 (4 * j)⟩

/-- The body of iteration `j` goes from bound `j` to bound `j + 1`. -/
theorem adv_body (L : Layout) (S : SState) (n p0 t0 a0 j : Nat) (fs : Option (List String))
    (hP : AdvPre L S n p0 t0 a0) (hj : j < n) :
    Acc1 (pC L) fs (advQ L S n p0 t0 a0 j) (.block (advBodyP t0 a0 j)) (advQ L S n p0 t0 a0 (j + 1)) := by
  have hi : t0 + 4 * j + 4 ≤ (L.region "tr").words := by have := hP.tr; omega
  have ha : a0 + 4 * j + 4 ≤ (L.region "adv").words := by have := hP.adv; omega
  apply Acc1.of_check (OMono.empty _)
  rw [check_block_eq]
  simp only [advBodyP]
  rw [checkL_cons_ok (g1_check _ _ _ _ _ _ _ (by simp [advQ, hP.bl]) (by simp [advQ, AExpr.ok, hP.bl])
      (by simp [advQ, AExpr.ok, hP.pc]) (by simp [advQ, AExpr.stat, look_cons]) hi),
    checkL_cons_ok (check_copyCd_ok (by simp [advQ, AExpr.ok, hP.aw]) (by simp [advQ, AExpr.ok, hP.pc])
      (by simpa [pC] using ha) (by simp [advQ, AExpr.stat, look_kset, look_cons, pC])),
    checkL_cons_ok (check_assign_ok (by simp [advQ, AExpr.ok, hP.aw]) (by simp [advQ, hP.aw])),
    checkL_cons_ok (check_assign_ok (by simp [advQ, AExpr.ok, hP.pc]) (by simp [advQ, hP.pc])),
    checkL_nil_eq, bindE_ok_eq]
  simp only [exitBlock]
  rw [exitTo_mk]
  refine ⟨_, rfl, rfl, rfl, ?_, ?_⟩
  · intro y v hy
    simp only [advQ, List.cons_append, List.nil_append, look_cons, look_keepK] at hy
    simp only [advQ, List.cons_append, List.nil_append]
    rw [look_scopeK]
    simp only [look_kset, look_cons, look_keepK, AExpr.stat]
    split at hy
    · rename_i h; subst h; simp [Op2.eval] at hy ⊢
      exact ⟨hP.pc, by rw [← hy, BitVec.ofNat_add_ofNat]; congr 1 <;> omega⟩
    split at hy
    · rename_i h; subst h; simp at hy ⊢; exact hy
    split at hy
    · rename_i h; subst h; simp [Op2.eval] at hy ⊢
      exact ⟨hP.bl, by rw [← hy, show (128#256 : U256) = BitVec.ofNat 256 (32 * 4) from rfl, addr_add]
                       congr 2 <;> omega⟩
    split at hy
    · rename_i h; subst h; simp [Op2.eval] at hy ⊢
      exact ⟨hP.aw, by rw [← hy, show (128#256 : U256) = BitVec.ofNat 256 (32 * 4) from rfl, addr_add]
                       congr 2 <;> omega⟩
    split at hy
    · rename_i hm
      simp only [advNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
      obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hm
      simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, h5, hy, advNames, h1, h2, h3, h4]
    · cases hy
  · -- the two runs, each one point longer
    have hdis : L.addr "tr" (t0 + 4 * j) + 32 * 4 ≤ L.addr "adv" a0 ∨
        L.addr "adv" a0 + 32 * (4 * j) ≤ L.addr "tr" (t0 + 4 * j) := by
      have := hP.dis; simp only [Layout.addr] at this ⊢; omega
    have e1 := DLe.run_add L ((S.D.run L "tr" t0 (4 * j + 4))) "adv" a0 (4 * j) 4
    have e2 := DLe.run (DLe.run (DLe.run_add L S.D "tr" t0 (4 * j) 4) "adv" a0 (4 * j)) "adv" (a0 + 4 * j) 4
    have e3 := DLe.run (DLe.run_comm L (S.D.run L "tr" t0 (4 * j)) "tr" "adv" (t0 + 4 * j) 4 a0 (4 * j) hdis)
      "adv" (a0 + 4 * j) 4
    have := e1.trans (e2.trans e3)
    simp only [advQ, show 4 * (j + 1) = 4 * j + 4 by omega]
    exact this

/-- The loop's `init` block takes the start state to the head bound of iteration 0. -/
theorem adv_init (L : Layout) (S : SState) (n p0 t0 a0 : Nat) (fs : Option (List String))
    (hP : AdvPre L S n p0 t0 a0) :
    Acc (pC L) fs S [.letE "end" (aadd (av "proof_cptr") (al (128 * n)))] (advQ L S n p0 t0 a0 0) := by
  apply Acc.of_check (OMono.empty _)
  rw [checkL_cons_ok (check_letE_ok (by simp [AExpr.ok, hP.pc]) hP.en), checkL_nil_eq]
  refine ⟨_, rfl, rfl, rfl, ?_,
    (DLe.run (DLe.run_zero L S.D "tr" t0) "adv" a0 0).trans (DLe.run_zero L S.D "adv" a0)⟩
  intro y v hy
  simp only [advQ, List.cons_append, List.nil_append, look_cons, look_keepK] at hy
  simp only [look_kset, AExpr.stat]
  split at hy
  · rename_i h; subst h; simp at hy ⊢; rw [hP.Kp, hy]
  split at hy
  · rename_i h; subst h; simp [Op2.eval, hP.Kp] at hy ⊢; rw [← hy, BitVec.ofNat_add_ofNat]
  split at hy
  · rename_i h; subst h; simp at hy ⊢; rw [hP.Kb, hy]
  split at hy
  · rename_i h; subst h; simp at hy ⊢; rw [hP.Ka, hy]
  split at hy
  · rename_i hm
    simp only [advNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hm
    obtain ⟨⟨h1, h2, h3, h4⟩, h5⟩ := hm
    simp [Ne.symm h4, hy]
  · cases hy

/-- The loop condition at the head bound `j`. -/
theorem adv_cond (L : Layout) (S : SState) (n p0 t0 a0 j : Nat) (hP : AdvPre L S n p0 t0 a0)
    (hj : j ≤ n) :
    (AExpr.op2 .lt (av "proof_cptr") (av "end")).ok L (advQ L S n p0 t0 a0 j) = true ∧
    (AExpr.op2 .lt (av "proof_cptr") (av "end")).stat (advQ L S n p0 t0 a0 j).K =
      some (b2w (decide (j < n))) := by
  have h1 : p0 + 128 * j < 2 ^ 256 := by have := hP.cp; omega
  refine ⟨by simp [advQ, AExpr.ok, hP.pc], ?_⟩
  simp [advQ, AExpr.stat, look_cons, lt_eval_ofNat _ _ h1 hP.cp]

/-- The lower bound after the advice loop. -/
def advEnd (L : Layout) (S : SState) (n p0 t0 a0 : Nat) : SState :=
  ⟨S.ns, scopeK S.ns (advQ L S n p0 t0 a0 n).K, (advQ L S n p0 t0 a0 n).D⟩

open YulSemantics.SyntaxEq in
/-- Every iteration of the advice loop erases to iteration 0. -/
theorem adv_erase (L : Layout) (t0 a0 i : Nat) :
    (stmtsBeq (emitL (pC L).OT (advBodyP t0 a0 i)) (emitL (pC L).OT (advBodyP t0 a0 0)) &&
      stmtsBeq (emitL (pC L).OT ((fun _ => ([] : List ACode)) i))
        (emitL (pC L).OT ((fun _ => ([] : List ACode)) 0))) = true := by
  rw [show emitL (pC L).OT (advBodyP t0 a0 i) = emitL (fun _ => none) (advBodyP 0 0 0) from rfl,
    show emitL (pC L).OT (advBodyP t0 a0 0) = emitL (fun _ => none) (advBodyP 0 0 0) from rfl,
    show emitL (pC L).OT ((fun _ => ([] : List ACode)) i) = [] from rfl]
  decide +kernel

/-- **The advice loop is accepted for every `n`** (as a lower-bound triple). -/
theorem adv_loop (L : Layout) (S : SState) (n p0 t0 a0 : Nat) (fs : Option (List String))
    (hP : AdvPre L S n p0 t0 a0) :
    Acc1 (pC L) fs S (advLoopP n t0 a0) (advEnd L S n p0 t0 a0) :=
  Acc1.forN (fun j => advQ L S n p0 t0 a0 j) (fun j => advQ L S n p0 t0 a0 (j + 1))
    (adv_erase L t0 a0) (adv_init L S n p0 t0 a0 fs hP)
    (fun j hj => ⟨(adv_cond L S n p0 t0 a0 j hP (by omega)).1, _,
      (adv_cond L S n p0 t0 a0 j hP (by omega)).2, by simp [hj, b2w]⟩)
    ⟨(adv_cond L S n p0 t0 a0 n hP (by omega)).1, by
      rw [(adv_cond L S n p0 t0 a0 n hP (by omega)).2]; simp [b2w]⟩
    (fun j hj => adv_body L S n p0 t0 a0 j fs hP hj)
    (fun j _ => Acc1.block_nil (OMono.empty _) (fun x v hx => by
      simp only [advQ, List.cons_append, List.nil_append, look_cons, look_keepK] at hx
      simp only [advQ, List.mem_cons]
      split at hx
      · rename_i h; exact Or.inr (h ▸ hP.pc)
      split at hx
      · rename_i h; exact Or.inl h.symm
      split at hx
      · rename_i h; exact Or.inr (h ▸ hP.bl)
      split at hx
      · rename_i h; exact Or.inr (h ▸ hP.aw)
      split at hx
      · rename_i h; exact Or.inr h.2
      · cases hx))
    (exitTo_cons (xs := ["end"]) rfl)

/-- **Coverage of the advice loop, for every `n`.**

    In words: for every number of points `n`, calldata pointer `p0`, transcript start `t0`,
    advice start `a0`, layout and function scope, and every static state `S` satisfying `AdvPre`
    (the three cursors in scope and statically known: `buf_len` at `tr[t0]`, `proof_cptr = p0`,
    `advice_walk` at `adv[a0]`; `end` not in scope; both written ranges inside their regions and
    byte-disjoint; no overflow of `p0 + 128 n`), the check accepts the loop, no run leaves, and a
    normal exit knows the three cursors advanced by `n` points, keeps every value it knew of a
    name in scope that the loop does not change, and has `tr[t0 … t0+4n-1]` and
    `adv[a0 … a0+4n-1]` meaningful as well as every slot meaningful before whose bytes miss both.

    What it does not say: anything about the meaning. -/
theorem advLoopP_accepts (L : Layout) (n p0 t0 a0 : Nat) (fs : Option (List String)) (S : SState)
    (hP : AdvPre L S n p0 t0 a0) :
    ∃ R, (advLoopP n t0 a0).check (pC L) fs S = .ok R ∧ R.lv = none ∧
      ∀ S', R.nx = some S' →
        S'.ns = S.ns ∧
        look S'.K "buf_len" = some (BitVec.ofNat 256 (L.addr "tr" (t0 + 4 * n))) ∧
        look S'.K "proof_cptr" = some (BitVec.ofNat 256 (p0 + 128 * n)) ∧
        look S'.K "advice_walk" = some (BitVec.ofNat 256 (L.addr "adv" (a0 + 4 * n))) ∧
        (∀ x v, x ∉ advNames → x ∈ S.ns → look S.K x = some v → look S'.K x = some v) ∧
        (∀ r i, (r = "adv" ∧ a0 ≤ i ∧ i < a0 + 4 * n) ∨
            ((L.addr r i + 32 ≤ L.addr "adv" a0 ∨ L.addr "adv" a0 + 32 * (4 * n) ≤ L.addr r i) ∧
              ((r = "tr" ∧ t0 ≤ i ∧ i < t0 + 4 * n) ∨
                ((L.addr r i + 32 ≤ L.addr "tr" t0 ∨ L.addr "tr" t0 + 32 * (4 * n) ≤ L.addr r i) ∧
                  S.D.has L r i = true))) →
          S'.D.has L r i = true) := by
  obtain ⟨R, h, hlv, hnx⟩ := adv_loop L S n p0 t0 a0 fs hP S (SLe.refl _ _)
  refine ⟨R, h, hlv, fun S' hS' => ?_⟩
  rw [hS'] at hnx
  have hle : SLe L (advEnd L S n p0 t0 a0) S' := hnx
  refine ⟨hle.ns, hle.K _ _ ?_, hle.K _ _ ?_, hle.K _ _ ?_, fun x v hx hxs hv => hle.K x v ?_,
    fun r i hri => hle.D r i ?_⟩
  · simp [advEnd, look_scopeK, advQ, look_cons, hP.bl]
  · simp [advEnd, look_scopeK, advQ, look_cons, hP.pc]
  · simp [advEnd, look_scopeK, advQ, look_cons, hP.aw]
  · simp only [advEnd, look_scopeK, advQ, List.cons_append, List.nil_append, look_cons, look_keepK]
    simp only [advNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
    obtain ⟨h1, h2, h3, h4⟩ := hx
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4, hxs, hv, advNames, h1, h2, h3, h4]
  · simp only [advEnd, advQ]
    rw [DSet.has_run, DSet.has_run]
    exact hri

end Proto.AC
