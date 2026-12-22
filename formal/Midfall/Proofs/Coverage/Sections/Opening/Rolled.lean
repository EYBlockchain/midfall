import Midfall.Proofs.Coverage.Sections.Opening.EvalSets

/-!
# Midfall.Proofs.Coverage.Sections.Opening.Rolled: the evaluations of a set, with a loop

## Purpose
The loop form of a point set's sub-block: the addresses of the evaluations are written to a table
in memory first, and the loop reads through it. The check follows such a read by the layout's fixed
tables (`Layout.tabs`). Layer: coverage (SPEC §3, §11).

## Main definitions
* `tabD L s j`: the slots after the first `j` entries of the table of set `s` are stored.
* `rollK S n j`: the known values at the head of iteration `j`: the two cursors and `r`.

## Main statements
* `stage_ok`: the table is written with the values the layout fixes for it.
* `viaTab_ok`: a read through the table is a read of `data`.
* `roll_step`, `rolled_ok`: one iteration, and the whole form.
* `evalSet_ok`: **the sub-block of a set keeps the cut**, in either form.

## Proof strategy
The table of a set is found in `Layout.tabs` by its name, and names of different sets differ
(`tab_unique`). The loop rule `loopC` asks for the body at every iteration; all iterations print the
same text (`rollBody_erase`) with other annotations, and entry `(i + 1) n + k` of the table is the
address of evaluation `k` of commitment `i + 1`.

## Assumptions
The facts `Sched` about the schedule (proved from the plan in `Opening/OfPlan.lean`).

## Not covered
The meaning of the code: the check says that it is accepted, `Midfall.Proofs.Algebra` what it
computes.

## References
`Midfall/Ir/Blocks/Opening/EvalSets.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Open
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

variable {C : Ctx} {m : MainMap} {S : OpeningSchedule} {fs : Option (List String)}

/-! ### The table -/

/-- The names of the tables of two sets are different. -/
theorem evalTab_inj {s t : Nat} (h : evalTab s = evalTab t) : s = t :=
  idxName_inj (b := "ptr") h

/-- The table of a set with a loop is one of the layout's fixed tables. -/
theorem tab_mem (hS : Sched C m S) {s : Nat} {P : OpeningSet} (hs : S.sets[s]? = some P)
    (hr : P.rolled = true) : (evalTab s, S.tab P) ∈ C.L.tabs := by
  rw [hS.tabs]
  refine List.mem_filterMap.mpr ⟨(P, s), List.mem_zipIdx_iff_getElem?.mpr (by simpa using hs), ?_⟩
  simp [hr]

/-- Only that one has its name. -/
theorem tab_unique (hS : Sched C m S) {s : Nat} {P : OpeningSet} (hs : S.sets[s]? = some P)
    {t : RegionName × List Nat} (ht : t ∈ C.L.tabs) (he : t.1 = evalTab s) : t.2 = S.tab P := by
  rw [hS.tabs] at ht
  obtain ⟨⟨P', s'⟩, h1, h2⟩ := List.mem_filterMap.mp ht
  dsimp only at h2
  split at h2
  · cases h2
    have := evalTab_inj he
    subst this
    have h3 := zip_mem h1
    rw [hs] at h3; cases h3; rfl
  · cases h2

/-- The table has one entry per commitment and rotation. -/
theorem tab_length (hS : Sched C m S) {P : OpeningSet} (hP : P ∈ S.sets) :
    (S.tab P).length = P.coms.length * P.rots.length := by
  obtain ⟨-, -, -, -, -, hl⟩ := set_facts hS hP
  simp only [OpeningSchedule.tab, OpeningSet.refs, List.length_map]
  revert hl
  generalize P.coms = cs
  induction cs with
  | nil => simp
  | cons c cs ih =>
      intro hl
      rw [List.flatMap_cons, List.length_append, ih fun c hc => hl c (List.mem_cons_of_mem _ hc),
        hl c List.mem_cons_self, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Every entry of the table is the address of a word of `data`. -/
theorem tab_in (hS : Sched C m S) {P : OpeningSet} (hP : P ∈ S.sets) {v : Nat}
    (hv : v ∈ S.tab P) : InData m v 1 := by
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
  obtain ⟨c, hc, hec⟩ := List.mem_flatMap.mp he
  exact hS.evalIn hP hc hec

/-- **Where the table is**: entry `j` is at `scratch + 32 j`, a word of the region of the set's
    table, above the selector sums. -/
theorem tab_at (hS : Sched C m S) {s : Nat} {P : OpeningSet} (hs : S.sets[s]? = some P)
    (hr : P.rolled = true) {j : Nat} (hj : j < P.coms.length * P.rots.length) :
    S.scratch + 32 * j = C.L.addr (evalTab s) j ∧ j < (C.L.region (evalTab s)).words ∧
      S.scratch + 32 * j < 2 ^ 32 := by
  have hP := List.mem_of_getElem? hs
  have h8 : s < 8 := by
    have := (List.getElem?_eq_some_iff.mp hs).1; have := hS.sets; omega
  have h1 := hS.room.tables P hP hr
  have hp := hS.main.ptr s h8
  have hb := C.L.bounded (evalTab s)
  obtain ⟨-, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hS.ok
  rw [tab_length hS hP] at h1
  simp only [Layout.addr, hp, hS.room.scratch.1, true_and] at hb ⊢
  omega

/-- The slots after the first `j` entries of the table are stored. -/
abbrev tabD (L : Layout) (s j : Nat) : DSet := (persD L true).write L (evalTab s) 0 j

/-- The table is above the selector sums: `persD` stays. -/
theorem tabD_pers (hS : Sched C m S) {s : Nat} {P : OpeningSet} (hs : S.sets[s]? = some P)
    (hr : P.rolled = true) : DLe C.L (persD C.L true)
      (tabD C.L s (P.coms.length * P.rots.length)) := by
  have hP := List.mem_of_getElem? hs
  have h8 : s < 8 := by
    have := (List.getElem?_eq_some_iff.mp hs).1; have := hS.sets; omega
  have h1 := hS.room.tables P hP hr
  have hb := C.L.bounded (evalTab s)
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hS.ok
  rw [tab_length hS hP] at h1
  refine persD_write hS.main hS.ok (DLe.refl _ _) _ _ _ (Or.inr (Or.inr (Or.inr ?_)))
  simp only [Layout.addr, hS.main.ptr s h8, hS.main.sel, ite_true] at hb ⊢
  omega

/-- **The table is staged**: word `j` of the region gets the table's value, the only one the
    check accepts there (`Midfall.Ir.AExpr.fits`). -/
theorem stage_ok (hS : Sched C m S) {ns : List String} {s : Nat} {P : OpeningSet}
    (hs : S.sets[s]? = some P) (hr : P.rolled = true) :
    Acc C fs (cst ns rK (persD C.L true)) (toACodeL (S.stagePC s P))
      (cst ns rK (tabD C.L s (P.coms.length * P.rots.length))) := by
  have hP := List.mem_of_getElem? hs
  have hlen := tab_length hS hP
  have hlr : P.refs.length = P.coms.length * P.rots.length := by
    rw [← hlen]; simp [OpeningSchedule.tab]
  have := accZip (C := C) (fs := fs) (fun x : EvalRef × Nat =>
      PCode.store (pm (S.scratch + 32 * x.2)) (evalTab s) x.2 (S.evalAdr x.1))
    (fun j => cst ns rK (tabD C.L s j)) P.refs 0 fun j e hj => by
      simp only [Nat.zero_add]
      have hj' := (List.getElem?_eq_some_iff.mp hj).1
      rw [hlr] at hj'
      obtain ⟨h1, h2, -⟩ := tab_at hS hs hr hj'
      refine Acc1.of_check ⟨⟨some (cst ns rK ((tabD C.L s j).write C.L (evalTab s) j 1)), none⟩,
        ?_, rfl, sle_cst (KLe.refl _) (dle_write _ _ _ _ _)⟩
      have hv : (S.tab P)[j]? = some (S.evalAt e) := by simp [OpeningSchedule.tab, hj]
      have hfit : (S.evalAdr e).toAExpr.fits C.L rK (evalTab s) j = true := by
        obtain ⟨pay, hp⟩ := hS.main.rom
        simp only [AExpr.fits, hp, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
        refine ⟨decide_eq_true (idxName_ne (b := "ptr") (by decide) s), fun t ht => ?_⟩
        by_cases ht1 : t.1 = evalTab s
        · right
          rw [tab_unique hS hs ht ht1, hv]
          cases e <;> simp [OpeningSchedule.evalAdr, OpeningSchedule.evalAt, PExpr.toAExpr,
            AExpr.stat, OpeningSchedule.adr]
        · exact Or.inl (decide_eq_true ht1)
      have he : (S.evalAdr e).toAExpr.ok C.L (cst ns rK (tabD C.L s j)) = true := by
        cases e <;> rfl
      simp [PCode.toACode, ACode.check, he, hfit, slotOk, h2, PExpr.toAExpr, AExpr.ok, AExpr.stat,
        h1]
  rw [Nat.zero_add, hlr] at this
  refine Acc.strengthen this (sle_cst (KLe.refl _) fun q i hq => ?_)
  rw [DSet.has_write_iff] at hq
  rcases hq with ⟨-, -, hq⟩ | ⟨hq, -⟩
  · omega
  · exact hq

/-! ### The loop -/

/-- **The read through the table**, `mload(mload(a))` with `a` the address of entry `j`: the inner
    read gives the table's value, a fixed number, and that number is the address of a word of
    `data`. -/
theorem viaTab_ok (hS : Sched C m S) {s : Nat} {P : OpeningSet} (hs : S.sets[s]? = some P)
    (hr : P.rolled = true) {T : SState}
    (hD : DLe C.L (tabD C.L s (P.coms.length * P.rots.length)) T.D) {j : Nat}
    (hj : j < P.coms.length * P.rots.length) {a : AExpr} (hao : a.ok C.L T = true)
    (ha : a.stat T.K = some (BitVec.ofNat 256 (S.scratch + 32 * j))) :
    (AExpr.load (.rom .word a ((S.tab P).getD j 0)) "data"
      (dataIx S.challengeMptr ((S.tab P).getD j 0))).ok C.L T = true := by
  have hP := List.mem_of_getElem? hs
  have hj' : j < (S.tab P).length := by rw [tab_length hS hP]; exact hj
  have hv : (S.tab P)[j]? = some ((S.tab P).getD j 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj']; rfl
  have hin := hS.dataAt (k := 0) (tab_in hS hP (List.mem_of_getElem? hv)) (by omega)
  simp only [Nat.mul_zero, Nat.add_zero] at hin
  obtain ⟨h1, h2, h3⟩ := tab_at hS hs hr hj
  refine ok_data hS.main hS.ok (DLe.trans (tabD_pers hS hs hr) hD) ?_ ?_ hin.2
  · have ht : tabOk C.L T.D (BitVec.ofNat 256 (S.scratch + 32 * j)) .word
        ((S.tab P).getD j 0) = true := by
      simp only [tabOk, decide_true, Bool.true_and, List.any_eq_true]
      refine ⟨_, tab_mem hS hs hr, ?_⟩
      have hn : (BitVec.ofNat 256 (S.scratch + 32 * j)).toNat =
          (C.L.region (evalTab s)).base + 32 * j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h1]; rfl
      have hq : ((C.L.region (evalTab s)).base + 32 * j - (C.L.region (evalTab s)).base) / 32 =
          j := by omega
      dsimp only
      rw [hn, hq, hv]
      simp only [Layout.addr, decide_true, Bool.true_and]
      refine hD _ _ ?_
      rw [DSet.has_write_iff]
      exact Or.inl ⟨rfl, by omega, by omega⟩
    simp only [AExpr.ok, hao, ha, ht, Bool.or_true, Bool.and_self]
  · rw [← hin.1]; rfl

/-- The known values at the head of iteration `j`: the cursor over the powers, the cursor over the
    table, and `r`. -/
def rollK (S : OpeningSchedule) (n j : Nat) : List (String × U256) :=
  [("pow_p", BitVec.ofNat 256 (S.at' .x1Powers + 32 * (1 + j))),
   ("eval_p", BitVec.ofNat 256 (S.scratch + 32 * ((j + 1) * n))), ("r", BitVec.ofNat 256 frMod)]

/-- An addition of a literal to a variable that is known. -/
theorem stat_step {K : List (String × U256)} {x : String} {a : Nat} (b : Nat)
    (h : look K x = some (BitVec.ofNat 256 a)) :
    (AExpr.op2 .add (.var x) (.lit b)).stat K = some (BitVec.ofNat 256 (a + b)) := by
  simp [AExpr.stat, h, Op2.eval, BitVec.ofNat_add_ofNat]

/-- The statements of an iteration, `T.getD` the entries of the table. -/
def rollBody (S : OpeningSchedule) (P : OpeningSet) (i : Nat) : List PCode :=
  [.letE "pow" (.load (pv "pow_p") "data" (S.ix .x1Powers + (i + 1)))] ++
    ((List.range P.rots.length).map fun k => OpeningSchedule.addEvalPC k
      (.load (.rom .word (if k = 0 then pv "eval_p" else padd (pv "eval_p") (pm (32 * k)))
        ((S.tab P).getD ((i + 1) * P.rots.length + k) 0)) "data"
        (dataIx S.challengeMptr ((S.tab P).getD ((i + 1) * P.rots.length + k) 0))) (pv "pow")) ++
    [.assign "pow_p" (padd (pv "pow_p") (pm 32)),
     .assign "eval_p" (padd (pv "eval_p") (pm (32 * P.rots.length)))]

/-- Every iteration prints the same text: the iterations differ in annotations only. -/
theorem rollBody_erase (S : OpeningSchedule) (P : OpeningSet) (i : Nat) :
    emitL (toACodeL (rollBody S P i)) = emitL (toACodeL (rollBody S P 0)) := by
  simp only [rollBody, toACodeL_append, toACodeL_map, Midfall.Proofs.Lowering.emitL_append]
  congr 2
  generalize List.range P.rots.length = l
  induction l with
  | nil => rfl
  | cons k l ih =>
      simp only [List.map_cons, emitL, ih]
      congr 1

/-- **One iteration**: commitment `i + 1`. Its power is word `i + 1` of the window; its evaluations
    are entries `(i + 1) n + k` of the table; then both cursors step. -/
theorem roll_step (hS : Sched C m S) {ns : List String} (hns : Scope ns) {s : Nat}
    {P : OpeningSet} (hs : S.sets[s]? = some P) (hr : P.rolled = true) {ns' : List String}
    (hsub : ∀ x ∈ qNs P.rots.length ns, x ∈ ns') (hp : "pow_p" ∈ ns') (he : "eval_p" ∈ ns')
    (hpow : "pow" ∉ ns') {i : Nat} (hi : i < P.coms.length - 1) {v : U256} (hin : "i" ∈ ns') :
    Acc1 C fs (cst ns' (("i", v) :: rollK S P.rots.length i)
        (tabD C.L s (P.coms.length * P.rots.length)))
      (.block (toACodeL (rollBody S P i)))
      (cst ns' (("i", v) :: rollK S P.rots.length (i + 1))
        (tabD C.L s (P.coms.length * P.rots.length))) := by
  have hP := List.mem_of_getElem? hs
  obtain ⟨-, hm0, h65, -, -, -⟩ := set_facts hS hP
  have h := hS.main
  have hr' : "r" ∈ ns' := hsub _ (fam_sub _ hns.r)
  have hw := hS.named .x1Powers (k := i + 1) (by simp only [OpeningWord.entry]; omega)
  have hpD := tabD_pers hS hs hr
  let K : List (String × U256) := ("i", v) :: rollK S P.rots.length i
  let Km : List (String × U256) :=
    [("i", v), ("pow_p", BitVec.ofNat 256 (S.at' .x1Powers + 32 * (1 + (i + 1)))),
      ("eval_p", BitVec.ofNat 256 (S.scratch + 32 * ((i + 1) * P.rots.length))),
      ("r", BitVec.ofNat 256 frMod)]
  have hq : ∀ k (s : String), idxFree "q_eval_set_" s = true → idxName "q_eval_set_" k ≠ s :=
    fun k _ h => idxName_ne h k
  generalize hDt : tabD C.L s (P.coms.length * P.rots.length) = Dt at hpD ⊢
  refine blockC ["pow"] (accApp (T1 := cst ("pow" :: ns') K Dt) (accApp
    (T1 := cst ("pow" :: ns') K Dt) (accCons (letC ?_ hpow (h.varFree (by decide)) ?_) accNil)
      (accInv _ fun y hy => ?_))
    (accCons (S2 := cst ("pow" :: ns') Km Dt) ?_ (accCons ?_ accNil))) ?_
  · refine ok_data h hS.ok hpD (by simp [PExpr.toAExpr, AExpr.ok, hp]) ?_ hw.2
    rw [← hw.1]
    simp [PExpr.toAExpr, AExpr.stat, rollK, look_cons, Nat.add_comm]
  · exact KLe.kset_fresh _ (by simp [K, rollK, look_cons])
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
    have hk' := List.mem_range.mp hk
    refine addEval_ok h (List.mem_cons_of_mem _ (hsub _ (fam_idx ns hk'))) (by simp [hr'])
      (viaTab_ok hS hs hr (hDt ▸ DLe.refl _ _) ?_ ?_ ?_) (by simp [PExpr.toAExpr, AExpr.ok]) ?_
    · calc (i + 1) * P.rots.length + k < (i + 1) * P.rots.length + P.rots.length := by omega
        _ = (i + 2) * P.rots.length := by rw [Nat.succ_mul (i + 1)]
        _ ≤ P.coms.length * P.rots.length := Nat.mul_le_mul_right _ (by omega)
    · split <;> simp [PExpr.toAExpr, AExpr.ok, he]
    · split
      · next e => subst e; simp [PExpr.toAExpr, AExpr.stat, K, rollK, look_cons]
      · rw [Nat.mul_add, ← Nat.add_assoc]
        exact stat_step _ (by simp [K, rollK, look_cons])
    · simp only [K, rollK, look_cons, look_nil]
      rw [ite_eq_right (hq k "i" (by decide)).symm, ite_eq_right (hq k "pow_p" (by decide)).symm,
        ite_eq_right (hq k "eval_p" (by decide)).symm, ite_eq_right (hq k "r" (by decide)).symm]
  · refine asgC (by simp [PExpr.toAExpr, AExpr.ok, hp]) (by simp [hp]) (h.varFree (by decide)) ?_
    have e : (padd (pv "pow_p") (pm 32)).toAExpr.stat K = some (BitVec.ofNat 256
        (S.at' .x1Powers + 32 * (1 + i) + 32)) := stat_step _ (by simp [K, rollK, look_cons])
    rw [e]
    intro y w hy
    simp only [Km, K, rollK, look_kset, look_cons, look_nil] at hy ⊢
    by_cases e1 : "pow_p" = y
    · subst e1
      simpa [Nat.mul_add, Nat.add_assoc] using hy
    · simpa [e1] using hy
  · refine asgC (by simp [PExpr.toAExpr, AExpr.ok, he]) (by simp [he]) (h.varFree (by decide)) ?_
    have e : (padd (pv "eval_p") (pm (32 * P.rots.length))).toAExpr.stat Km = some (BitVec.ofNat 256
        (S.scratch + 32 * ((i + 1) * P.rots.length) + 32 * P.rots.length)) :=
      stat_step _ (by simp [Km, look_cons])
    rw [e]
    intro y w hy
    simp only [Km, rollK, look_kset, look_cons, look_nil] at hy ⊢
    by_cases e1 : "eval_p" = y
    · subst e1
      have e2 : (i + 1 + 1) * P.rots.length = (i + 1) * P.rots.length + P.rots.length :=
        Nat.succ_mul _ _
      simpa [e2, Nat.mul_add, Nat.add_assoc] using hy
    · simpa [e1] using hy
  · intro p hp'
    simp only [rollK, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl <;> assumption

/-- **The loop form keeps the cut**: the table is staged, the sums start from the first
    commitment, the loop adds the others, and the sums are stored. -/
theorem rolled_ok (hS : Sched C m S) {ns : List String} (hns : Scope ns) {s : Nat}
    {P : OpeningSet} (hs : S.sets[s]? = some P) (hr : P.rolled = true) :
    Acc1 C fs (cst ns rK (persD C.L true)) (.block (toACodeL (S.rolledPC s P)))
      (cst ns rK (persD C.L true)) := by
  have hP := List.mem_of_getElem? hs
  obtain ⟨hn0, hm0, h65, -, -, -⟩ := set_facts hS hP
  have h := hS.main
  have hpD := tabD_pers hS hs hr
  have hstage := stage_ok (fs := fs) hS (ns := ns) hs hr
  have hstep := fun ns' h1 h2 h3 h4 i hi v h5 => roll_step (fs := fs) hS hns hs hr (ns' := ns')
    h1 h2 h3 h4 (i := i) hi (v := v) h5
  generalize hDt : tabD C.L s (P.coms.length * P.rots.length) = Dt at hpD hstage hstep
  let q := qNs P.rots.length ns
  let n1 := "eval_p" :: "pow_p" :: q
  have hf : ∀ x : String, x ∉ allNames → idxFree "q_eval_set_" x = true → x ∉ q := fun x h1 h2 =>
    fam_fresh (idxName_ne h2) fun hx => h1 (hns.sub x hx)
  have hrq : "r" ∈ q := fam_sub _ hns.r
  obtain ⟨xs, hxs⟩ := fam_append "q_eval_set_" P.rots.length ns
  have hcode : S.rolledPC s P = withPre [c' s!"q_eval_set[{s}]: {P.coms.length} commitment(s) \
        (rolled, m>={rollThreshold})",
      c' "stage per-(commit, rotation) eval source addresses"] (S.stagePC s P) ++ S.seedPC P ++
      [.letE "pow_p" (S.winA .x1Powers 1),
       .letE "eval_p" (padd (pm S.scratch) (pm (32 * P.rots.length))),
       .forN (P.coms.length - 1) [.letE "i" (pd 1)] (.op2 .lt (pv "i") (pm P.coms.length))
         (fun _ => [.assign "i" (padd (pv "i") (pd 1))]) (rollBody S P) .line] ++
      S.persistPC s P := rfl
  rw [hcode]
  refine blockR (ns' := n1) (K' := rollK S P.rots.length (P.coms.length - 1))
    (accApp (T1 := cst n1 (rollK S P.rots.length (P.coms.length - 1)) Dt)
    (accApp (T1 := cst q rK Dt) (accApp (T1 := cst ns rK Dt) ?_ (seed_ok hS hns hP hpD))
      (accCons (S2 := cst ("pow_p" :: q)
          [("pow_p", BitVec.ofNat 256 (S.at' .x1Powers + 32)), ("r", BitVec.ofNat 256 frMod)] Dt) ?_
        (accCons (S2 := cst n1 (rollK S P.rots.length 0) Dt) ?_ (accCons ?_ accNil)))) ?_)
    ("eval_p" :: "pow_p" :: xs) (by simp [n1, q, hxs]) hns.r (by simp [rollK, look_cons])
    (DLe.refl _ (persD C.L true))
  · rw [toACodeL_withPre]; exact hstage
  · refine letC rfl (hf _ (by decide) (by decide)) (h.varFree (by decide)) ?_
    rw [show (S.winA .x1Powers 1).toAExpr.stat rK = _ from stat_add _ _ _]
    exact kle_front rfl
  · refine letC rfl ?_ (h.varFree (by decide)) ?_
    · simp only [List.mem_cons, not_or]
      exact ⟨by decide, hf _ (by decide) (by decide)⟩
    · rw [show (padd (pm S.scratch) (pm (32 * P.rots.length))).toAExpr.stat _ = _ from
        stat_add _ _ _]
      intro y w hy
      simp only [rollK, look_kset, look_cons, look_nil] at hy ⊢
      by_cases e1 : "eval_p" = y
      · subst e1; simpa using hy
      · by_cases e2 : "pow_p" = y
        · subst e2; simpa using hy
        · simpa [e1, e2] using hy
  · refine loopC (a := 1) (b := P.coms.length) (body := fun i => toACodeL (rollBody S P i))
      (fun j => rollK S P.rots.length j) (by omega) (by omega) ?_ (h.varFree (by decide)) ?_
      (rollBody_erase S P) ?_
    · simp only [n1, List.mem_cons, not_or]
      exact ⟨by decide, by decide, hf _ (by decide) (by decide)⟩
    · intro j p hp
      simp only [rollK, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl <;> simp [n1, hrq]
    · intro j hj
      refine hstep _ (fun x hx => ?_) (by simp [n1]) (by simp [n1]) ?_ j hj _ (by simp)
      · simp only [n1, List.mem_cons]; exact Or.inr (Or.inr (Or.inr hx))
      · simp only [n1, List.mem_cons, not_or]
        exact ⟨by decide, by decide, by decide, hf _ (by decide) (by decide)⟩
  · obtain ⟨-, -, -, -, he⟩ := (openingWf_iff S).mp hS.wf
    refine Acc.strengthen (accInv _ fun x hx => ?_) (sle_cst (KLe.refl _) hpD)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hk' := List.mem_range.mp hk
    have := evalOff_lt hs hk'
    exact hS.winSt .qEvalSet (by simp only [OpeningWord.entry]; omega)
      (by
        simp only [PExpr.toAExpr, AExpr.ok, decide_eq_true_eq, n1, List.mem_cons]
        exact Or.inr (Or.inr (fam_idx ns hk')))

/-- **The sub-block of a point set keeps the cut**, in either form. -/
theorem evalSet_ok (hS : Sched C m S) {ns : List String} (hns : Scope ns) {s : Nat}
    {P : OpeningSet} (hs : S.sets[s]? = some P) :
    Acc1 C fs (cst ns rK (persD C.L true)) (.block (toACodeL (S.evalSetPC s P)))
      (cst ns rK (persD C.L true)) := by
  unfold OpeningSchedule.evalSetPC
  split
  · next hr => exact rolled_ok hS hns hs hr
  · exact unrolled_ok hS hns hs

end Midfall.Proofs.Coverage.Open
