import Midfall.Proofs.Coverage.Sections.Opening.Pairs

/-!
# Midfall.Proofs.Coverage.Sections.Opening.FinalMsm: the last multiplication is accepted

## Purpose
The triple of the sub-block that computes the last opening's commitment and value: the powers of
`x4`, the value `v`, the pairs, and the call. Layer: coverage (SPEC §3, §11).

## Main definitions
* `pwNs t ns k`: the scope after `k` powers of `x4`, in either variant `t`.

## Main statements
* `x4_ok`: the powers and `v`, for every number of sets.
* `entries_ok`: the entries of the schedule are as `pairs_ok` needs them.
* `msmCall_ok`: the call and the store of `v`.
* `finalMsm_ok`: **the sub-block goes from the cut to a state where `success` is 0 if the call has
  failed.**

## Proof strategy
The frame has `5 msmTerms` words and the room the memory map gives it is as large
(`OpenRoom.msm`), so the length printed at the call is that of the words written before it.

## Assumptions
The facts `Sched` about the schedule (proved from the plan in `Opening/OfPlan.lean`).

## Not covered
The meaning of the code: the check says that it is accepted, `Midfall.Proofs.Algebra` what it
computes.

## References
`Midfall/Ir/Blocks/Opening/FinalMsm.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Open
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec
open OpeningSchedule (linQ linC)

variable {C : Ctx} {m : MainMap} {S : OpeningSchedule} {fs : Option (List String)}

/-! ### The powers of `x4` and `v` -/

/-- The scope after `k` powers of `x4`, around `ns`: the running product (`t`) or the power 0
    first, then the powers `1 … k`. -/
def pwNs (t : Bool) (ns : List String) : Nat → List String
  | 0 => (if t then "x4_pow_full" else idxName "x4_pow_" 0) :: ns
  | k + 1 => idxName "x4_pow_" (k + 1) :: pwNs t ns k

/-- What is in scope then. -/
theorem mem_pwNs {t : Bool} {ns : List String} {x : String} {k : Nat} :
    x ∈ pwNs t ns k ↔ (∃ j, 1 ≤ j ∧ j ≤ k ∧ x = idxName "x4_pow_" j) ∨
      x = (if t then "x4_pow_full" else idxName "x4_pow_" 0) ∨ x ∈ ns := by
  induction k with
  | zero =>
      rw [pwNs, List.mem_cons]
      constructor
      · exact Or.inr
      · rintro (⟨j, h1, h2, -⟩ | h)
        · omega
        · exact h
  | succ k ih =>
      rw [pwNs, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨j, h1, h2, rfl⟩ | h)
        · exact Or.inl ⟨k + 1, by omega, by omega, rfl⟩
        · exact Or.inl ⟨j, h1, by omega, rfl⟩
        · exact Or.inr h
      · rintro (⟨j, h1, h2, rfl⟩ | h)
        · by_cases e : j = k + 1
          · exact Or.inl (e ▸ rfl)
          · exact Or.inr (Or.inl ⟨j, h1, by omega, rfl⟩)
        · exact Or.inr (Or.inr h)

/-- The names around the powers stay in scope. -/
theorem pwNs_append (t : Bool) (ns : List String) (k : Nat) : ∃ xs, pwNs t ns k = xs ++ ns := by
  induction k with
  | zero => exact ⟨[_], rfl⟩
  | succ k ih => obtain ⟨xs, e⟩ := ih; exact ⟨_ :: xs, by rw [pwNs, e]; rfl⟩

/-- A name is fresh after the powers if it is no power's and was fresh before them. -/
theorem pwNs_fresh {t : Bool} {ns : List String} {x : String} {k : Nat}
    (h1 : ∀ j, x ≠ idxName "x4_pow_" j) (h2 : x ≠ "x4_pow_full") (h3 : x ∉ ns) :
    x ∉ pwNs t ns k := by
  rw [mem_pwNs]
  rintro (⟨j, -, -, e⟩ | e | h)
  · exact h1 j e
  · cases t
    · exact h1 0 e
    · exact h2 e
  · exact h3 h

/-- The next power's name is fresh. -/
theorem pwNs_next {t : Bool} {ns : List String} {k : Nat} (h : FreshB "x4_pow_" ns) :
    idxName "x4_pow_" (k + 1) ∉ pwNs t ns k := by
  rw [mem_pwNs]
  rintro (⟨j, -, h2, e⟩ | e | hn)
  · have := idxName_inj e; omega
  · cases t
    · have := idxName_inj e; omega
    · exact idxName_ne (by decide) _ e
  · exact h _ hn

/-- **The powers of `x4` and `v`**, for every number of sets and both variants. The bound after
    them has the powers `1 … n` and `v` in scope. -/
theorem x4_ok (hS : Sched C m S) {ns : List String} (hr : "r" ∈ ns) (hx : "x4" ∈ ns)
    (hq : "Q_EVAL_CPTR" ∈ ns) (hf : FreshB "x4_pow_" ns) (hfull : "x4_pow_full" ∉ ns)
    (hv : "v" ∉ ns) {n : Nat} (hn : 1 ≤ n) (t : Bool) :
    Acc C fs (cst ns rK (persD C.L true))
      (toACodeL (x4BlockPC n t (S.at' .fEval) "data" (S.ix .fEval)))
      (cst ("v" :: pwNs t ns n) rK (persD C.L true)) := by
  have h := hS.main
  let D := persD C.L true
  have sub : ∀ {x k}, x ∈ ns → x ∈ pwNs t ns k := fun h => mem_pwNs.mpr (Or.inr (Or.inr h))
  have pow : ∀ {j k}, 1 ≤ j → j ≤ k → idxName "x4_pow_" j ∈ pwNs t ns k := fun h1 h2 =>
    mem_pwNs.mpr (Or.inl ⟨_, h1, h2, rfl⟩)
  have hvk : ∀ j, idxName "x4_pow_" j ≠ "vk" := fun j => idxName_ne (by decide) j
  -- `v := addmod(v, mulmod(e, x4_pow_s, r), r)`
  have hterm : ∀ (e : PExpr) (s : Nat), 1 ≤ s → s ≤ n →
      e.toAExpr.ok C.L (cst ("v" :: pwNs t ns n) rK D) = true →
      Acc1 C fs (cst ("v" :: pwNs t ns n) rK D)
        (PCode.assign "v" (.op3 .addmod (pv "v") (pmulmod e (pv (idxName "x4_pow_" s)) (pv "r"))
          (pv "r"))).toACode (cst ("v" :: pwNs t ns n) rK D) := fun e s h1 h2 he =>
    asgR h (by
      have hr' : "r" ∈ "v" :: pwNs t ns n := List.mem_cons_of_mem _ (sub hr)
      have hp' : idxName "x4_pow_" s ∈ "v" :: pwNs t ns n := List.mem_cons_of_mem _ (pow h1 h2)
      simp only [PExpr.toAExpr, AExpr.ok, he, hr', hp', List.mem_cons_self, decide_true,
        Bool.and_self]) List.mem_cons_self (by decide) (by decide)
  unfold x4BlockPC
  dsimp only
  refine accApp (T1 := cst ("v" :: pwNs t ns n) rK D) (accApp (T1 := cst ("v" :: pwNs t ns n) rK D)
    (accApp (T1 := cst (pwNs t ns n) rK D) ?_ (accOne (letR h ?_ ?_ (sub hr) (by decide)))) ?_)
    (accOne (hterm _ n hn (Nat.le_refl _) (hS.ld_ok .fEval (by decide) (DLe.refl _ _))))
  · cases t
    · refine accCons (S2 := cst (pwNs false ns 0) rK D) (letR h rfl (hf 0) hr (hvk 0))
        (accRange _ (fun k => cst (pwNs false ns k) rK D) n fun k hk => ?_)
      refine letR h ?_ (pwNs_next hf) (sub hr) (hvk _)
      have hp : idxName "x4_pow_" k ∈ pwNs false ns k := by
        cases k with
        | zero => exact List.mem_cons_self
        | succ k => exact List.mem_cons_self
      exact mulr_ok (sub hr) (var_ok hp) (var_ok (sub hx))
    · refine accCons (S2 := cst (pwNs true ns 0) rK D) (letR h rfl hfull hr (by decide))
        (accRangeFlat _ (fun k => cst (pwNs true ns k) rK D) n fun k hk => ?_)
      have hp : "x4_pow_full" ∈ pwNs true ns k := mem_pwNs.mpr (Or.inr (Or.inl rfl))
      refine accCons (asgR h (mulr_ok (sub hr) (var_ok hp) (var_ok (sub hx))) hp (by decide)
        (by decide)) (accCons (letR h ?_ (pwNs_next hf) (sub hr) (hvk _)) accNil)
      simp [PExpr.toAExpr, AExpr.ok, hp]
  · simp [PExpr.toAExpr, AExpr.ok, sub hq]
  · exact pwNs_fresh (fun j => (idxName_ne (by decide) j).symm) (by decide) hv
  · refine accInv _ fun x hx' => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx'
    have hk' := List.mem_range.mp hk
    exact hterm _ (k + 1) (by omega) (by omega) (by simp [PExpr.toAExpr, AExpr.ok, sub hq])

/-! ### The sub-block -/

/-- **The entries of the multiplication are as the pairs need them**: the set's number is below the
    number of sets, the position is below 65, and a point is a point. -/
theorem entries_ok (hS : Sched C m S) {e : Nat × Nat × ComRef} (he : e ∈ S.entries) :
    EntryOk m S.sets.length e := by
  obtain ⟨⟨P, s⟩, hP, he⟩ := List.mem_flatMap.mp he
  obtain ⟨⟨c, i⟩, hc, rfl⟩ := List.mem_map.mp he
  have hP' := zip_mem hP
  have hc' := zip_mem hc
  have hPm := List.mem_of_getElem? hP'
  obtain ⟨-, -, h65, -, -, -⟩ := set_facts hS hPm
  have hi := (List.getElem?_eq_some_iff.mp hc').1
  exact ⟨(List.getElem?_eq_some_iff.mp hP').1, by dsimp only; omega,
    fun a ha => hS.room.coms P hPm c (List.mem_of_getElem? hc') a ha⟩

/-- The commitment to `f` and the named points are points of `data`. -/
theorem named_point (hS : Sched C m S) (w : OpeningWord) (hw : w.entry.2 + 4 ≤ 220) :
    IsPoint m (S.at' w) ∧ S.slot (S.at' w) = ("data", S.ix w) := by
  obtain ⟨h1, h2, h3⟩ := hS.room.theta
  have h : InData m (S.at' w) 4 := by simp only [InData, OpeningSchedule.at']; omega
  refine ⟨Or.inr h, ?_⟩
  unfold OpeningSchedule.slot
  rw [ite_eq_right (by rw [hS.dataA]; have := h.1; omega)]
  rfl

/-- **The call of the last multi-scalar multiplication and the store of `v`**: the frame's
    `5 msmTerms` words are written, and the output is four words of `data`. -/
theorem msmCall_ok (hS : Sched C m S) {sc : List String} (hr : "r" ∈ sc) (hs : "success" ∈ sc)
    (hv : "v" ∈ sc) (site : Nat) :
    Acc C fs (cst sc rK (msmD C.L S.msmTerms)) (toACodeL
      [flagCallIfPC "success" site
        { addr := 0x0c, inE := pm S.msmFrame.addr, inR := S.msmFrame.reg, inI := S.msmFrame.ix,
          inW := 5 * S.msmTerms, outE := S.adr .finalCom, outR := "data", outI := S.ix .finalCom,
          outW := 4, inF := .hexMin, outF := .hexMin },
       .store (S.adr .v) "data" (S.ix .v) (pv "v")])
      (fst' sc rK (persD C.L true)) := by
  have h := hS.main
  have hp := msmD_pers hS (k := S.msmTerms) (Nat.le_refl _)
  have hpos : 0 < S.msmTerms := Nat.succ_pos _
  have hdr : C.L.isRom "data" = false := h.isRom (by decide)
  have hfc := hS.namedRange .finalCom (k := 0) (n := 4) (by decide)
  have h0 := msm_at hS (i := 0) (by omega)
  have hl := msm_at hS (i := 5 * S.msmTerms - 1) (by omega)
  refine accCons (flagR h (Or.inl rfl) hs hr ?_ hp ?_) (accOne (hS.adrSt .v (by decide)
    (var_ok hv)))
  · have ha : (pm S.msmFrame.addr).toAExpr.stat rK =
        some (BitVec.ofNat 256 (C.L.addr "msm" 0)) := by
      rw [← h0.1]; rfl
    have hin : ∀ j < 5 * S.msmTerms, (msmD C.L S.msmTerms).has C.L "msm" (0 + j) = true :=
      fun j hj => by rw [DSet.has_write_iff]; exact Or.inl ⟨rfl, by omega, by omega⟩
    have hout : ∀ j < 4, (msmD C.L S.msmTerms).has C.L "data" (S.ix .finalCom + j) = true :=
      fun j hj => hp _ _ (persD_data h hS.ok true (by omega))
    exact io_ok rfl rfl rfl ha (hS.adr_ok .finalCom (by decide) _)
      (by change 0 + 5 * S.msmTerms ≤ (C.L.region "msm").words; omega) hfc hin hout hdr
  · exact persD_write h hS.ok hp _ _ _ (Or.inl ⟨rfl, hfc⟩)

/-- **The sub-block of the last multi-scalar multiplication**: from the cut, to a state where
    `success` is 0 if the call failed. -/
theorem finalMsm_ok (hS : Sched C m S) {ns : List String} (hns : Scope ns) (site : Nat) :
    Acc1 C fs (cst ns rK (persD C.L true)) (.block (toACodeL (S.finalMsmPC site)))
      (fst' ns rK (persD C.L true)) := by
  -- Strategy: the four reads, the powers of `x4` (`x4_ok`), the pairs (`pairs_ok`), the pair of
  -- the commitment to `f`, the call and the store (`msmCall_ok`).
  have h := hS.main
  obtain ⟨hne, -, -, -, -⟩ := (openingWf_iff S).mp hS.wf
  have hn : 1 ≤ S.sets.length := List.length_pos_iff.mpr hne
  let D := persD C.L true
  let s4 := "Q_EVAL_CPTR" :: "lin_one_minus_x_n" :: "lin_x_split" :: "x4" :: ns
  let s5 := "v" :: pwNs S.truncated s4 S.sets.length
  have hfr : ∀ b, (allNames.all fun s => idxFree b s) = true → idxFree b "Q_EVAL_CPTR" = true →
      idxFree b "lin_one_minus_x_n" = true → idxFree b "lin_x_split" = true →
      idxFree b "x4" = true → FreshB b s4 := fun b h0 h1 h2 h3 h4 =>
    (((hns.freshB h0).cons h4).cons h3).cons h2 |>.cons h1
  have hfull : "x4_pow_full" ∉ s4 := fresh_cons (by decide) (fresh_cons (by decide)
    (fresh_cons (by decide) (fresh_cons (by decide) hns.fresh)))
  have hv : "v" ∉ s4 := fresh_cons (by decide) (fresh_cons (by decide)
    (fresh_cons (by decide) (fresh_cons (by decide) hns.fresh)))
  have sub : ∀ {x}, x ∈ s4 → x ∈ s5 := fun h =>
    List.mem_cons_of_mem _ (mem_pwNs.mpr (Or.inr (Or.inr h)))
  have hps : PairScope S.sets.length 0 s5 := by
    refine ⟨sub (by simp [s4, hns.r]), List.mem_cons_self, ⟨sub (by simp [s4]), sub (by simp [s4])⟩,
      fun s h1 h2 => List.mem_cons_of_mem _ (mem_pwNs.mpr (Or.inl ⟨s, h1, h2, rfl⟩)),
      fun j _ => ⟨?_, ?_⟩⟩
    · exact fresh_cons (idxName_ne (by decide) j) (pwNs_fresh
        (fun i => idxName_apart (by decide) j i) (idxName_ne (by decide) j)
        (hfr _ (by decide) (by decide) (by decide) (by decide) (by decide) j))
    · exact fresh_cons (idxName_ne (by decide) j) (pwNs_fresh
        (fun i => idxName_apart (by decide) j i) (idxName_ne (by decide) j)
        (hfr _ (by decide) (by decide) (by decide) (by decide) (by decide) j))
  have hmt : S.msmTerms = (S.entries.map fun e => S.comTerms e.2.2).sum + 1 := rfl
  obtain ⟨xs, hx1, hx2⟩ := pairs_ok (fs := fs) hS S.entries 0 s5 hps
    (fun e he => entries_ok hS he) (by omega)
  rw [Nat.zero_add] at hx1 hx2
  obtain ⟨ys, hys⟩ := pwNs_append S.truncated s4 S.sets.length
  have hs5 : "success" ∈ xs ++ s5 := List.mem_append_right _ (sub (by simp [s4, hns.success]))
  obtain ⟨hf1, hf2⟩ := named_point hS .fCom (by decide)
  refine blockF (ns := ns) (ns' := xs ++ s5) (K' := rK) (D' := D) (accApp (accApp (accApp (accApp
    (T1 := cst s4 rK D) ?_ (x4_ok hS (by simp [s4, hns.r]) (by simp [s4]) (by simp [s4]) (hfr _
      (by decide) (by decide) (by decide) (by decide) (by decide)) hfull hv hn S.truncated))
    (Acc.strengthen hx2 (sle_cst (KLe.refl _) ?_))) (T2 := cst (xs ++ s5) rK
      (msmD C.L S.msmTerms)) ?_) (msmCall_ok hS hx1.r hs5 hx1.v site)) rfl
    (xs ++ "v" :: (ys ++ ["Q_EVAL_CPTR", "lin_one_minus_x_n", "lin_x_split", "x4"]))
    (by simp only [s5]; rw [hys]; simp [s4]) hns.r hns.success rfl (DLe.refl _ _)
  · exact accCons (letR h (hS.ld_ok .x4 (by decide) (DLe.refl _ _)) hns.fresh hns.r (by decide))
      (accCons (letR h (hS.ld_ok .quotient (by decide) (DLe.refl _ _))
        (fresh_cons (by decide) hns.fresh) (by simp [hns.r]) (by decide))
      (accCons (letR h (hS.winLd_ok .quotient (by decide) (DLe.refl _ _))
        (fresh_cons (by decide) (fresh_cons (by decide) hns.fresh)) (by simp [hns.r]) (by decide))
      (accCons (letR h (hS.ld_ok .qEvalCptr (by decide) (DLe.refl _ _))
        (fresh_cons (by decide) (fresh_cons (by decide) (fresh_cons (by decide) hns.fresh)))
        (by simp [hns.r]) (by decide)) accNil)))
  · intro q i hq
    rw [DSet.has_write_iff] at hq
    rcases hq with ⟨-, -, hq⟩ | ⟨hq, -⟩
    · omega
    · exact hq
  · have := pair_ok (fs := fs) (sc := xs ++ s5) (src := S.adr .fCom)
      (e := pv (idxName "x4_pow_" S.sets.length)) hS
      (k := (S.entries.map fun e => S.comTerms e.2.2).sum) (by omega) hf1 (fun _ => rfl) rfl
      (fun _ _ => var_ok (hx1.pow _ hn (Nat.le_refl _)))
    rw [hf2] at this
    exact this

end Midfall.Proofs.Coverage.Open
