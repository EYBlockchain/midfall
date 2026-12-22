import Midfall.Proofs.Coverage.Sections.Opening.EvalSets
import Midfall.Proofs.Coverage.Sections.Opening.FEval

/-!
# Midfall.Proofs.Coverage.Sections.Opening.Pairs: the pairs of the last multiplication

## Purpose
The last multiplication's input is a list of pairs, a point (4 words) and a scalar (1 word), as many
as the plan has commitments. This file shows that all of them are written in order, for every plan.
Layer: coverage (SPEC §3, §11).

## Main definitions
* `msmD L k`: the slots after the first `k` pairs are written.
* `PairScope n k sc`: the names that the pairs read, and those that are still free.
* `EntryOk m n e`: what the pairs of one commitment need.

## Main statements
* `pair_ok`: one pair. `linearized_ok`: the pairs of the linearized commitment.
* `pairs_ok`: **the pairs of a list of commitments**, from pair `k` to pair `k + Σ terms`.

## Proof strategy
Induction on the list of commitments. The frame is above the selector sums, so nothing that is read
is overwritten. The names of a linearized commitment's two scalars carry the number of its first
pair, so they are new each time.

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

/-! ### The frame of the multiplication -/

/-- The slots after the first `k` pairs of the frame are written. -/
abbrev msmD (L : Layout) (k : Nat) : DSet := (persD L true).write L "msm" 0 (5 * k)

/-- The frame's words, for the pairs below `msmTerms`: their addresses, and that they are inside
    the region and above the selector sums. -/
theorem msm_at (hS : Sched C m S) {i : Nat} (hi : i < 5 * S.msmTerms) :
    S.scratch + 32 * i = C.L.addr "msm" i ∧ i < (C.L.region "msm").words := by
  have h1 := hS.room.msm
  obtain ⟨-, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hS.ok
  simp only [Layout.addr, hS.main.msm, hS.room.scratch.1, true_and]
  omega

/-- The frame is above the selector sums: `persD` stays. -/
theorem msmD_pers (hS : Sched C m S) {k : Nat} (hk : k ≤ S.msmTerms) :
    DLe C.L (persD C.L true) (msmD C.L k) := by
  have h1 := hS.room.msm
  have hb := C.L.bounded "msm"
  obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hS.ok
  refine persD_write hS.main hS.ok (DLe.refl _ _) _ _ _ (Or.inr (Or.inr (Or.inr ?_)))
  simp only [Layout.addr, hS.main.msm, hS.main.sel, ite_true] at hb ⊢
  omega

/-- **A pair is written**: the point at the address `a`, four words, and its scalar `e`, one word.
    Hypotheses: `k` is below the number of pairs; `src` is an accepted expression for the address
    `a` of a point; `e` is accepted wherever `persD` holds. -/
theorem pair_ok (hS : Sched C m S) {sc : List String} {k a : Nat} {src e : PExpr}
    (hk : k < S.msmTerms) (ha : IsPoint m a) (hso : ∀ D, src.toAExpr.ok C.L (cst sc rK D) = true)
    (hss : src.toAExpr.stat rK = some (BitVec.ofNat 256 a))
    (he : ∀ D, DLe C.L (persD C.L true) D → e.toAExpr.ok C.L (cst sc rK D) = true) :
    Acc C fs (cst sc rK (msmD C.L k)) (toACodeL (pairPC S.msmFrame k src (S.slot a) e))
      (cst sc rK (msmD C.L (k + 1))) := by
  have h := hS.main
  have hp := msmD_pers hS (k := k) (by omega)
  obtain ⟨p1, p2, p3⟩ := hS.point ha hp
  have m0 := msm_at hS (i := 5 * k) (by omega)
  have m3 := msm_at hS (i := 5 * k + 3) (by omega)
  have m4 := msm_at hS (i := 5 * k + 4) (by omega)
  have hcode : toACodeL (pairPC S.msmFrame k src (S.slot a) e) =
      [.copyM (.lit (S.scratch + 160 * k)) "msm" (0 + 5 * k) src.toAExpr
          (S.slot a).1 (S.slot a).2 4,
       .store (.lit (S.scratch + 160 * k + 128)) "msm" (0 + 5 * k + 4) e.toAExpr] := rfl
  rw [hcode, Nat.zero_add]
  let D1 := (msmD C.L k).write C.L "msm" (5 * k) 4
  have hD1 : DLe C.L ((persD C.L true).write C.L "msm" 0 (5 * k + 4)) D1 := dle_write _ _ _ _ _
  have hp1 : DLe C.L (persD C.L true) D1 := by
    refine persD_write h hS.ok hp _ _ _ (Or.inr (Or.inr (Or.inr ?_)))
    have hb := C.L.bounded "msm"
    have h1 := hS.room.msm
    obtain ⟨⟨_, _, _, _, _, _, _, _, _⟩, _, _, _, _, _, _, _, _, _⟩ := (MainMap.ok_iff m).mp hS.ok
    simp only [Layout.addr, h.msm, h.sel, ite_true] at hb ⊢
    omega
  refine Acc.cons (T1 := cst sc rK D1) ?_ (accOne ?_)
  · refine copyE rfl ?_ (hso _) (by rw [hss, ← p1]) (by omega) p2 (h.isRom (by decide)) p3
    rw [← m0.1]
    simp only [AExpr.stat]
    congr 2; omega
  · refine Acc1.weaken (storeE rfl ?_ (by omega) (h.isRom (by decide)) (he _ hp1))
      (sle_cst (KLe.refl _) ?_)
    · rw [← m4.1]
      simp only [AExpr.stat]
      congr 2; omega
    · have h2 := dle_write C.L (persD C.L true) "msm" (5 * k + 4) 1
      rw [show 5 * k + 4 + 1 = 5 * (k + 1) by omega] at h2
      exact DLe.trans h2 (hD1.write _ _ _)

/-! ### The scope of the pairs -/

/-- **The scope while pairs are written**, `k` of them: the names the pairs read are there, and the
    names of the scalars of a linearized commitment from pair `k` on are not. `n` is the number of
    sets. -/
structure PairScope (n k : Nat) (sc : List String) : Prop where
  /-- The modulus. -/
  r : "r" ∈ sc
  /-- The value of the last opening. -/
  v : "v" ∈ sc
  /-- What the linearized commitment reads. -/
  lin : "lin_x_split" ∈ sc ∧ "lin_one_minus_x_n" ∈ sc
  /-- The powers of `x4`. -/
  pow : ∀ s, 1 ≤ s → s ≤ n → idxName "x4_pow_" s ∈ sc
  /-- The scalars still to come. -/
  fresh : ∀ j, k ≤ j → linQ j ∉ sc ∧ linC j ∉ sc

/-- More pairs, same names. -/
theorem PairScope.mono {n k k' : Nat} {sc : List String} (h : PairScope n k sc) (hk : k ≤ k') :
    PairScope n k' sc := ⟨h.r, h.v, h.lin, h.pow, fun j hj => h.fresh j (by omega)⟩

/-- The two scalars of a linearized commitment are declared. -/
theorem PairScope.cons {n k k' : Nat} {sc : List String} (h : PairScope n k sc) (hk : k < k') :
    PairScope n k' (linC k :: linQ k :: sc) := by
  have sub : ∀ {x}, x ∈ sc → x ∈ linC k :: linQ k :: sc := fun h =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  refine ⟨sub h.r, sub h.v, ⟨sub h.lin.1, sub h.lin.2⟩, fun s h1 h2 => sub (h.pow s h1 h2),
    fun j hj => ⟨fun hn => ?_, fun hn => ?_⟩⟩
  · rcases List.mem_cons.mp hn with e | hn
    · exact idxName_apart (by decide) _ _ e
    · rcases List.mem_cons.mp hn with e | hn
      · have := idxName_inj e; omega
      · exact (h.fresh j (by omega)).1 hn
  · rcases List.mem_cons.mp hn with e | hn
    · have := idxName_inj e; omega
    · rcases List.mem_cons.mp hn with e | hn
      · exact idxName_apart (by decide) _ _ e
      · exact (h.fresh j (by omega)).2 hn

/-- **The scalar of commitment `i` of set `s`** is accepted: the powers it reads are in scope or in
    their window. -/
theorem scalarOf_ok (hS : Sched C m S) {n k s i : Nat} {sc : List String} (hsc : PairScope n k sc)
    (hs : s < n) (hi : i < 65) {D : DSet} (hD : DLe C.L (persD C.L true) D) :
    (S.scalarOf s i).toAExpr.ok C.L (cst sc rK D) = true := by
  have hx : (S.winLd .x1Powers i).toAExpr.ok C.L (cst sc rK D) = true :=
    hS.winLd_ok .x1Powers (by simp only [OpeningWord.entry]; omega) hD
  unfold OpeningSchedule.scalarOf
  dsimp only
  split
  · split
    · rfl
    · exact hx
  · have hp := hsc.pow s (by omega) (by omega)
    split
    · exact var_ok hp
    · exact mulr_ok hsc.r hx (var_ok hp)

/-! ### The linearized commitment -/

/-- A limb of the quotient's commitment is a point of `data`. -/
theorem limb_point (hS : Sched C m S) {j : Nat} (hj : j < S.numQuotients) :
    IsPoint m (S.limbMptr + 128 * j) := by
  obtain ⟨-, h1, h2, h3⟩ := hS.room.limbs
  refine Or.inr ⟨?_, ?_, ?_⟩ <;> omega

/-- A selector sum is a word of `sel`, read at its address. -/
theorem sel_ok (hS : Sched C m S) {j : Nat} (hj : j < S.selectorComs.length) {sc : List String}
    {D : DSet} (hD : DLe C.L (persD C.L true) D) :
    (PExpr.load (padd (pn "SELECTOR_ACC_MPTR" S.selMptr) (pm (32 * j))) "sel" j).toAExpr.ok C.L
      (cst sc rK D) = true := by
  have hw : j < (C.L.region "sel").words := by
    rw [hS.main.sel]; have := hS.room.scratch.2; dsimp only; omega
  have hst : (padd (pn "SELECTOR_ACC_MPTR" S.selMptr) (pm (32 * j))).toAExpr.stat rK =
      some (BitVec.ofNat 256 (C.L.addr "sel" j)) := by
    simp only [Layout.addr, hS.main.sel, ← hS.selA]; exact stat_add _ _ _
  simp only [PExpr.toAExpr] at hst ⊢
  simp only [AExpr.ok, hst, slotOk, hw, hD _ _ (persD_sel hw), decide_true, Bool.and_self]

/-- **The linearized commitment**: two scalars, then one pair for each limb and for each simple
    selector. -/
theorem linearized_ok (hS : Sched C m S) {n k : Nat} {sc : List String} (hsc : PairScope n k sc)
    (hk : k + S.linTerms ≤ S.msmTerms) {e : PExpr}
    (he : ∀ D, DLe C.L (persD C.L true) D → e.toAExpr.ok C.L (cst sc rK D) = true) :
    Acc C fs (cst sc rK (msmD C.L k)) (toACodeL (S.linearizedPC S.msmFrame k e))
      (cst (linC k :: linQ k :: sc) rK (msmD C.L (k + S.linTerms))) := by
  have h := hS.main
  obtain ⟨f1, f2⟩ := hsc.fresh k (Nat.le_refl _)
  have hq := idxName_apart (b := "lin_cur_scalar_") (b' := "lin_query_scalar_") (by decide) k k
  have hlt : S.linTerms = S.numQuotients + S.selectorComs.length := rfl
  let s2 := linC k :: linQ k :: sc
  have sub : ∀ {x}, x ∈ sc → x ∈ s2 := fun h =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
  refine accApp (T1 := cst s2 rK (msmD C.L (k + S.numQuotients))) (accApp
    (T1 := cst s2 rK (msmD C.L k)) (accCons (letR h (he _ (msmD_pers hS (by omega))) f1 hsc.r
      (idxName_ne (by decide) _)) (accCons (letR h (mulr_ok ?_ (var_ok List.mem_cons_self)
      (var_ok ?_)) (fresh_cons hq f2) ?_ (idxName_ne (by decide) _)) accNil)) ?_) ?_
  · exact List.mem_cons_of_mem _ hsc.r
  · exact List.mem_cons_of_mem _ hsc.lin.2
  · exact List.mem_cons_of_mem _ hsc.r
  · refine accRangeFlat (S.limbPC S.msmFrame k) (fun j => cst s2 rK (msmD C.L (k + j)))
      S.numQuotients fun j hj => ?_
    refine accApp (T1 := cst s2 rK (msmD C.L (k + j + 1)))
      (pair_ok hS (by omega) (limb_point hS hj) (fun _ => rfl) (stat_add _ _ _)
        (fun _ _ => var_ok List.mem_cons_self)) ?_
    split
    · exact accNil
    · exact accOne (asgR h (mulr_ok (sub hsc.r) (var_ok List.mem_cons_self)
        (var_ok (sub hsc.lin.1))) List.mem_cons_self (idxName_ne (by decide) _)
        (idxName_ne (by decide) _))
  · have := accZipFlat (C := C) (fs := fs)
      (fun x : Nat × Nat => S.selectorPC S.msmFrame k x.2 x.1)
      (fun j => cst s2 rK (msmD C.L (k + S.numQuotients + j))) S.selectorComs 0 fun j a ha => by
        have hj := (List.getElem?_eq_some_iff.mp ha).1
        rw [Nat.zero_add]
        exact pair_ok hS (by omega) (hS.room.selComs a (List.mem_of_getElem? ha)) (fun _ => rfl)
          rfl (fun D hD => mulr_ok (sub hsc.r) (var_ok (List.mem_cons_of_mem _ List.mem_cons_self))
            (sel_ok hS hj hD))
    simp only [Nat.zero_add, Nat.add_zero] at this
    rw [Nat.add_assoc k] at this
    exact this

/-! ### All pairs -/

/-- What the pairs of a commitment need: its set and its position have their powers, and a point
    is a point. -/
def EntryOk (m : MainMap) (n : Nat) (e : Nat × Nat × ComRef) : Prop :=
  e.1 < n ∧ e.2.1 < 65 ∧ ∀ a, e.2.2 = .point a → IsPoint m a

/-- **The pairs of a list of commitments.** The scope at the end has the scope at the start behind
    the scalars of the linearized commitments. -/
theorem pairs_ok (hS : Sched C m S) {n : Nat} : ∀ (es : List (Nat × Nat × ComRef)) (k : Nat)
    (sc : List String), PairScope n k sc → (∀ e ∈ es, EntryOk m n e) →
    k + (es.map fun e => S.comTerms e.2.2).sum ≤ S.msmTerms →
    ∃ xs, PairScope n (k + (es.map fun e => S.comTerms e.2.2).sum) (xs ++ sc) ∧
      Acc C fs (cst sc rK (msmD C.L k)) (toACodeL (S.pairsPC S.msmFrame k es))
        (cst (xs ++ sc) rK (msmD C.L (k + (es.map fun e => S.comTerms e.2.2).sum)))
  | [], k, sc, hsc, _, _ => ⟨[], hsc, accNil⟩
  | (s, i, c) :: es, k, sc, hsc, hes, hk => by
      obtain ⟨h1, h2, h3⟩ := hes _ List.mem_cons_self
      rw [List.map_cons, List.sum_cons] at hk ⊢
      dsimp only at h1 h2 h3 hk ⊢
      have hone : ∃ ys, PairScope n (k + S.comTerms c) (ys ++ sc) ∧
          Acc C fs (cst sc rK (msmD C.L k)) (toACodeL (S.comPairsPC S.msmFrame k s i c))
            (cst (ys ++ sc) rK (msmD C.L (k + S.comTerms c))) := by
        cases c with
        | point a =>
            exact ⟨[], hsc.mono (Nat.le_add_right _ _), pair_ok hS (by
              simp only [OpeningSchedule.comTerms] at hk; omega) (h3 a rfl) (fun _ => rfl) rfl
              (fun D hD => scalarOf_ok hS hsc h1 h2 hD)⟩
        | identity => exact ⟨[], hsc, accNil⟩
        | linearization =>
            have h0 := hS.room.limbs.1
            refine ⟨[linC k, linQ k], hsc.cons ?_, linearized_ok hS hsc ?_
              (fun D hD => scalarOf_ok hS hsc h1 h2 hD)⟩
            · simp only [OpeningSchedule.comTerms, OpeningSchedule.linTerms]; omega
            · simp only [OpeningSchedule.comTerms] at hk; omega
      obtain ⟨ys, hy1, hy2⟩ := hone
      obtain ⟨xs, hx1, hx2⟩ := pairs_ok hS es _ _ hy1
        (fun e he => hes e (List.mem_cons_of_mem _ he)) (by omega)
      refine ⟨xs ++ ys, ?_, ?_⟩
      · rw [List.append_assoc, ← Nat.add_assoc]; exact hx1
      · rw [List.append_assoc, ← Nat.add_assoc]; exact accApp hy2 hx2

end Midfall.Proofs.Coverage.Open
