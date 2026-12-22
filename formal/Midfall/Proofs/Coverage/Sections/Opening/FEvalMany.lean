import Midfall.Proofs.Coverage.Sections.Opening.FEval

/-!
# Midfall.Proofs.Coverage.Sections.Opening.FEvalMany: sets of two points or more

## Purpose
The block of a point set with `n ≥ 2` points: one call of `scalar_inv` inverts the product of `2n`
values, and a walk back gives the inverse of each. Layer: coverage (SPEC §3, §11).

## Main definitions
* `bqNs n hd k`: the scope after the call and `k` steps back.
* `endNs n hd`: the scope at the end of the block.

## Main statements
* `dxlb_ok`, `prefix_ok`: the values to invert, and their prefix products.
* `back_ok`: the walk back declares all inverses.
* `many_ok`: **the whole block keeps the bound.**

## Proof strategy
One lemma for each group of statements, in the order of the text; between two groups only the scope
changes. The walk back goes down, so its lemma is an induction on the number of steps (`accDown`).

## Assumptions
The facts `Sched` about the schedule (proved from the plan in `Opening/OfPlan.lean`).
`hsi`: the helper `scalar_inv` has its signature in the table.

## Not covered
The meaning of the code: the check says that it is accepted, `Midfall.Proofs.Algebra` what it
computes.

## References
`Midfall/Ir/Blocks/Opening/FEval.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Open
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

variable {C : Ctx} {m : MainMap} {S : OpeningSchedule} {fs : Option (List String)}

/-- A walk down a range: statement group `i` goes from the bound `T (i + 1)` to `T i`. -/
theorem accDown (g : Nat → List PCode) (T : Nat → SState) : ∀ n : Nat,
    (∀ i < n, Acc C fs (T (i + 1)) (toACodeL (g i)) (T i)) →
    Acc C fs (T n) (toACodeL ((List.range n).reverse.flatMap g)) (T 0)
  | 0, _ => Acc.nil (SLe.refl _ _)
  | n + 1, h => by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.flatMap_cons]
      exact accApp (h n (by omega)) (accDown g T n fun i hi => h i (by omega))

section Many
variable {R n : Nat} {hd : List String}

/-- An input of the inversion is in scope after the denominators. -/
theorem inV_mem {i : Nat} (hi : i < 2 * n) : inV n i ∈ fam "lbasis_" n (fam "dx_" n hd) := by
  unfold inV
  split
  · next h => exact fam_sub _ (fam_idx _ h)
  · exact fam_idx _ (by omega)

/-- An input of the inversion is in scope before the call. -/
theorem inV_pre {i : Nat} (hi : i < 2 * n) : inV n i ∈ preNs n hd := fam_sub _ (inV_mem hi)

/-- The names around are in scope before the call. -/
theorem pre_sub {x : String} (h : x ∈ hd) : x ∈ preNs n hd := fam_sub _ (fam_sub _ (fam_sub _ h))

/-- **The differences and the basis denominators.** -/
theorem dxlb_ok (h : IsMain C.L m) (hh : SetScope R hd) {ix : List Nat}
    (hix : ∀ j < ix.length, ix.getD j 0 < R) {D : DSet} :
    Acc C fs (cst hd rK D) (toACodeL (dxPC ix ++ lbasisPC ix))
      (cst (fam "lbasis_" ix.length (fam "dx_" ix.length hd)) rK D) := by
  obtain ⟨hr, h3, -, -, -⟩ := hh.vars
  obtain ⟨f1, f2, -, -, -, -⟩ := hh.idx
  let s1 := fam "dx_" ix.length hd
  refine accApp (T1 := cst s1 rK D) ?_ ?_
  · refine accRange (fun j => PCode.letE (dxV j) (psubr (pv "x3") (pv (rotV (ix.getD j 0)))))
      (fun j => cst (fam "dx_" j hd) rK D) ix.length fun j hj => ?_
    have hr' : "r" ∈ fam "dx_" j hd := fam_sub _ hr
    exact letR h (subr_ok hr' (var_ok (fam_sub _ h3)) (var_ok (fam_sub _ (hh.rot _ (hix j hj)))))
      (fam_next (f1 j)) hr' (idxName_ne (by decide) _)
  · refine accRangeFlat (fun j => PCode.letE (lbV j) (pd 1) :: lbasisStepsPC ix j)
      (fun j => cst (fam "lbasis_" j s1) rK D) ix.length fun j hj => ?_
    have hr' : ∀ k, "r" ∈ fam "lbasis_" k s1 := fun k => fam_sub _ (fam_sub _ hr)
    have hrot : ∀ k < ix.length, rotV (ix.getD k 0) ∈ fam "lbasis_" (j + 1) s1 := fun k hk =>
      fam_sub _ (fam_sub _ (hh.rot _ (hix k hk)))
    refine accCons (S2 := cst (fam "lbasis_" (j + 1) s1) rK D) (letR h rfl
      (fam_next (f2.fam (by decide) j)) (hr' j) (idxName_ne (by decide) _))
      (accInv _ fun x hx => ?_)
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    have hk' := List.mem_range.mp (List.mem_filter.mp hk).1
    have hl : lbV j ∈ fam "lbasis_" (j + 1) s1 := fam_idx _ (by omega)
    exact asgR h (mulr_ok (hr' _) (var_ok hl) (subr_ok (hr' _) (var_ok (hrot j hj))
      (var_ok (hrot k hk')))) hl (idxName_ne (by decide) _) (idxName_ne (by decide) _)

/-- **The prefix products** of the `2n` inputs, `n ≥ 1`. -/
theorem prefix_ok (h : IsMain C.L m) (hh : SetScope R hd) (hn : 1 ≤ n) {D : DSet} :
    Acc C fs (cst (fam "lbasis_" n (fam "dx_" n hd)) rK D) (toACodeL (prefixPC n))
      (cst (preNs n hd) rK D) := by
  obtain ⟨hr, -, -, -, -⟩ := hh.vars
  obtain ⟨-, -, f3, -, -, -⟩ := hh.idx
  let s2 := fam "lbasis_" n (fam "dx_" n hd)
  have hr2 : "r" ∈ s2 := fam_sub _ (fam_sub _ hr)
  have f3' : FreshB "bp_" s2 := (f3.fam (by decide)).fam (by decide)
  have := accRange (C := C) (fs := fs)
    (fun i => PCode.letE (bpV (i + 1)) (pmulr (pv (bpV i)) (pv (inV n (i + 1)))))
    (fun i => cst (fam "bp_" (i + 1) s2) rK D) (2 * n - 1) fun i hi =>
      letR h (mulr_ok (fam_sub _ hr2) (var_ok (fam_idx _ (by omega)))
        (var_ok (fam_sub _ (inV_mem (by omega))))) (fam_next (f3' _)) (fam_sub _ hr2)
        (idxName_ne (by decide) _)
  rw [show 2 * n - 1 + 1 = 2 * n by omega] at this
  exact accCons (letR h (var_ok (inV_mem (by omega))) (f3' 0) hr2 (idxName_ne (by decide) _)) this

/-- The scope after the call and `k` steps back. -/
abbrev bqNs (n : Nat) (hd : List String) (k : Nat) : List String := invNs n ("bq" :: preNs n hd) k

/-- The names before the call stay in scope. -/
theorem bq_sub {x : String} {k : Nat} (h : x ∈ preNs n hd) : x ∈ bqNs n hd k :=
  mem_invNs.mpr (Or.inr (List.mem_cons_of_mem _ h))

/-- The next inverse's name is fresh. -/
theorem inv_next (hh : SetScope R hd) {k : Nat} (hk : k < 2 * n) :
    invV n (2 * n - 1 - k) ∉ bqNs n hd k := by
  obtain ⟨-, -, -, f4, f5, -⟩ := hh.idx
  rw [mem_invNs]
  rintro (⟨j, hj, e⟩ | hn)
  · have := invV_inj e; omega
  · exact invV_fresh
      ((((f4.fam (by decide)).fam (by decide)).fam (by decide)).cons (by decide))
      ((((f5.fam (by decide)).fam (by decide)).fam (by decide)).cons (by decide)) hn

/-- **The walk back** declares the inverses of all inputs. -/
theorem back_ok (h : IsMain C.L m) (hh : SetScope R hd) (hn : 1 ≤ n) {D : DSet} :
    Acc C fs (cst ("bq" :: preNs n hd) rK D) (toACodeL (backPC n))
      (cst (bqNs n hd (2 * n)) rK D) := by
  obtain ⟨hr, -, -, -, -⟩ := hh.vars
  have hr' : ∀ k, "r" ∈ bqNs n hd k := fun k => bq_sub (pre_sub hr)
  have hbq : ∀ k, "bq" ∈ bqNs n hd k := fun k => mem_invNs.mpr (Or.inr List.mem_cons_self)
  have hv : ∀ i, invV n i ≠ "vk" := fun i => invV_ne (by decide) (by decide)
  have h1 := accDown (C := C) (fs := fs) (backStepPC n)
    (fun i => cst (bqNs n hd (2 * n - 1 - i)) rK D) (2 * n - 1) fun i hi => by
      have e : 2 * n - 1 - i = 2 * n - 1 - (i + 1) + 1 := by omega
      have e2 : 2 * n - 1 - (2 * n - 1 - (i + 1)) = i + 1 := by omega
      have hf := inv_next hh (k := 2 * n - 1 - (i + 1)) (n := n) (by omega)
      rw [e2] at hf
      have hs : bqNs n hd (2 * n - 1 - i) =
          invV n (i + 1) :: bqNs n hd (2 * n - 1 - (i + 1)) := by
        rw [e, bqNs, invNs, e2]
      rw [hs]
      refine accCons (letR h (mulr_ok (hr' _) (var_ok (hbq _)) (var_ok (bq_sub ?_))) hf (hr' _)
        (hv _)) (accCons (asgR h (mulr_ok ?_ (var_ok ?_) (var_ok ?_)) ?_ (by decide) (by decide))
        accNil)
      · exact fam_idx _ (by omega)
      · exact List.mem_cons_of_mem _ (hr' _)
      · exact List.mem_cons_of_mem _ (hbq _)
      · exact List.mem_cons_of_mem _ (bq_sub (inV_pre (by omega)))
      · exact List.mem_cons_of_mem _ (hbq _)
  simp only [Nat.sub_self, Nat.sub_zero] at h1
  have hf := inv_next hh (k := 2 * n - 1) (n := n) (by omega)
  have hs : bqNs n hd (2 * n) = invV n 0 :: bqNs n hd (2 * n - 1) := by
    have : 2 * n = 2 * n - 1 + 1 := by omega
    rw [bqNs, this, invNs]; congr 1; congr 1; omega
  rw [Nat.sub_self] at hf
  rw [hs]
  exact accApp h1 (accOne (letR h (var_ok (hbq _)) hf (hr' _) (hv _)))

/-- Every inverse is in scope after the walk back. -/
theorem invV_mem {i : Nat} (hi : i < 2 * n) : invV n i ∈ bqNs n hd (2 * n) :=
  mem_invNs.mpr (Or.inl ⟨2 * n - 1 - i, by omega, by congr 1; omega⟩)

/-- The scope at the end of a set's block. -/
def endNs (n : Nat) (hd : List String) : List String :=
  fam "term_" n ("eval" :: "den_inv" :: bqNs n hd (2 * n))

/-- **The product of the inverses, the terms and the Horner step.** -/
theorem tail_ok (hS : Sched C m S) (hh : SetScope R hd) (hn : 1 ≤ n) {A s off : Nat}
    (hoff : off + n ≤ 56) :
    Acc C fs (cst (bqNs n hd (2 * n)) rK (persD C.L true))
      (toACodeL (denPC n ++ termsPC (fEvalOf S A) s off n ++ [hornerPC]))
      (cst (endNs n hd) rK (persD C.L true)) := by
  have h := hS.main
  obtain ⟨hr, -, h2, hf, hq⟩ := hh.vars
  obtain ⟨-, -, -, -, -, f6⟩ := hh.idx
  obtain ⟨-, -, o3, -, o5⟩ := hh.one
  let s7 := bqNs n hd (2 * n)
  have sub7 : ∀ {x}, x ∈ hd → x ∈ s7 := fun h => bq_sub (pre_sub h)
  have fresh7 : ∀ x : String, x ∉ hd → idxFree "dx_" x = true → idxFree "lbasis_" x = true →
      idxFree "bp_" x = true → x ≠ "bq" → idxFree "dx_inv_" x = true →
      idxFree "lbasis_inv_" x = true → x ∉ s7 := by
    intro x h0 h1 h2 h3 h4 h5 h6 hx
    rcases mem_invNs.mp hx with ⟨j, -, e⟩ | hx
    · exact invV_ne h5 h6 e.symm
    · exact fresh_cons h4 (fam_fresh (idxName_ne h3) (fam_fresh (idxName_ne h2)
        (fam_fresh (idxName_ne h1) h0))) hx
  have hdx : ∀ j < n, dxiV j ∈ s7 := fun j hj => by
    have := invV_mem (hd := hd) (show j < 2 * n by omega)
    rwa [invV, ite_eq_left hj] at this
  have hlb : ∀ j < n, lbiV j ∈ s7 := fun j hj => by
    have := invV_mem (hd := hd) (show n + j < 2 * n by omega)
    rwa [invV, ite_eq_right (by omega), Nat.add_sub_cancel_left] at this
  let s8 := "den_inv" :: s7
  let s9 := "eval" :: s8
  have sub9 : ∀ {k x}, x ∈ s7 → x ∈ fam "term_" k s9 := fun h =>
    fam_sub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
  have hr9 : ∀ k, "r" ∈ fam "term_" k s9 := fun k => sub9 (sub7 hr)
  have he9 : ∀ k, "eval" ∈ fam "term_" k s9 := fun k => fam_sub _ List.mem_cons_self
  have ft : FreshB "term_" s9 := by
    refine FreshB.cons (by decide) (FreshB.cons (by decide) (FreshB.inv (by decide) (by decide)
      (FreshB.cons (by decide) ?_)))
    exact ((f6.fam (by decide)).fam (by decide)).fam (by decide)
  refine accApp (accApp (T1 := cst s8 rK (persD C.L true)) ?_
    (T2 := cst (endNs n hd) rK (persD C.L true)) ?_) ?_
  · refine accCons (letR h (var_ok (hdx 0 hn)) (fresh7 _ o5 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)) (sub7 hr) (by decide)) (accInv _ fun x hx => ?_)
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj' := List.mem_range.mp hj
    exact asgR h (mulr_ok (List.mem_cons_of_mem _ (sub7 hr)) (var_ok List.mem_cons_self)
      (var_ok (List.mem_cons_of_mem _ (hdx _ (by omega))))) List.mem_cons_self (by decide)
      (by decide)
  · refine accCons (S2 := cst s9 rK (persD C.L true)) (letR h (mulr_ok ?_ (proofEval_ok s ?_)
      (var_ok List.mem_cons_self)) (fresh_cons (by decide) (fresh7 _ o3 (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide))) ?_ (by decide)) ?_
    · exact List.mem_cons_of_mem _ (sub7 hr)
    · exact List.mem_cons_of_mem _ (sub7 hq)
    · exact List.mem_cons_of_mem _ (sub7 hr)
    · refine accRangeFlat (termPC (fEvalOf S A) off) (fun j => cst (fam "term_" j s9) rK
        (persD C.L true)) n fun j hj => ?_
      refine accCons (S2 := cst (fam "term_" (j + 1) s9) rK (persD C.L true))
        (letR h (mulr_ok (hr9 _) (mulr_ok (hr9 _) (setEval_ok hS (by omega)
        (DLe.refl _ _)) (var_ok (sub9 (hdx j hj)))) (var_ok (sub9 (hlb j hj)))) (fam_next (ft j))
        (hr9 _) (idxName_ne (by decide) _)) (accCons (asgR h (subr_ok (hr9 (j + 1)) (var_ok (he9 _))
        (var_ok (fam_idx _ (by omega)))) (he9 _) (by decide) (by decide)) accNil)
  · exact accOne (horner_ok h (hr9 n) (sub9 (sub7 h2)) (sub9 (sub7 hf)) (he9 n))

/-- **The block of a set of two points or more.** -/
theorem many_ok (hS : Sched C m S)
    (hsi : C.F.lookup "scalar_inv" = some (scalarInvPF m.frame 0).sig.2)
    (hh : SetScope R hd) {ix : List Nat} (hn : 1 ≤ ix.length)
    (hix : ∀ j < ix.length, ix.getD j 0 < R) {s off site : Nat} (hoff : off + ix.length ≤ 56) :
    Acc C fs (cst hd rK (persD C.L true)) (toACodeL (manyPC (fEvalOf S m.frame) s off site ix))
      (cst (endNs ix.length hd) rK (persD C.L true)) := by
  have h := hS.main
  obtain ⟨hr, -, -, -, -⟩ := hh.vars
  obtain ⟨-, -, -, o4, -⟩ := hh.one
  have hbq : "bq" ∉ preNs ix.length hd := fam_fresh (idxName_ne (by decide))
    (fam_fresh (idxName_ne (by decide)) (fam_fresh (idxName_ne (by decide)) o4))
  have hcode : manyPC (fEvalOf S m.frame) s off site ix =
      ((((dxPC ix ++ lbasisPC ix) ++ prefixPC ix.length) ++
        [siCallPC "bq" (bpV (2 * ix.length - 1)) site m.frame]) ++ backPC ix.length) ++
        (denPC ix.length ++ termsPC (fEvalOf S m.frame) s off ix.length ++ [hornerPC]) := by
    simp only [manyPC, List.append_assoc]; rfl
  rw [hcode]
  refine accApp (accApp (accApp (accApp (dxlb_ok h hh hix) (prefix_ok h hh hn))
    (accOne (siR h hS.ok rfl hsi (fam_idx _ (by omega)) hbq (pre_sub hr) (idxName_ne (by decide) _)
      (by decide)))) (back_ok h hh hn)) (tail_ok hS hh hn hoff)

end Many

end Midfall.Proofs.Coverage.Open
