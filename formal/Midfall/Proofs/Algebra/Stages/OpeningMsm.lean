import Midfall.Proofs.Algebra.Stages.OpeningGroups
import Midfall.Reference.AccumulatorVerdict

/-!
# Midfall.Proofs.Algebra.Stages.OpeningMsm: the values at the end of Rust's opening argument

## Purpose
The part of the comparison with the Reference (`Stages/OpeningRef.lean`) that is about sums only.
Rust keeps the commitments of the opening argument as lists of terms (`MSMKZG`) and evaluates them
at the end; the typed function works with their values. Here: the value of a list of terms is a
homomorphism, so Rust's final commitment, its `v` and its two final lists have the typed values.
Layer: algebra (SPEC §10), part 2, group V6 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `msm_eval_wf`, `eval_addMsm`, `eval_scale`: the value of a list of terms, of two lists in a row,
  of a list with every scalar multiplied.
* `vCalc_ok`: **Rust's `v` is `vT`.**
* `finalCom_ok`: **Rust's final commitment exists and its value is `finalComT`.**
* `eval_final`: the value of Rust's right side.

## Proof strategy
Induction on the lists. `MSMKZG.eval` has a short cut for one term with the scalar 1; for lists of
one length it has the same value.

## Assumptions
None.

## Not covered
Labels: no value depends on them.

## References
`proofs/src/poly/kzg/msm.rs`, `proofs/src/poly/kzg/mod.rs:488-558`,
`proofs/src/utils/arithmetic.rs:255-317`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Gen (Plan)

/-! ### `v` -/

/-- A sum from the left. -/
theorem foldl_add_sum (l : List (Fr r)) (t : Fr r) :
    l.foldl (fun acc x => acc + x) t = t + l.sum := by
  induction l generalizing t with
  | nil => simp
  | cons b l ih => rw [List.foldl_cons, ih, List.sum_cons, add_assoc]

/-- **Rust's inner product is a sum.** Hypothesis: there is at least one pair; for none Rust panics
    (`arithmetic.rs:272`). -/
theorem innerProduct_sum {a : Array (Fr r)} {s : List (Fr r)} (l : List (Fr r × Fr r))
    (hl : l ≠ []) (h : a.toList.zip s = l) :
    innerProduct a s = .ok (l.map fun x => x.1 * x.2).sum := by
  subst h
  unfold innerProduct
  cases h : a.toList.zip s with
  | nil => exact absurd h hl
  | cons b l => simp only [List.map_cons, foldl_add_sum, List.sum_cons]

/-- **Rust's `v` is `vT`.** With one evaluation at `x3` for each point set, Rust's `v` (`vCalc`,
    `kzg/mod.rs:516-527`) is `vT`, for cut and for full powers of `x4`.

    Hypothesis `hcut`: the feature `truncated-challenges` is the plan's. -/
theorem vCalc_ok {G : Type} {p : Plan} {rd : Reads (Fr r) G} (F : Features)
    (hcut : F.truncatedChallenges = cutT p) (hl : rd.qEvals.length = p.sets.length) (fe : Fr r) :
    MultiPrepare.vCalc F frFc rd.qEvals fe rd.x4 = .ok (vT p rd fe) := by
  -- The list of pairs is one for each set and the pair of `f_eval`; then `innerProduct_sum`.
  unfold MultiPrepare.vCalc
  simp only [hcut, List.size_toArray, List.length_append, List.length_singleton, hl]
  rw [powT_list, List.range_succ, List.map_append]
  have hz : List.zip (rd.qEvals ++ [fe]).toArray.toList ((List.range p.sets.length).map
      (powT (cutT p) rd.x4) ++ [p.sets.length].map (powT (cutT p) rd.x4)) =
      (List.range p.sets.length).map (fun s => (rd.qEvals.getD s 0, powT (cutT p) rd.x4 s)) ++
        [(fe, powT (cutT p) rd.x4 p.sets.length)] := by
    rw [List.toList_toArray, List.zip_append (by simp [hl])]
    refine congrArg₂ _ ?_ rfl
    refine List.ext_getElem (by simp [hl]) fun i h1 h2 => ?_
    have hi : i < rd.qEvals.length := by simp at h2; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rw [innerProduct_sum _ (by simp) hz]
  unfold vT
  simp [Function.comp_def, mul_comm]

section Terms
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

/-! ### The value of a list of terms -/

/-- **The value of a list of terms is the sum of the terms**, when the three vectors have one
    length. Without that hypothesis it is false: for the scalars `[1]` and no point, `eval` gives
    the default, and Rust panics (`msm.rs:142`). -/
theorem msm_eval_wf {m : MSMKZG (Fr r) G} (h : m.Wf) : m.eval =
    ((m.scalars.toList.zip m.bases.toList).map fun q => gsmul q.1 q.2).prod := by
  unfold MSMKZG.eval
  split
  next h1 =>
    -- the short cut: one scalar, so one point
    have hb : m.bases.toList.length = 1 := by
      rw [Array.length_toList, ← h.1, ← Array.length_toList, h1]; rfl
    obtain ⟨b, e⟩ := List.length_eq_one_iff.mp hb
    have hb' : m.bases = [b].toArray := by rw [← e]
    rw [h1, e, hb']
    simp [gsmul_one]
  next => exact msmSpecific_eq_prod _ _

/-- Two lists in a row have one length each. -/
theorem wf_addMsm {m n : MSMKZG (Fr r) G} (hm : m.Wf) (hn : n.Wf) : (m.addMsm n).Wf := by
  obtain ⟨a, b⟩ := hm
  obtain ⟨c, d⟩ := hn
  exact ⟨by simp [MSMKZG.addMsm, a, c], by simp [MSMKZG.addMsm, b, d]⟩

/-- Multiplying the scalars keeps the lengths. -/
theorem wf_scale {m : MSMKZG (Fr r) G} (hm : m.Wf) (s : Fr r) : (m.scale s).Wf :=
  ⟨by simp [MSMKZG.scale, hm.1], hm.2⟩

/-- **The value of two lists in a row** is the sum of the values. -/
theorem eval_addMsm {m n : MSMKZG (Fr r) G} (hm : m.Wf) (hn : n.Wf) :
    (m.addMsm n).eval = m.eval * n.eval := by
  rw [msm_eval_wf (wf_addMsm hm hn), msm_eval_wf hm, msm_eval_wf hn, ← List.prod_append,
    ← List.map_append, ← List.zip_append (by simpa using hm.1)]
  simp [MSMKZG.addMsm]

/-- **The value of a list with every scalar times `s`** is `s` times the value. -/
theorem eval_scale {m : MSMKZG (Fr r) G} (hm : m.Wf) (s : Fr r) :
    (m.scale s).eval = gsmul s m.eval := by
  rw [msm_eval_wf (wf_scale hm s), msm_eval_wf hm, gsmul_list_prod, List.map_map]
  simp only [MSMKZG.scale, Array.toList_map, List.zip_map_left, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun b _ => gsmul_mul_scalar _ _ _)

/-- **Rust's `msm_inner_product`**, from any start: the value is the sum of the values, each times
    its scalar. Used for `final_com` here, and for the batched commitments in
    `Stages/OpeningRef/BuildQ.lean`. -/
theorem innerProduct_eval : ∀ (l : List (MSMKZG (Fr r) G × Fr r)) (a : MSMKZG (Fr r) G), a.Wf →
    (∀ x ∈ l, x.1.Wf) →
    (l.foldl (fun acc (msm, s) => acc.addMsm (msm.scale s)) a).Wf ∧
    (l.foldl (fun acc (msm, s) => acc.addMsm (msm.scale s)) a).eval =
      a.eval * (l.map fun x => gsmul x.2 x.1.eval).prod
  | [], a, ha, _ => ⟨ha, by simp⟩
  | (m, s) :: l, a, ha, h => by
      have hm : m.Wf := h (m, s) List.mem_cons_self
      obtain ⟨h1, h2⟩ := innerProduct_eval l (a.addMsm (m.scale s)) (wf_addMsm ha (wf_scale hm s))
        fun x hx => h x (List.mem_cons_of_mem _ hx)
      refine ⟨h1, h2.trans ?_⟩
      rw [eval_addMsm ha (wf_scale hm s), eval_scale hm, List.map_cons, List.prod_cons, mul_assoc]

/-! ### Rust's collapse -/

/-- Replacing a list by its value does not panic, when the vectors have one length. -/
theorem collapse_ok {m : MSMKZG (Fr r) G} (h : m.Wf) :
    m.collapse = .ok (MSMKZG.fromBase m.eval) := by
  unfold MSMKZG.collapse MSMKZG.evalChecked
  rw [ite_eq_right]
  · rfl
  · rintro ⟨h1, h2⟩
    have h3 := congrArg List.length h1
    rw [Array.length_toList, h.1.trans h2] at h3
    cases h3

/-- **The collapse of all lists but the first** keeps every value. -/
theorem collapseSkip1_ok : ∀ l : List (MSMKZG (Fr r) G), (∀ m ∈ l, m.Wf) →
    ∃ l', MultiPrepare.collapseSkip1 l = .ok l' ∧ (∀ m ∈ l', m.Wf) ∧
      l'.map MSMKZG.eval = l.map MSMKZG.eval
  | [], _ => ⟨[], rfl, by simp, rfl⟩
  | x :: xs, h => by
      have hm : ∀ l : List (MSMKZG (Fr r) G), (∀ m ∈ l, m.Wf) → l.mapM MSMKZG.collapse =
          (.ok (l.map fun m => MSMKZG.fromBase m.eval) : Except Fault _) := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a l ih =>
            intro h
            rw [List.mapM_cons, collapse_ok (h a List.mem_cons_self),
              ih fun m hm => h m (List.mem_cons_of_mem _ hm)]
            rfl
      refine ⟨x :: xs.map fun m => MSMKZG.fromBase m.eval, ?_, ?_, ?_⟩
      · change (do pure (x :: (← xs.mapM MSMKZG.collapse)) : Except Fault _) = _
        rw [hm xs fun m hm => h m (List.mem_cons_of_mem _ hm)]
        rfl
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact h _ List.mem_cons_self
        · obtain ⟨n, -, rfl⟩ := List.mem_map.mp hm
          exact ⟨rfl, rfl⟩
      · simp [msmkzg_eval_fromBase]

/-! ### The final commitment and the right side -/

/-- **The final commitment** (`kzg/mod.rs:488-508`). It does not panic, and its value is
    `finalComT`.

    In words: `qc` are the batched commitments of the point sets, with the values `setComT`. With
    truncated challenges Rust replaces every one but the first by its value, without them it does
    not; the value of the sum is the same. -/
theorem finalCom_ok {p : Plan} {vk : VerifyingKey (Fr r) G} {rd : Reads (Fr r) G}
    {q : Quot (Fr r)} {lin : Fr r × Fr r} (F : Features) (hcut : F.truncatedChallenges = cutT p)
    {qc : Array (MSMKZG (Fr r) G)} (hw : ∀ m ∈ qc, m.Wf)
    (he : qc.toList.map MSMKZG.eval = p.sets.map (setComT p vk rd q lin)) :
    ∃ C : MSMKZG (Fr r) G,
      MultiPrepare.finalCom F frFc qc (rd.ptNamed p.protocol .fCom) rd.x4 = .ok C ∧ C.Wf ∧
        C.eval = finalComT p vk rd q lin := by
  -- (1) the lists after the collapse, `l`; (2) `f_com` as a list; (3) `innerProduct_eval`;
  -- (4) `finalComT_eq_sets`, one factor for each set.
  have hw' : ∀ m ∈ qc.toList, m.Wf := fun m hm => hw m (by simpa using hm)
  obtain ⟨l, hl, hlw, hle⟩ : ∃ l, (if F.truncatedChallenges then
      MultiPrepare.collapseSkip1 qc.toList else pure qc.toList) = .ok l ∧ (∀ m ∈ l, m.Wf) ∧
      l.map MSMKZG.eval = qc.toList.map MSMKZG.eval := by
    split
    · exact collapseSkip1_ok _ hw'
    · exact ⟨_, rfl, hw', rfl⟩
  have hlen : l.length = p.sets.length := by simpa using congrArg List.length (hle.trans he)
  have hsz : qc.size = p.sets.length := by simpa using congrArg List.length he
  set fc : MSMKZG (Fr r) G :=
    MSMKZG.appendTerm MSMKZG.init 1 (rd.ptNamed p.protocol .fCom) .noLabel with hfc
  have hfw : fc.Wf := ⟨rfl, rfl⟩
  have hfe : fc.eval = rd.ptNamed p.protocol .fCom := by
    rw [msm_eval_wf hfw]
    simp [hfc, MSMKZG.appendTerm, MSMKZG.init, gsmul_one]
  obtain ⟨w, e⟩ := innerProduct_eval
    ((l ++ [fc]).zip ((List.range (p.sets.length + 1)).map (powT (cutT p) rd.x4))) MSMKZG.init
    ⟨rfl, rfl⟩ (by
      intro x hx
      rcases List.mem_append.mp (List.of_mem_zip (a := x.1) (b := x.2) hx).1 with h | h
      · exact hlw _ h
      · rw [List.mem_singleton.mp h]; exact hfw)
  refine ⟨_, ?_, w, e.trans ?_⟩
  · unfold MultiPrepare.finalCom
    simp only [hsz]
    rw [hcut] at hl ⊢
    rw [powT_list]
    cases hb : cutT p <;> simp only [hb, Bool.false_eq_true, ite_true, ite_false] at hl ⊢ <;>
      rw [hl] <;> rfl
  · have hi : (MSMKZG.init : MSMKZG (Fr r) G).eval = 1 := by
      rw [msm_eval_wf ⟨rfl, rfl⟩]; rfl
    rw [hi, one_mul, finalComT_eq_sets, List.range_succ, List.map_append,
      List.zip_append (by simp [hlen]), List.map_append, List.prod_append]
    refine congrArg₂ _ (congrArg List.prod ?_) (by simp [hfe])
    have h2 := hle.trans he
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2' => ?_
    have hi1 : i < l.length := by simp at h1; omega
    have := List.getElem_of_eq h2 (i := i) (by simpa using hi1)
    simp only [List.getElem_map] at this
    simp [this]

/-- **The value of Rust's right side** (`kzg/mod.rs:544-558`): the final commitment and the terms
    `x3·π`, `v·(-g)`. -/
theorem eval_final {C : MSMKZG (Fr r) G} (hC : C.Wf) (x3 v : Fr r) (pi g : G)
    (l1 l2 : CommitmentLabel) :
    (C.addMsm { scalars := #[x3, v], bases := #[pi, g⁻¹], labels := #[l1, l2] }).eval =
      C.eval * (gsmul v g)⁻¹ * gsmul x3 pi := by
  rw [eval_addMsm hC ⟨rfl, rfl⟩, msm_eval_wf (m := ⟨#[x3, v], #[pi, g⁻¹], #[l1, l2]⟩) ⟨rfl, rfl⟩]
  have : gsmul v g⁻¹ = (gsmul v g)⁻¹ := by simp [gsmul]
  simp [this, mul_assoc, mul_comm]

end Terms

end Midfall.Proofs.Algebra.Stages
