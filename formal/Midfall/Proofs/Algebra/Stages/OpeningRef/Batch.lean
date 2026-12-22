import Midfall.Proofs.Algebra.Stages.OpeningMsm
import Midfall.Proofs.Algebra.Stages.TranscriptVQueries
import Midfall.Proofs.Grouping.Passes

/-!
# Midfall.Proofs.Algebra.Stages.OpeningRef.Batch: the two sums of `buildQ`

## Purpose
`buildQ` turns each commitment of a set into a list of terms, multiplies by the powers of `x1` and
adds up; it does the same with the evaluations. This file proves what one commitment gives, what the
loop over the commitments leaves, and that `evals_inner_product` is the sum. `buildQ_ok` uses it.
Layer: algebra (SPEC §10), part 2, group V6 of docs/STAGES.md.

## Main definitions
* `msmOf`: the terms of a commitment as a linear combination.
* `addCom`: the loop body of `buildQ`, with a name.

## Main statements
* `msmOf_ok`: **the terms of a commitment have its value**, and their vectors have one length.
* `addCom_fold`: the loop does not fail, and leaves in the slot of a set the commitments and the
  evaluations of that set, in order.
* `evalsInnerProduct_sum`: **`evals_inner_product` is, point by point, the sum of the evaluations
  times the powers.**

## Proof strategy
Induction on the terms, on the commitments and on the rows. The value of a commitment that is a
linear combination is the sum that `OpeningMsm.lean` computes.

## Assumptions
Every commitment has a value (`refValue`), and the number of its set is in range. Both come from
`Grouped`.

## Not covered
The sums of whole sets and the order of the sets: `BuildQ` of this folder.

## References
Rust `proofs/src/poly/kzg/mod.rs:366-450`, `proofs/src/utils/arithmetic.rs:275-317`;
`Midfall/Reference/Exec/Kzg/MultiOpen.lean` (`buildQ`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages.Batch

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference

/-! ### Lists with their positions -/

/-- A list paired with a long enough list of values of positions. -/
theorem zip_range {A B : Type} (w : ℕ → B) (l : List A) {n : ℕ} (h : l.length ≤ n) :
    l.zip ((List.range n).map w) = l.zipIdx.map fun a => (a.1, w a.2) := by
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  simp

section Terms
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]

/-! ### The terms of one commitment -/

/-- The labels that `buildQ` gives the terms of a commitment. -/
def termLabels (cd : CD (Fr r) G) (n : ℕ) : Array CommitmentLabel :=
  match cd.commitment with
  | .linear _ _ labels => labels
  | _ => arrayReplicate n cd.commitmentLabel

/-- The linear combination that `buildQ` makes from the terms of a commitment. -/
def msmOf (cd : CD (Fr r) G) (terms : Array (Fr r × G)) : MSMKZG (Fr r) G :=
  (List.zip terms.toList (termLabels cd terms.size).toList).foldl
    (init := MSMKZG.init) fun m (t, l) => MSMKZG.appendTerm m t.1 t.2 l

/-- Adding terms one after the other. -/
theorem foldl_append (l : List ((Fr r × G) × CommitmentLabel)) : ∀ m : MSMKZG (Fr r) G,
    l.foldl (fun m (t, l) => MSMKZG.appendTerm m t.1 t.2 l) m =
      { scalars := m.scalars ++ (l.map (·.1.1)).toArray
        bases := m.bases ++ (l.map (·.1.2)).toArray
        labels := m.labels ++ (l.map (·.2)).toArray } := by
  induction l with
  | nil => intro m; simp
  | cons a l ih =>
    intro m
    rw [List.foldl_cons, ih]
    simp [MSMKZG.appendTerm]

/-- **The terms of a commitment with a value**: they exist, their vectors have one length, and their
    sum is the value. -/
theorem msmOf_ok {cd : CD (Fr r) G} {v : G} (h : refValue cd.commitment = some v) :
    ∃ terms, cd.commitment.asTerms = .ok terms ∧ (msmOf cd terms).Wf ∧
      (msmOf cd terms).eval = v := by
  obtain ⟨lab, com, si, pi, ev⟩ := cd
  cases com with
  | onePiece s c =>
    refine ⟨#[(1, c)], rfl, ?_, ?_⟩
    · exact ⟨rfl, rfl⟩
    · have hv : c = v := Option.some.inj h
      have hw : (msmOf ⟨lab, .onePiece s c, si, pi, ev⟩ #[(1, c)]).Wf := ⟨rfl, rfl⟩
      rw [msm_eval_wf hw, ← hv]
      show ([gsmul 1 c].prod) = c
      rw [List.prod_singleton, gsmul_one]
  | linear ps ss ls =>
    have h : (if ps.size = ss.size ∧ ps.size = ls.size then
      some ((ps.toList.zip ss.toList).map fun (c, s) => gsmul s c).prod else none) = some v := h
    split at h
    · rename_i hs
      obtain ⟨h1, h2⟩ := hs
      set terms : Array (Fr r × G) :=
        ((List.zip ps.toList ss.toList).map fun (p, s) => (s, p)).toArray with ht
      have hl1 : ps.toList.length = ss.toList.length := by simpa using h1
      have hl2 : ps.toList.length = ls.toList.length := by simpa using h2
      have hfold : msmOf ⟨lab, .linear ps ss ls, si, pi, ev⟩ terms =
          { scalars := ss, bases := ps, labels := ls } := by
        show (List.zip terms.toList ls.toList).foldl _ _ = _
        rw [foldl_append]
        have e1 : (List.zip terms.toList ls.toList).map (·.1) = terms.toList :=
          List.map_fst_zip (by simp [ht]; omega)
        have e2 : (List.zip terms.toList ls.toList).map (·.2) = ls.toList :=
          List.map_snd_zip (by simp [ht]; omega)
        have e3 : (List.zip terms.toList ls.toList).map (·.1.1) = ss.toList := by
          have := congrArg (List.map Prod.fst) e1
          rw [List.map_map] at this
          refine this.trans ?_
          rw [ht, List.toList_toArray, List.map_map]
          exact List.map_snd_zip (by omega)
        have e4 : (List.zip terms.toList ls.toList).map (·.1.2) = ps.toList := by
          have := congrArg (List.map Prod.snd) e1
          rw [List.map_map] at this
          refine this.trans ?_
          rw [ht, List.toList_toArray, List.map_map]
          exact List.map_fst_zip (by omega)
        rw [e2, e3, e4]
        simp [MSMKZG.init]
      refine ⟨terms, ?_, ?_, ?_⟩
      · show (if ps.size != ss.size then _ else _) = _
        rw [h1]
        simp [ht]
      · rw [hfold]
        exact ⟨h1.symm, h2⟩
      · rw [hfold, msm_eval_wf ⟨h1.symm, h2⟩, ← Option.some.inj h]
        refine congrArg List.prod ?_
        rw [← List.zip_swap ss.toList ps.toList, List.map_map]
        rfl
    · cases h

/-! ### The distribution over the sets -/

/-- One step of the loop of `buildQ` (`kzg/mod.rs:375-388`): a commitment and its evaluations go to
    the slot of their set. -/
def addCom (st : Array (Array (MSMKZG (Fr r) G)) × Array (Array (Array (Fr r))))
    (cd : CD (Fr r) G) :
    Except Fault (Array (Array (MSMKZG (Fr r) G)) × Array (Array (Array (Fr r)))) := do
  let terms ← cd.commitment.asTerms
  unless cd.setIndex < st.1.size do
    throw (Fault.panic "proofs/src/poly/kzg/mod.rs:386")
  pure (arraySetD st.1 cd.setIndex ((st.1.getD cd.setIndex #[]).push (msmOf cd terms)),
    arraySetD st.2 cd.setIndex ((st.2.getD cd.setIndex #[]).push cd.evals))

/-- Reading a slot after a change. -/
theorem getD_arraySetD {A : Type} (a : Array (Array A)) (i j : ℕ) (v : Array A)
    (h : i < a.size) : (arraySetD a i v).getD j #[] = if i = j then v else a.getD j #[] := by
  rw [Array.getD_eq_getD_getElem?, Grouping.getElem?_arraySetD, Array.getD_eq_getD_getElem?]
  by_cases hij : i = j <;> simp [hij, h]
  simp [hij ▸ h]

/-- **After the loop, the slot of each set has the commitments of the set in order**, as linear
    combinations with the right values, and their evaluations. -/
theorem addCom_fold : ∀ (l : List (CD (Fr r) G))
    (st : Array (Array (MSMKZG (Fr r) G)) × Array (Array (Array (Fr r)))),
    (∀ cd ∈ l, cd.setIndex < st.1.size ∧ ∃ v, refValue cd.commitment = some v) →
    st.2.size = st.1.size →
    ∃ st', l.foldlM addCom st = .ok st' ∧ st'.1.size = st.1.size ∧ st'.2.size = st.1.size ∧
      ∀ i, (∃ ms : List (MSMKZG (Fr r) G),
        (st'.1.getD i #[]).toList = (st.1.getD i #[]).toList ++ ms ∧ (∀ m ∈ ms, m.Wf) ∧
        ms.map (fun m => some m.eval) =
          (l.filter (·.setIndex == i)).map fun cd => refValue cd.commitment) ∧
        (st'.2.getD i #[]).toList = (st.2.getD i #[]).toList ++
          (l.filter (·.setIndex == i)).map (·.evals)
  | [], st, _, h => ⟨st, rfl, rfl, h, fun i => ⟨⟨[], by simp, by simp, by simp⟩, by simp⟩⟩
  | cd :: l, st, h, h' => by
    obtain ⟨hi, v, hv⟩ := h cd (by simp)
    obtain ⟨terms, h1, h2, h3⟩ := msmOf_ok hv
    have hstep : addCom st cd = .ok
        (arraySetD st.1 cd.setIndex ((st.1.getD cd.setIndex #[]).push (msmOf cd terms)),
          arraySetD st.2 cd.setIndex ((st.2.getD cd.setIndex #[]).push cd.evals)) := by
      unfold addCom
      rw [h1]
      simp [bind, Except.bind, hi, pure, Except.pure]
    obtain ⟨st', g1, g2, g3, g4⟩ := addCom_fold l
      (arraySetD st.1 cd.setIndex ((st.1.getD cd.setIndex #[]).push (msmOf cd terms)),
        arraySetD st.2 cd.setIndex ((st.2.getD cd.setIndex #[]).push cd.evals))
      (fun c hc => by
        rw [Grouping.size_arraySetD]
        exact h c (by simp [hc]))
      (by rw [Grouping.size_arraySetD, Grouping.size_arraySetD, h'])
    refine ⟨st', by rw [List.foldlM_cons, hstep]; exact g1, by rw [g2, Grouping.size_arraySetD],
      by rw [g3, Grouping.size_arraySetD], fun i => ?_⟩
    obtain ⟨⟨ms, e1, e2, e3⟩, e4⟩ := g4 i
    rw [getD_arraySetD _ _ _ _ hi] at e1
    rw [getD_arraySetD _ _ _ _ (h' ▸ hi)] at e4
    by_cases hij : cd.setIndex = i
    · refine ⟨⟨msmOf cd terms :: ms, ?_, ?_, ?_⟩, ?_⟩
      · rw [e1, ite_eq_left hij, hij]; simp
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact h2
        · exact e2 m hm
      · rw [List.filter_cons_of_pos (by simpa using hij), List.map_cons, List.map_cons, e3, h3, hv]
      · rw [e4, ite_eq_left hij, List.filter_cons_of_pos (by simpa using hij), hij]; simp
    · refine ⟨⟨ms, ?_, e2, ?_⟩, ?_⟩
      · rw [e1, ite_eq_right hij]
      · rw [List.filter_cons_of_neg (by simpa using hij), e3]
      · rw [e4, ite_eq_right hij, List.filter_cons_of_neg (by simpa using hij)]

end Terms

/-! ### The batched evaluations -/

/-- The loop of `evals_inner_product`, on evaluations given by position. -/
theorem evals_go {B : Type} (rots : List B) : ∀ (l : List ((B → Fr r) × Fr r)) (a : B → Fr r),
    evalsInnerProduct.go (rots.map a).toArray (l.map fun e => ((rots.map e.1).toArray, e.2)) =
      .ok (rots.map fun b => a b + (l.map fun e => e.2 * e.1 b).sum).toArray
  | [], a => by simp [evalsInnerProduct.go]
  | e :: l, a => by
    rw [List.map_cons, evalsInnerProduct.go]
    have h1 : ¬ (rots.map e.1).toArray.size < (rots.map a).toArray.size := by simp
    rw [ite_eq_right h1]
    have h2 : List.zipWith (fun a b => a + b * e.2) (rots.map a) (rots.map e.1) =
        rots.map fun b => a b + e.2 * e.1 b := by
      rw [List.zipWith_map, List.zipWith_self]
      exact List.map_congr_left fun b _ => by rw [mul_comm]
    dsimp only
    rw [h2, evals_go rots l]
    simp [add_assoc]

/-- **Rust's `evals_inner_product` is a sum for each rotation.** Hypotheses: there is at least one
    list of evaluations (`arithmetic.rs:310`), and at least as many powers as lists. -/
theorem evalsInnerProduct_sum {A B : Type} (rots : List B) (E : A → B → Fr r) (w : ℕ → Fr r)
    {cs : List A} (hne : cs ≠ []) {n : ℕ} (hn : cs.length ≤ n) :
    evalsInnerProduct (cs.map fun c => (rots.map (E c)).toArray).toArray ((List.range n).map w) =
      .ok (rots.map fun b => (cs.zipIdx.map fun (c, i) => w i * E c b).sum).toArray := by
  unfold evalsInnerProduct
  cases cs with
  | nil => exact absurd rfl hne
  | cons c cs =>
    rw [show ((c :: cs).map fun c => (rots.map (E c)).toArray).toArray[0]? =
      some (rots.map (E c)).toArray by simp]
    dsimp only
    rw [zip_range w _ (by simpa using hn), List.zipIdx_map, List.map_map]
    have h0 : (List.replicate (rots.map (E c)).toArray.size (0 : Fr r)).toArray =
        (rots.map fun _ => (0 : Fr r)).toArray := by simp
    rw [h0]
    have := evals_go rots ((c :: cs).zipIdx.map fun a => (E a.1, w a.2)) fun _ => 0
    rw [List.map_map] at this
    refine this.trans ?_
    simp [Function.comp_def]

end Midfall.Proofs.Algebra.Stages.Batch
