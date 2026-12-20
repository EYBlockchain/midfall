import Midfall.Compiler.Weights.Image

/-! Exact selector insertion performed by the native fixed-column reader.
This proves that deleting the inserted values recovers every raw scalar
in the original order, including ordinary queries after a selector. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Weights

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.CheckedGenerator.Vm (Term Memory)


open Midfall.LoweringV3 (tmReadN_size)
open Midfall.LoweringV3.PresWidthSeq (run_bind_ok)

variable {cs : ConstraintSystem FrR} {t t' : Transcript}

def fixedStep (cs : ConstraintSystem FrR) (acc : List FrR) (step : Nat × Query) :
    TranscriptM (List FrR) :=
  if cs.hasSimpleSelectorCol step.2.1.index then
    StateT.lift (Verifier.listInsertAt acc step.1 1 "proofs/src/plonk/verifier.rs:410")
  else pure acc

private theorem fixed_cons (q : Query) (pre raw : List FrR) (t : Transcript)
    (h : cs.hasSimpleSelectorCol q.1.index = true) :
    (fixedStep cs (pre ++ raw) (pre.length, q)).run t = .ok (pre ++ [1] ++ raw, t) := by
  have hle : ¬ pre.length > (pre ++ raw).length := by simp
  simp only [fixedStep, h, ite_true, StateT.run_lift, Verifier.listInsertAt, hle, ite_false,
    List.take_left, List.drop_left]
  rfl

theorem fixed_steps {qs : List Query} {pre raw out : List FrR}
    (hr : raw.length = (qs.filter (ordinary cs)).length)
    (h : (((List.range' pre.length qs.length).zip qs).foldlM (fixedStep cs)
      (pre ++ raw)).run t = .ok (out,t')) :
    ∃ xs, out = pre ++ xs ∧ xs.length = qs.length ∧
      restrict (ordinary cs) qs xs = raw ∧
      restrict (fun q => !ordinary cs q) qs xs =
        List.replicate (qs.filter (fun q => !ordinary cs q)).length 1 := by
  induction qs generalizing pre raw t with
  | nil =>
    simp at hr
    subst raw
    rw [List.append_nil] at h
    cases h
    exact ⟨[], (List.append_nil _).symm, rfl, rfl, rfl⟩
  | cons q qs ih =>
    rw [List.length_cons, List.range'_succ, List.zip_cons_cons, List.foldlM_cons] at h
    obtain ⟨acc, t₁, hs, ht⟩ := run_bind_ok h
    cases hc : cs.hasSimpleSelectorCol q.1.index with
    | true =>
      rw [fixed_cons _ _ _ _ hc] at hs
      cases hs
      have hq : ordinary cs q = false := by simp [ordinary, hc]
      have hpre : (pre ++ [(1 : FrR)]).length = pre.length + 1 := by simp
      rw [← hpre] at ht
      obtain ⟨xs, ho, hl, hv, hu⟩ := ih (pre := pre ++ [1]) (raw := raw)
        (by simpa [hq] using hr) ht
      exact ⟨1 :: xs, by rw [ho, List.append_assoc]; rfl, by simp [hl],
        by simp [hq, hv], by simp [hq, hu, List.replicate_succ]⟩
    | false =>
      simp only [fixedStep, hc, Bool.false_eq_true, ite_false] at hs
      cases hs
      have hq : ordinary cs q = true := by simp [ordinary, hc]
      cases raw with
      | nil => simp [hq] at hr
      | cons x raw =>
        have hpre : (pre ++ [x]).length = pre.length + 1 := by simp
        rw [← hpre, List.append_cons pre x raw] at ht
        obtain ⟨xs, ho, hl, hv, hu⟩ := ih (pre := pre ++ [x]) (raw := raw)
          (by simpa [hq] using hr) ht
        exact ⟨x :: xs, by rw [ho, List.append_assoc]; rfl, by simp [hl],
          by simp [hq, hv], by simp [hq, hu]⟩

theorem fixed_rows {out : Array FrR} (hc : Readable cs)
    (h : (Verifier.readFixedEvals cs).run t = .ok (out,t')) :
    out.size = cs.fixedQueries.size ∧
    restrict (fun q => !ordinary cs q) cs.fixedQueries.toList out.toList =
      List.replicate (SelectorCount cs) 1 ∧
    ∃ raw t₁, (tmReadN (hashableFr (p := r)) (cs.numFixedColumns - cs.numSimpleSelectors)).run t =
      .ok (raw,t₁) ∧ restrict (ordinary cs) cs.fixedQueries.toList out.toList = raw.toList := by
  unfold Verifier.readFixedEvals at h
  dsimp only at h
  split at h
  · obtain ⟨_,_,he,_⟩ := run_bind_ok h
    cases he
  obtain ⟨raw, t₁, hr, h1⟩ := run_bind_ok h
  obtain ⟨xs, _, hs, h2⟩ := run_bind_ok h1
  cases h2
  have hlen : raw.toList.length = (cs.fixedQueries.toList.filter (ordinary cs)).length := by
    rw [Array.length_toList, tmReadN_size _ _ hr, hc.2.2]
  rw [List.range_eq_range', ← Array.length_toList] at hs
  obtain ⟨_,he,hl,hv,hu⟩ := fixed_steps (pre := []) hlen hs
  rw [List.nil_append] at he
  subst xs
  rw [List.size_toArray, List.toList_toArray, hl, Array.length_toList]
  exact ⟨rfl, hu, _, _, hr, hv⟩

#assert_axioms fixed_rows [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Weights

