import Midfall.Compiler.Coverage.Pcs.RotationMem

/-! Discharge all rotation lookups, power allocation and rolled versus unrolled choice in each group. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
namespace Render

variable {s : IntermediateSets} {m : ConstraintSystemMeta} {d : Data}
  {w : VerifierMemoryLayout} {bs : Grouping} {cs : List CommitmentEntry}
  {i j : Nat} {r : Int} {ps : List Int} {p : Pass} {a : Cursor} {tr : Bool}

def traceWalk (sets : IntermediateSets) : Except Fault (List Lines) := do
  let distinctRotations := rotations sets
  (enumIdx sets.pointSets).mapM fun (setIdx, points) => do
    let stores ← (enumIdx points).mapM fun (pointIdx, rot) => do
      let rotIdx ← match distinctRotations.findIdx? fun r => r == rot with
        | some i => pure i
        | none => throw (Fault.panic "proofs/solidity-verifier/src/lowering/kzg/mod.rs:1045")
      pure ("mstore(add(Q_EVAL_SET_MPTR, " ++ hashHex (pointIdx * wordBytes)
        ++ "), mload(add(ROT_POINTS_MPTR, " ++ hashHex (rotIdx * wordBytes) ++ ")))")
    pure (["// trace serialized PCS point set " ++ toString setIdx ++ " ("
      ++ toString points.length ++ " point(s))"] ++ stores
      ++ ["log1(Q_EVAL_SET_MPTR, " ++ hashHex (points.length * wordBytes) ++ ", "
        ++ toString (Trace.pcsSerializedPointSetBase + setIdx) ++ ")"])

theorem traceWalk_ok (s : IntermediateSets) : ∃ out, traceWalk s = .ok out := by
  unfold traceWalk
  suffices h : ∀ {α β : Type} {xs : List α} {g : α → Except Fault β},
      (∀ x ∈ xs, ∃ b, g x = .ok b) → ∃ bs, xs.mapM g = .ok bs by
    apply h
    rintro ⟨i,ps⟩ hs
    have ht : ps ∈ s.pointSets := (List.of_mem_zip hs).2
    dsimp only
    apply end_map
    rintro ⟨j,r⟩ hr
    have hm := indexOf (rotations_mem.mpr ⟨ps,ht,(List.of_mem_zip hr).2⟩)
    dsimp only
    rw [hm]
    exact ⟨_,rfl⟩
  intro α β xs g h
  obtain ⟨ys,he,_⟩ := traverse h
  exact ⟨ys,he⟩
where
  end_map {α β γ : Type} {xs : List α} {g : α → Except Fault β} {k : List β → γ}
      (h : ∀ a ∈ xs, ∃ b, g a = .ok b) :
      ∃ v, (xs.mapM g >>= fun ys => pure (k ys) : Except Fault γ) = .ok v := by
    obtain ⟨ys,he,_⟩ := traverse h
    exact ⟨k ys,consume he rfl⟩

theorem first_safe (h : Planned m d s bs) (hc : cs ∈ bs) :
    ∃ e es, cs = e::es ∧ 0 < e.evals.length := by
  have hl := (h.groups.limits h.indexed hc).1
  cases cs with
  | nil => contradiction
  | cons e es =>
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hc
    have hx := (List.getElem?_eq_some_iff.mp hj).choose
    rw [h.groups.size] at hx
    have he := h.groups.width h.indexed hj (List.getElem?_eq_getElem hx) List.mem_cons_self
    exact ⟨e,es,rfl,he.2.1.symm ▸ (h.indexed.rows _ (List.getElem_mem hx)).1⟩

theorem power_positive (h : Planned m d s bs) : 0 < powerCount bs := by
  have hl := h.positive
  rw [← h.groups.size] at hl
  have step (xs : List Nat) (i : Nat) (hi : i > 0) : 0 < xs.foldl max i := by
    induction xs generalizing i with
    | nil => exact hi
    | cons x xs ih => exact ih _ (hi.trans_le (le_max_left ..))
  obtain ⟨c,cs,hc⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hl)
  have hw := (h.groups.limits h.indexed (show c ∈ bs by simp [hc])).1
  rw [powerCount,hc,List.map_cons,List.foldl_cons]
  exact step _ _ (hw.trans_le (le_max_right ..))

def evaluateAt? (sets : IntermediateSets) (evalSrcTableMptr : Nat)
    (r : Nat × List CommitmentEntry) : Except Fault Lines := do
  let (setIdx,commitmentsInSet) := r
  let m := commitmentsInSet.length
  let commitmentTerms := (commitmentsInSet.filter fun c =>
    ! ecPointBeq c.comm g1Identity).length
  let first ← listGetMut commitmentsInSet 0 "proofs/solidity-verifier/src/lowering/kzg/mod.rs:1177"
  let nRot := first.evals.length
  let setEvalOffsetWords := (sets.pointSets.take setIdx).map List.length
    |>.foldl (fun a b => a + b) 0
  let seeds := (enumIdx first.evals).map fun (k, ev) =>
    "let q_eval_set_" ++ toString k ++ " := " ++ wordKey ev
  let persist := (List.range nRot).map fun k =>
    "mstore(add(Q_EVAL_SET_MPTR, " ++ hashHex ((setEvalOffsetWords + k) * wordBytes)
      ++ "), q_eval_set_" ++ toString k ++ ")"
  if qEvalStrategy commitmentsInSet == QEvalStrategy.rolled then do
    let stage := (enumIdx commitmentsInSet).flatMap fun (i, c) =>
      (enumIdx c.evals).map fun (k, ev) =>
        "mstore(" ++ hashHex (evalSrcTableMptr + (i * nRot + k) * wordBytes) ++ ", "
          ++ printPtr ev.ptr.value ++ ")"
    let nRotStride := nRot * wordBytes
    let body := (List.range nRot).map fun k =>
      if k == 0 then
        "    q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(mload(eval_p)), pow, r), r)"
      else
        "    q_eval_set_" ++ toString k ++ " := addmod(q_eval_set_" ++ toString k
          ++ ", mulmod(mload(mload(add(eval_p, " ++ hashHex (k * wordBytes)
          ++ "))), pow, r), r)"
    pure (["// q_eval_set[" ++ toString setIdx ++ "]: " ++ toString m
        ++ " evaluation term(s), " ++ toString commitmentTerms
        ++ " commitment term(s) (rolled, m>=" ++ toString qEvalRollThreshold ++ ")",
        "// stage per-(commit, rotation) eval source addresses"] ++ stage ++ seeds
      ++ ["let pow_p := add(X1_POWERS_MPTR, " ++ hashHex wordBytes ++ ")",
          "let eval_p := add(" ++ hashHex evalSrcTableMptr ++ ", " ++ hashHex nRotStride ++ ")",
          "for { let i := 1 } lt(i, " ++ hashHex m ++ ") { i := add(i, 1) } {",
          "    let pow := mload(pow_p)"] ++ body
      ++ ["    pow_p := add(pow_p, " ++ hashHex wordBytes ++ ")",
          "    eval_p := add(eval_p, " ++ hashHex nRotStride ++ ")", "}"] ++ persist)
  else do
    let folds := ((enumIdx commitmentsInSet).drop 1).flatMap fun (i, c) =>
      let x1Pow := "mload(add(X1_POWERS_MPTR, " ++ hashHex (i * wordBytes) ++ "))"
      (enumIdx c.evals).map fun (k, ev) =>
        "q_eval_set_" ++ toString k ++ " := addmod(q_eval_set_" ++ toString k
          ++ ", mulmod(" ++ wordKey ev ++ ", " ++ x1Pow ++ ", r), r)"
    pure (["// q_eval_set[" ++ toString setIdx ++ "]: " ++ toString m
        ++ " evaluation term(s), " ++ toString commitmentTerms
        ++ " commitment term(s)"] ++ seeds ++ folds ++ persist)

theorem evaluateAt_ok (h : Planned m d s bs) (hc : (i,cs) ∈ enumIdx bs) (base : Nat) :
    evaluateAt? s base (i,cs) = .ok (evaluationAt s base (i,cs)) := by
  obtain ⟨e,es,rfl,_⟩ := first_safe h (List.of_mem_zip hc).2
  unfold evaluateAt?
  refine consume (read (x := e) rfl _) ?_
  simp only [evaluationAt,evaluation]
  split <;> rfl

end Render

end Pcs


#assert_axioms Pcs.Render.traceWalk_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.first_safe [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.power_positive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.Render.evaluateAt_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
