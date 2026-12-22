import Midfall.Proofs.Coverage.Sections.Opening.Room

/-!
# Midfall.Proofs.Coverage.Sections.Opening.Setup: rotation points and powers of `x1`

## Purpose
The triples of sub-blocks 1 and 2 of the multi-open section, for every list of rotations and every
number of powers. Layer: coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `rotations_ok`: sub-block 1 keeps the cut.
* `x1Powers_ok`: sub-block 2, with its loop, keeps the cut.

## Proof strategy
Sub-block 1 is straight-line code: every statement keeps the same bound, and a store is inside the
window since a rotation's number is below the number of rotations, at most 28. In sub-block 2 the
known value of the cursor `p` at iteration `i` is the address of word `i`, and `i < 65`.

## Assumptions
The facts `Sched` about the schedule (proved from the plan in `Opening/OfPlan.lean`).

## Not covered
The meaning of the code: the check says that it is accepted, `Midfall.Proofs.Algebra` what it
computes.

## References
`Midfall/Ir/Blocks/Opening/Rotations.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Open
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

variable {C : Ctx} {m : MainMap} {S : OpeningSchedule} {fs : Option (List String)}

/-- A list of builders' statements with a first statement that declares. -/
theorem accCons {S1 S2 S3 : SState} {x : PCode} {xs : List PCode}
    (h1 : Acc1 C fs S1 x.toACode S2) (h2 : Acc C fs S2 (toACodeL xs) S3) :
    Acc C fs S1 (toACodeL (x :: xs)) S3 := Acc.cons h1 h2

/-- No statements. -/
theorem accNil {S1 : SState} : Acc C fs S1 (toACodeL []) S1 := Acc.nil (SLe.refl _ _)

/-- The number of a rotation is below the number of distinct rotations. -/
theorem rotIx_lt {r : Int} {k : Nat} (h : S.rotIx r = some k) : k < S.distinctRots.length := by
  unfold OpeningSchedule.rotIx at h
  obtain ⟨h1, -⟩ := List.findIdx?_eq_some_iff_getElem.mp h
  exact h1

/-- **Sub-block 1, the rotation points, keeps the cut**: every store is a word of the window of
    28 words, because the number of a rotation is below the number of distinct rotations. -/
theorem rotations_ok (hS : Sched C m S) {ns : List String} (hns : Scope ns) {sel : Bool} :
    Acc1 C fs (cst ns rK (persD C.L sel)) (.block (toACodeL S.rotationsPC))
      (cst ns rK (persD C.L sel)) := by
  have hwf := (openingWf_iff S).mp hS.wf
  have h := hS.main
  let ns' := "x_pow_of_omega" :: "omega_inv" :: "omega" :: "x" :: ns
  have hr' : "r" ∈ ns' := by simp [ns', hns.r]
  have hstore : ∀ r : Int, Acc C fs (cst ns' rK (persD C.L sel)) (toACodeL (S.storeRot r))
      (cst ns' rK (persD C.L sel)) := by
    intro r
    unfold OpeningSchedule.storeRot
    split
    · next k hk =>
      have := rotIx_lt hk
      exact accCons (hS.winSt .rotPoints (by simp only [OpeningWord.entry]; omega)
        (by simp [PExpr.toAExpr, AExpr.ok, ns'])) accNil
    · exact accNil
  have hstep : ∀ (w : String) (r : Int), w ∈ ns' →
      Acc C fs (cst ns' rK (persD C.L sel)) (toACodeL (S.stepRot w r))
        (cst ns' rK (persD C.L sel)) := fun w r hw =>
    accCons (asgR h (by simp [PExpr.toAExpr, AExpr.ok, hw, hr'] ; simp [ns']) (by simp [ns'])
      (by decide) (by decide)) (hstore r)
  have hbody : Acc C fs (cst ns rK (persD C.L sel)) (toACodeL S.rotationsPC)
      (cst ns' rK (persD C.L sel)) := by
    unfold OpeningSchedule.rotationsPC
    refine accApp (T1 := cst ns' rK (persD C.L sel)) (accApp (T1 := cst ns' rK (persD C.L sel))
      (accApp (T1 := cst ns' rK (persD C.L sel)) ?_ (hstore 0)) ?_) ?_
    · refine accCons (letR h (hS.ld_ok _ (by decide) (DLe.refl _ _)) hns.fresh hns.r (by decide))
        (accCons (letR h (hS.key_ok (by decide) (DLe.refl _ _)) ?_ ?_ (by decide))
        (accCons (letR h (hS.key_ok (by decide) (DLe.refl _ _)) ?_ ?_ (by decide))
        (accCons (letR h ?_ ?_ ?_ (by decide)) accNil)))
      all_goals simp [hns.r, hns.fresh (x := "omega"), hns.fresh (x := "omega_inv"),
        hns.fresh (x := "x_pow_of_omega"), PExpr.toAExpr, AExpr.ok]
    · exact accInvFlat _ _ fun k _ => hstep _ _ (by simp [ns'])
    · split
      · exact accNil
      · exact accCons (asgR h (by simp [PExpr.toAExpr, AExpr.ok, ns']) (by simp [ns']) (by decide)
          (by decide)) (accInvFlat _ _ fun k _ => hstep _ _ (by simp [ns']))
  exact blockR hbody ["x_pow_of_omega", "omega_inv", "omega", "x"] rfl hns.r rfl (DLe.refl _ _)

/-- **Sub-block 2, the powers of `x1`, keeps the cut**: the cursor `p` of iteration `i` is the
    address of word `i` of the window, and there are at most 65 powers. -/
theorem x1Powers_ok (hS : Sched C m S) {ns : List String} (hns : Scope ns) {sel : Bool} :
    Acc1 C fs (cst ns rK (persD C.L sel)) (.block (toACodeL S.x1PowersPC))
      (cst ns rK (persD C.L sel)) := by
  have hwf := (openingWf_iff S).mp hS.wf
  have h := hS.main
  have hx1 := hns.fresh (x := "x1")
  have hacc := hns.fresh (x := "acc")
  have hp := hns.fresh (x := "p")
  have hi := hns.fresh (x := "i")
  have hhead : Acc C fs (cst ns rK (persD C.L sel))
      (toACodeL [.pre [c' s!"pre-compute {S.x1Count} x1 power(s)"] (.letE "x1" (S.ld .x1)),
        .store (S.adr .x1Powers) "data" (S.ix .x1Powers) (pd 1)])
      (cst ("x1" :: ns) rK (persD C.L sel)) :=
    accCons (letR h (hS.ld_ok _ (by decide) (DLe.refl _ _)) hx1 hns.r (by decide))
      (accCons (hS.adrSt .x1Powers (by decide) rfl) accNil)
  unfold OpeningSchedule.x1PowersPC
  dsimp only
  by_cases hn : S.x1Count ≤ 1
  · rw [ite_eq_left hn, List.append_nil]
    exact blockR hhead ["x1"] rfl hns.r rfl (DLe.refl _ _)
  rw [ite_eq_right hn]
  let ns' := "p" :: "acc" :: "x1" :: ns
  let K : Nat → List (String × U256) := fun j =>
    [("p", BitVec.ofNat 256 (S.at' .x1Powers + 32 * j)), ("r", BitVec.ofNat 256 frMod)]
  refine blockR (accApp hhead (T2 := cst ns' (K (S.x1Count - 1)) (persD C.L sel))
    (accCons (S2 := cst ("acc" :: "x1" :: ns) rK (persD C.L sel)) ?_
    (accCons (S2 := cst ns' (K 0) (persD C.L sel)) ?_ (accCons ?_ accNil))))
    ["p", "acc", "x1"] rfl hns.r rfl (DLe.refl _ _)
  · exact letR h rfl (by simp [hacc]) (by simp [hns.r]) (by decide)
  · exact letC rfl (by simp [hp]) (h.varFree (by decide))
      (kle_front (K := rK) (x := "p") (v := BitVec.ofNat 256 (S.at' .x1Powers)) rfl)
  · refine loopC (a := 0) (b := S.x1Count - 1) K (by omega) (by omega) (by simp [ns', hi])
      (h.varFree (by decide)) ?_ (fun _ => rfl) ?_
    · intro j p hp
      simp only [K, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl <;> simp [ns', hns.r]
    · intro j hj
      let nb := "i" :: ns'
      let Kb : Nat → List (String × U256) := fun j' =>
        [("i", BitVec.ofNat 256 (0 + j)), ("p", BitVec.ofNat 256 (S.at' .x1Powers + 32 * j')),
          ("r", BitVec.ofNat 256 frMod)]
      have hw := hS.named .x1Powers (k := j + 1) (by simp only [OpeningWord.entry]; omega)
      refine blockC (K' := Kb (j + 1)) [] (accCons (S2 := cst nb (Kb (j + 1)) (persD C.L sel)) ?_
        (accCons (S2 := cst nb (Kb (j + 1)) (persD C.L sel)) ?_ (accCons ?_ accNil))) ?_
      · refine asgC (by simp [AExpr.ok, PExpr.toAExpr, ns']) (by simp [ns'])
          (h.varFree (by decide)) ?_
        intro y v hy
        simp only [Kb, K, look_kset, look_cons, look_nil] at hy ⊢
        by_cases e1 : "p" = y
        · subst e1
          simpa [AExpr.stat, PExpr.toAExpr, Op2.eval, look_cons, Nat.mul_add, ← Nat.add_assoc,
            BitVec.ofNat_add_ofNat] using hy
        · simpa [e1] using hy
      · exact asgC (by simp [AExpr.ok, PExpr.toAExpr, nb, ns', hns.r]) (by simp [nb, ns'])
          (h.varFree (by decide)) (KLe.kset_fresh _ (by simp [Kb, look_cons]))
      · refine storeData h hS.ok (by simp [AExpr.ok, PExpr.toAExpr, nb, ns']) ?_ hw.2 ?_
        · rw [← hw.1]; simp [AExpr.stat, PExpr.toAExpr, Kb, look_cons]
        · split <;> simp [AExpr.ok, PExpr.toAExpr, nb, ns']
      · intro p hp
        simp only [Kb, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl <;> simp [ns', hns.r]

end Midfall.Proofs.Coverage.Open
