import Midfall.Proofs.Coverage.Sections.Opening.Setup

/-!
# Midfall.Proofs.Coverage.Sections.Opening.PairingInputs: the inputs of the pairing are accepted

## Purpose
The triple of the last sub-block: two multiplications and an addition in a frame of nine words below
the key's payload, and the copies of the two results. Layer: coverage (SPEC §3, §11).

## Main definitions
* `pcsD L a`: the slots after the first `a` words of the frame are written.

## Main statements
* `toFrame_ok`, `scalar_ok`, `frameCall_ok`, `toData_ok`: one lemma for each form of statement.
* `pairingInputs_ok`: **the sub-block keeps the state** where `success` is 0 if a call has failed.

## Proof strategy
The frame's words are written from the first on, in groups that overlap or touch what is there, so a
number says which are written (`dle_extend`).

## Assumptions
The facts `Sched` about the schedule (proved from the plan in `Opening/OfPlan.lean`).

## Not covered
The meaning of the code: the check says that it is accepted, `Midfall.Proofs.Algebra` what it
computes.

## References
`Midfall/Ir/Blocks/Opening/PairingInputs.lean`; `docs/COVERAGE.md` §3.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Open
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall Midfall.Ir Midfall.Gen Midfall.Spec

variable {C : Ctx} {m : MainMap} {S : OpeningSchedule} {fs : Option (List String)}

/-! ### The frame below the payload -/

/-- The slots after the first `a` words of the frame are written. -/
abbrev pcsD (L : Layout) (a : Nat) : DSet := (persD L true).write L "pcs" 0 a

/-- Writing words that overlap or touch the first `a` ones makes a longer beginning. -/
theorem dle_extend {L : Layout} {D : DSet} {r : RegionName} {a i w b : Nat} (h1 : i ≤ a)
    (h2 : b = max a (i + w)) : DLe L (D.write L r 0 b) ((D.write L r 0 a).write L r i w) := by
  intro q j h
  rw [DSet.has_write_iff] at h ⊢
  rw [DSet.has_write_iff]
  rcases h with ⟨rfl, -, h⟩ | ⟨h, h'⟩
  · by_cases hj : i ≤ j ∧ j < i + w
    · exact Or.inl ⟨rfl, hj⟩
    · exact Or.inr ⟨Or.inl ⟨rfl, by omega, by omega⟩, by omega⟩
  · exact Or.inr ⟨Or.inr ⟨h, by omega⟩, by omega⟩

/-- The frame's nine words: their addresses, and that they are inside the region. -/
theorem pcs_at (hS : Sched C m S) {i : Nat} (hi : i < 9) :
    S.lowMptr + 32 * i = C.L.addr "pcs" i ∧ i < (C.L.region "pcs").words := by
  have h1 := hS.room.low
  simp only [Layout.addr, hS.main.low "pcs" (by decide), hS.lowA, true_and]
  omega

/-- The frame is below the payload: `persD` stays. -/
theorem pcs_pers (hS : Sched C m S) {D : DSet} (hD : DLe C.L (persD C.L true) D) {i w : Nat}
    (h : i + w ≤ 9) : DLe C.L (persD C.L true) (D.write C.L "pcs" i w) := by
  have h1 := hS.room.low
  refine persD_write hS.main hS.ok hD _ _ _ (Or.inr (Or.inr (Or.inl ?_)))
  simp only [Layout.addr, hS.main.low "pcs" (by decide), hS.main.vk]
  omega

section Steps
variable {ns : List String}

/-- **A point is copied into the frame.** `a` words of the frame are written before, `b` after. -/
theorem toFrame_ok (hS : Sched C m S) {a b i j : Nat} {r : RegionName} {src : PExpr}
    (hi : i + 4 ≤ 9) (ha : i ≤ a) (hb : b = max a (i + 4)) (ha9 : a ≤ 9)
    (hso : ∀ T, src.toAExpr.ok C.L T = true)
    (hss : src.toAExpr.stat rK = some (BitVec.ofNat 256 (C.L.addr r j)))
    (hw : j + 4 ≤ (C.L.region r).words)
    (hD : ∀ k < 4, (persD C.L true).has C.L r (j + k) = true) :
    Acc1 C fs (fst' ns rK (pcsD C.L a)) (copyPt (S.lowAdr i) "pcs" i src (r, j)).toACode
      (fst' ns rK (pcsD C.L b)) := by
  have hp := pcs_at hS (i := i) (by omega)
  have hp3 := pcs_at hS (i := i + 3) (by omega)
  have ht := pcs_pers hS (DLe.refl _ _) (i := 0) (w := a) (by omega)
  exact Acc1.weaken (copyE rfl (by rw [← hp.1]; rfl) (hso _) hss (by omega) hw
    (hS.main.isRom (by decide)) fun k hk => ht _ _ (hD k hk))
    ⟨rfl, KLe.refl _, dle_extend ha hb, FLe.refl _⟩

/-- **A scalar is stored after the point**: word `i` of the frame. -/
theorem scalar_ok (hS : Sched C m S) {i : Nat} (hi : i < 9) {e : PExpr}
    (he : ∀ D, DLe C.L (persD C.L true) D → e.toAExpr.ok C.L (fst' ns rK D) = true) :
    Acc1 C fs (fst' ns rK (pcsD C.L i)) (PCode.store (S.lowAdr i) "pcs" i e).toACode
      (fst' ns rK (pcsD C.L (i + 1))) := by
  have hp := pcs_at hS hi
  exact Acc1.weaken (storeE rfl (by rw [← hp.1]; rfl) hp.2 (hS.main.isRom (by decide))
    (he _ (pcs_pers hS (DLe.refl _ _) (by omega))))
    ⟨rfl, KLe.refl _, dle_write _ _ _ _ _, FLe.refl _⟩

/-- **A call whose input and output are words of the frame** that are written: `success` stays 0 if
    a call has failed, and the frame stays written. -/
theorem frameCall_ok (hS : Sched C m S) (hr : "r" ∈ ns) (hs : "success" ∈ ns)
    {site p i a w : Nat} (hw : i + w ≤ a) (h4 : 4 ≤ w) (ha : a ≤ 9) :
    Acc1 C fs (fst' ns rK (pcsD C.L a)) (flagCallIfPC "success" site
        { addr := p, inE := S.lowAdr i, inR := "pcs", inI := i, inW := w,
          outE := S.lowAdr i, outR := "pcs", outI := i, outW := 4,
          inF := .hexMin, outF := .hexMin }).toACode
      (fst' ns rK (pcsD C.L a)) := by
  have hp := pcs_at hS (i := i) (by omega)
  have hp' := pcs_at hS (i := i + w - 1) (by omega)
  have hA : (S.lowAdr i).toAExpr.stat rK = some (BitVec.ofNat 256 (C.L.addr "pcs" i)) := by
    rw [← hp.1]; rfl
  have hro : C.L.isRom "pcs" = false := hS.main.isRom (by decide)
  have hD : ∀ j < w, (pcsD C.L a).has C.L "pcs" (i + j) = true := fun j hj => by
    rw [DSet.has_write_iff]; exact Or.inl ⟨rfl, by omega, by omega⟩
  have hD4 : ∀ j < 4, (pcsD C.L a).has C.L "pcs" (i + j) = true := fun j hj => hD j (by omega)
  have hW : i + w ≤ (C.L.region "pcs").words := by omega
  have hW4 : i + 4 ≤ (C.L.region "pcs").words := by omega
  have hk : DLe C.L (pcsD C.L a) ((pcsD C.L a).write C.L "pcs" i 4) :=
    dle_extend (by omega) (by omega)
  exact flagR hS.main (Or.inr (by simp)) hs hr (io_ok rfl rfl rfl hA hA hW hW4 hD hD4 hro)
    (DLe.refl _ _) hk

/-- **A point is copied into a named place of `data`**, from slots that are meaningful. -/
theorem toData_ok (hS : Sched C m S) (w : OpeningWord) (hw : w.entry.2 + 4 ≤ 220) {D : DSet}
    (hD : DLe C.L (persD C.L true) D) {r : RegionName} {j : Nat} {src : PExpr}
    (hso : ∀ T, src.toAExpr.ok C.L T = true)
    (hss : src.toAExpr.stat rK = some (BitVec.ofNat 256 (C.L.addr r j)))
    (hw' : j + 4 ≤ (C.L.region r).words) (hr : ∀ k < 4, D.has C.L r (j + k) = true) :
    Acc1 C fs (fst' ns rK D) (copyPt (S.adr w) "data" (S.ix w) src (r, j)).toACode
      (fst' ns rK (persD C.L true)) := by
  have hn := hS.namedRange w (k := 0) (n := 4) (by omega)
  exact Acc1.weaken (copyE rfl (hS.adr_ok w (by omega) _) (hso _) hss hn hw'
    (hS.main.isRom (by decide)) hr)
    ⟨rfl, KLe.refl _, persD_write hS.main hS.ok hD _ _ _ (Or.inl ⟨rfl, hn⟩), FLe.refl _⟩

end Steps

/-- **The pairing inputs**: from a state where `success` is 0 if a call has failed, to one of the
    same form. The frame's words are written in the order 0–3, 4, 4–7, 8. -/
theorem pairingInputs_ok (hS : Sched C m S) {ns : List String} (hns : Scope ns) (site : Nat) :
    Acc1 C fs (fst' ns rK (persD C.L true)) (.block (toACodeL (S.pairingInputsPC site)))
      (fst' ns rK (persD C.L true)) := by
  have h := hS.main
  have dat : ∀ (w : OpeningWord), w.entry.2 + 4 ≤ 220 → ∀ k < 4,
      (persD C.L true).has C.L "data" (S.ix w + k) = true := fun w hw k hk =>
    persD_data h hS.ok true (hS.named w (k := k) (by omega)).2
  have k12 := hS.key (i := 12) (by decide)
  have k15 := hS.key (i := 15) (by decide)
  have rng : ∀ (w : OpeningWord), w.entry.2 + 4 ≤ 220 → S.ix w + 4 ≤ (C.L.region "data").words :=
    fun w hw => hS.namedRange w (k := 0) (n := 4) (by omega)
  have sub : ∀ a ≤ 9, DLe C.L (persD C.L true) (pcsD C.L a) := fun a ha =>
    pcs_pers hS (DLe.refl _ _) (by omega)
  have hp0 := pcs_at hS (i := 0) (by decide)
  have hp3 := pcs_at hS (i := 3) (by decide)
  have h00 : DLe C.L (pcsD C.L 0) (persD C.L true) := fun q i hq => by
    rw [DSet.has_write_iff] at hq
    rcases hq with ⟨-, -, hq⟩ | ⟨hq, -⟩
    · omega
    · exact hq
  refine blockF (ns' := ns) (K' := rK) (accCons (toData_ok hS .pairingLhs (by decide) (DLe.refl _ _)
      (fun _ => rfl) (hS.adr_ok .pi (by decide) _) (rng .pi (by decide)) (dat .pi (by decide)))
    (accCons (S2 := fst' ns rK (pcsD C.L 4)) (Acc1.strengthen (toFrame_ok hS (a := 0) (by decide)
      (by decide) (by decide) (by decide) (fun _ => rfl) (by rw [← k12.1]; rfl) (by omega)
      (fun k hk => persD_vk h hS.ok true (by omega))) ⟨rfl, KLe.refl _, h00, FLe.refl _⟩)
    (accCons (scalar_ok hS (i := 4) (by decide) fun D hD => ?_)
    (accCons (frameCall_ok hS hns.r hns.success (by decide) (by decide) (by decide))
    (accCons (toFrame_ok hS (a := 5) (b := 8) (by decide) (by decide) (by decide) (by decide)
      (fun _ => rfl) (hS.adr_ok .finalCom (by decide) _) (rng .finalCom (by decide))
      (dat .finalCom (by decide)))
    (accCons (frameCall_ok hS hns.r hns.success (by decide) (by decide) (by decide))
    (accCons (toFrame_ok hS (a := 8) (b := 8) (by decide) (by decide) (by decide) (by decide)
      (fun _ => rfl) (hS.adr_ok .pi (by decide) _) (rng .pi (by decide)) (dat .pi (by decide)))
    (accCons (scalar_ok hS (i := 8) (by decide) fun D hD => hS.ld_ok .x3 (by decide) hD)
    (accCons (frameCall_ok hS hns.r hns.success (by decide) (by decide) (by decide))
    (accCons (frameCall_ok hS hns.r hns.success (by decide) (by decide) (by decide))
    (accCons (toData_ok hS .pairingRhs (by decide) (sub 9 (by decide)) (fun _ => rfl)
      (by rw [← hp0.1]; rfl) (by omega) fun k hk => ?_) accNil)))))))))))
    rfl [] rfl hns.r hns.success rfl (DLe.refl _ _)
  · have := hS.ld_ok .v (by decide) (T := fst' ns rK D) hD
    have hr : "r" ∈ ns := hns.r
    simp only [PExpr.toAExpr, AExpr.ok] at this ⊢
    simp only [this, hr, decide_true, Bool.and_self]
  · rw [DSet.has_write_iff]; exact Or.inl ⟨rfl, by omega, by omega⟩

end Midfall.Proofs.Coverage.Open
