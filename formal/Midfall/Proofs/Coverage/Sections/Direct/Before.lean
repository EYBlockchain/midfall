import Midfall.Proofs.Coverage.Sections.Direct.Start

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Before: what a gate needs before its first identity

## Purpose
Before the first identity of a gate the section computes the shifted vectors that no gate before it
has used, and the gate's tables of products. This file proves that the check accepts these lines and
that the vectors and tables are written afterwards. Layer: coverage (SPEC §3, §11).

## Main definitions
* `areasOf D g`: the areas that are written before the first identity of gate `g`.

## Main statements
* `shift_ok`: a shifted vector.
* `table_ok`: a table of products.
* `before_ok`: **everything that a gate needs.**

## Proof strategy
A shifted vector is a loop; round `k` reads limb `k` of the vector without the shift, which is in
place or copied, and writes word `k` of the new area. A table is a call of
`pair_wise_prod_by_degree`, whose body fills the table (`productBody_ok`).

## Assumptions
None beyond `Fits`, `Sound` and `HelpersIn`.

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Direct/Section.lean` (`shiftPC`, `tablePC`, `beforeGate`); PLAN §3, decision 107;
ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct Midfall.Ir.Qvm
open Midfall.Proofs.Quotient.Direct

variable {C : Ctx} {fs : Option (List String)} {ns : List String} {p : ℕ} {D : Placed p}
  {z y : Nat} {As : List (Area (Fr p))}

/-- **A vector without a shift is where it is read**, once the copies are made. -/
theorem written_plain (hA : ∀ v ∈ D.copied, Area.vec v ∈ As) {v : Limbs (Fr p)}
    (hv : v ∈ D.P.vectors) (hs : v.shift = none) : Written D As v :=
  (plain_area hv hs).imp id fun h => hA v h

/-- The shift of a vector that an expression reads is one of its constants. -/
theorem shift_const {v : Limbs (Fr p)} {c : Fr p} (hc : v.shift = some c) :
    ∀ {e : DExpr (Fr p)}, v ∈ e.sumVecs → c ∈ e.constsShifts
  | .const _, h | .one, h | .read _, h | .pairs .., h => by simp [DExpr.sumVecs] at h
  | .sum cs w, h => by
      obtain rfl : v = w := by simpa [DExpr.sumVecs] using h
      simp [DExpr.constsShifts, hc]
  | .neg a, h => shift_const hc (e := a) h
  | .add a b, h | .mul a b, h => by
      simp only [DExpr.sumVecs, DExpr.constsShifts, List.mem_append] at h ⊢
      exact h.imp (fun h => shift_const hc h) fun h => shift_const hc h

/-- The shift of a listed vector is in the key's table, if it is not small. -/
theorem shift_pool {v : Limbs (Fr p)} (hv : v ∈ D.P.shifted)
    (hp : DProgram.pooled (v.shift.getD 0) = true) : v.shift.getD 0 ∈ D.P.pool := by
  simp only [DProgram.shifted, List.mem_eraseDups, List.mem_filter, List.mem_flatMap] at hv
  obtain ⟨⟨g, hg, hv⟩, hs⟩ := hv
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hs
  rw [hc] at hp ⊢
  exact List.mem_eraseDups.mpr (List.mem_filter.mpr
    ⟨List.mem_flatMap.mpr ⟨g, hg, shift_const hc hv⟩, hp⟩)

/-! ### A shifted vector -/

/-- **A shifted vector**: afterwards all its limbs are there. -/
theorem shift_ok (h : Fits C.L D) (hD : Sound D) (hy : y ≤ D.P.m)
    (hA : ∀ v ∈ D.copied, Area.vec v ∈ As) (hq : "q_r" ∈ ns) (hi : "q_i" ∉ ns)
    {v : Limbs (Fr p)} (hv : v ∈ D.P.shifted) :
    AccM C fs ns [] [(shiftPC D v).toACode] ns [] (Mem C.L D z y As)
      (Mem C.L D z y (As ++ [.vec v])) := by
  -- Strategy: `loop_ok`; before round `k` the first `k` limbs are written. Round `k` loads limb `k`
  -- of the vector without the shift (`limb_ok`) and stores into word `k` of the area.
  obtain ⟨s1, s2⟩ := hD.clean.shifted_base hv
  have hw : Written D As v.base := written_plain hA s2 rfl
  have hna := shift_not_adjacent (D := D) s1
  have hin := shift_area (D := D) hv
  have room := h.area_room hin
  have hsz : (Area.vec v).size = v.len := rfl
  have o := h.order
  have hw32 : 32 * v.len < 2 ^ 256 := by have := area_end D hin; omega
  have key := loop_ok (C := C) (fs := fs) (ns := ns) (n := v.len) (a := 0) (b := 32 * v.len)
    (x := "q_i") (body := fun k => toACodeL
      [.store (padd (vecPX D v) (pv "q_i")) "msm" (D.areaAt (.vec v) + k)
        (paddmod (.load (padd (vecPX D v.base) (pv "q_i")) (D.limbAt v.base k).1
          (D.limbAt v.base k).2) (constPX D (v.shift.getD 0)) (pv "q_r"))])
    (P := fun k S => Mem C.L D z y As S ∧ Part C.L D (.vec v) k S) hi (h.free (by decide))
    (by omega) hw32 (fun _ => rfl) fun k hk => AccM.one fun S ⟨hS, hP⟩ => ?_
  · exact key.imp (fun S hS => ⟨hS, Part.zero⟩) fun S hS => hS.1.add hin hS.2
  · have hst : ∀ (nm : String) (a : Nat), (PExpr.toAExpr (padd (pn nm a) (pv "q_i"))).stat
        [("q_i", BitVec.ofNat 256 (0 + 32 * k))] = some (BitVec.ofNat 256 (a + 32 * k)) :=
      fun nm a => by simp [PExpr.toAExpr, AExpr.stat, look_cons, Op2.eval, BitVec.ofNat_add]
    have hok : ∀ (nm : String) (a : Nat), (PExpr.toAExpr (padd (pn nm a) (pv "q_i"))).ok C.L
        (lb ("q_i" :: ns) [("q_i", BitVec.ofNat 256 (0 + 32 * k))] S) = true :=
      fun nm a => ok_op2 rfl (ok_var (by simp))
    refine ⟨_, Acc1.storeS (hok _ _) (ok_op3 ((limb_ok h hD hS s2 hw hk).ok (hok _ _) (hst _ _))
      (constPX_ok fun hp => hS.pool h (shift_pool hv hp)) (ok_var (by simp [hq])))
      ((hst _ _).trans ?_) (by omega) (h.isRom (by decide)) (DLe.refl _ _),
      hS.write_area h hy hin (by omega), hP.write h⟩
    rw [h.addrs.2.2.2.2.2]
    simp only [Placed.vecAddr, hna, Bool.false_eq_true, ite_false, Placed.msmAddr]
    congr 2
    omega

/-! ### A table of products -/

/-- **A table of products**: afterwards all its entries are there. -/
theorem table_ok (h : Fits C.L D) (hD : Sound D) (hH : HelpersIn C D) (hy : y ≤ D.P.m)
    (hA : ∀ v ∈ D.copied, Area.vec v ∈ As) {t : Nat × Limbs (Fr p) × Limbs (Fr p)}
    (ht : t ∈ D.P.tables) :
    AccM C fs ns [] [(tablePC D t).toACode] ns [] (Mem C.L D z y As)
      (Mem C.L D z y (As ++ [.tab t])) := by
  -- Strategy: the call rule with the body's triple; the parameters are the three addresses.
  obtain ⟨⟨x1, x2⟩, y1, y2⟩ := hD.clean.table_vecs ht
  have hin := table_area (D := D) ht
  refine AccM.one fun S hS => ?_
  obtain ⟨S', b1, b2, b3⟩ := productBody_ok (z := z) (As := As) (X := D.vecAddr t.2.1)
    (Y := D.vecAddr t.2.2) (xs := D.limbAt t.2.1) (ys := D.limbAt t.2.2) h hy hin
    (nx := t.2.1.len) (ny := t.2.2.len) rfl
    (fun S' hS' i hi => limb_ok h hD hS' x2 (written_plain hA x2 x1) hi)
    (fun S' hS' i hi => limb_ok h hD hS' y2 (written_plain hA y2 y1) hi) S hS
  refine ⟨S', ?_, b2.add hin b3⟩
  exact call_ok (V := S') (K := []) ["s", "r"] (hH.products t ht)
    (productBody_erase D t.2.1.len t.2.2.len _ _ _)
    (by simp [PExpr.toAExpr, AExpr.ok, vecPX]) rfl rfl
    (show ["t", "xs", "ys"].Nodup by decide)
    (fun x (hx : x ∈ ["t", "xs", "ys"]) => h.free (by rintro rfl; revert hx; decide))
    (KLe.refl _) (b1.toV _) (DLe.refl _ _)

/-! ### Everything -/

/-- **The areas that are written before the first identity of gate `g`.** -/
def areasOf (D : Placed p) (g : Nat) : List (Area (Fr p)) :=
  (shiftsOf D g).map .vec ++ (D.P.tables.filter (·.1 = g)).map .tab

/-- **What gate `g` needs is written.** -/
theorem before_ok (h : Fits C.L D) (hD : Sound D) (hH : HelpersIn C D) (hy : y ≤ D.P.m)
    (hA : ∀ v ∈ D.copied, Area.vec v ∈ As) (hq : "q_r" ∈ ns) (hi : "q_i" ∉ ns) (g : Nat) :
    AccM C fs ns [] (toACodeL (beforeGate D g)) ns [] (Mem C.L D z y As)
      (Mem C.L D z y (As ++ areasOf D g)) := by
  rw [beforeGate, toACodeL_append, toACodeL_map, toACodeL_map, areasOf, ← List.append_assoc]
  refine AccM.append (ns' := ns) (K' := []) (Q := Mem C.L D z y (As ++ (shiftsOf D g).map .vec))
    ?_ ?_
  · refine (AccM.map (fun v => (shiftPC D v).toACode)
      (fun done => Mem C.L D z y (As ++ done.map .vec)) (shiftsOf D g) []
      fun v rest pre e => ?_).imp (fun S hS => by simpa using hS) fun S hS => by simpa using hS
    have hv : v ∈ shiftsOf D g := by rw [e]; simp
    have hv : v ∈ D.P.shifted := (List.mem_filter.mp hv).1
    simpa using shift_ok (As := As ++ pre.map .vec) h hD hy
      (fun v hv => List.mem_append_left _ (hA v hv)) hq hi hv
  · refine (AccM.map (fun t => (tablePC D t).toACode)
      (fun done => Mem C.L D z y (As ++ (shiftsOf D g).map .vec ++ done.map .tab))
      (D.P.tables.filter (·.1 = g)) [] fun t rest pre e => ?_).imp
        (fun S hS => by simpa using hS) fun S hS => by simpa using hS
    have ht : t ∈ D.P.tables.filter (·.1 = g) := by rw [e]; simp
    have ht : t ∈ D.P.tables := (List.mem_filter.mp ht).1
    simpa using table_ok (As := As ++ (shiftsOf D g).map .vec ++ pre.map .tab) h hD hH hy
      (fun v hv => List.mem_append_left _ (List.mem_append_left _ (hA v hv))) ht

end Midfall.Proofs.Coverage.Direct
