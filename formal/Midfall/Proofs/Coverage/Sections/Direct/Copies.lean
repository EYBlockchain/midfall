import Midfall.Proofs.Coverage.Sections.Direct.Start

/-!
# Midfall.Proofs.Coverage.Sections.Direct.Copies: the vectors that are copied

## Purpose
A vector whose limbs are not neighbours in the evaluation table is copied, so that a helper can read
it as an array. This file proves that the check accepts the copies and that all limbs of these
vectors are there afterwards. Layer: coverage (SPEC §3, §11).

## Main definitions
None.

## Main statements
* `runLens_ok`: the lengths of the groups of neighbours.
* `copyRun_ok`: the copy of one group.
* `copies_ok`: **all copies.**

## Proof strategy
The copy of a vector is a list of groups of neighbours. `runLens` gives their lengths: their sum is
the number of limbs, and in a group each address is 32 after the one before. So a group is one
interval of `data`, and its words are written right after those of the groups before it. The
invariant is that the first limbs of the vector are written (`Part`).

## Assumptions
None beyond `Fits` and `Sound`.

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Direct/Section.lean` (`runLens`, `copyRunPC`, `copyPC`); PLAN §3, decision 107;
ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.Direct
open YulSemantics hiding Res
open YulSemantics.EVM hiding Layout
open Midfall.Ir.Qvm hiding copyRunPC
open Midfall.Ir Midfall.Gen Midfall.Halo2 Midfall.Gen.Direct
open Midfall.Proofs.Quotient.Direct

/-! ### Groups of neighbours -/

/-- `l` are the lengths of groups of the list `as`, one after the other: together they are the whole
    list; each has an element; and in a group, element `j` is the first one plus `32·j`. -/
def Groups (as l : List Nat) : Prop :=
  l.sum = as.length ∧ ∀ q (hq : q < l.length), 1 ≤ l[q] ∧
    ∀ j < l[q], as.getD ((l.take q).sum + j) 0 = as.getD (l.take q).sum 0 + 32 * j

/-- One more element, in a group of its own. -/
theorem Groups.new {a : Nat} {as l : List Nat} (h : Groups as l) : Groups (a :: as) (1 :: l) := by
  refine ⟨by simp [h.1]; omega, fun q hq => ?_⟩
  cases q with
  | zero => exact ⟨Nat.le_refl _, fun j hj => by
      obtain rfl : j = 0 := by simpa using hj
      simp⟩
  | succ q =>
      obtain ⟨h1, h2⟩ := h.2 q (by simpa using hq)
      refine ⟨by simpa using h1, fun j hj => ?_⟩
      have := h2 j (by simpa using hj)
      simpa [Nat.add_comm 1, Nat.add_right_comm _ 1 j] using this

/-- One more element, 32 before the first one: it joins the first group. -/
theorem Groups.join {a b n : Nat} {as l : List Nat} (h : Groups (b :: as) (n :: l))
    (hb : b = a + 32) : Groups (a :: b :: as) ((n + 1) :: l) := by
  refine ⟨by have := h.1; simp at this ⊢; omega, fun q hq => ?_⟩
  cases q with
  | zero =>
      refine ⟨by simp, fun j hj => ?_⟩
      cases j with
      | zero => simp
      | succ j =>
          have := (h.2 0 (by simp)).2 j (by simpa using hj)
          simp only [List.take_zero, List.sum_nil, Nat.zero_add] at this
          simp only [List.take_zero, List.sum_nil, Nat.zero_add, List.getD_cons_succ,
            List.getD_cons_zero] at this ⊢
          omega
  | succ q =>
      obtain ⟨h1, h2⟩ := h.2 (q + 1) (by simpa using hq)
      refine ⟨by simpa using h1, fun j hj => ?_⟩
      have := h2 j (by simpa using hj)
      have e : ((n + 1) :: l).take (q + 1) = (n + 1) :: l.take q := rfl
      have e' : (n :: l).take (q + 1) = n :: l.take q := rfl
      rw [e', List.sum_cons] at this
      rw [e, List.sum_cons, show n + 1 + (l.take q).sum + j = n + (l.take q).sum + j + 1 by omega,
        show n + 1 + (l.take q).sum = n + (l.take q).sum + 1 by omega]
      simpa using this

/-- **`runLens` gives the lengths of groups of neighbours.** -/
theorem runLens_ok : ∀ as : List Nat, Groups as (runLens as)
  | [] => ⟨rfl, fun q hq => absurd hq (Nat.not_lt_zero q)⟩
  | [a] => Groups.new (as := []) (l := []) ⟨rfl, fun q hq => absurd hq (Nat.not_lt_zero q)⟩
  | a :: b :: as => by
      have ih := runLens_ok (b :: as)
      rw [runLens]
      split
      · next n l e =>
          rw [e] at ih
          split
          · next hb => exact ih.join hb
          · exact ih.new
      · next e => rw [e] at ih; exact absurd ih.1 (by simp)

/-! ### The copies -/

variable {C : Ctx} {fs : Option (List String)} {ns : List String} {p : ℕ} {D : Placed p}
  {z y : Nat} {As : List (Area (Fr p))}

/-- The address `a`, or `add(a, 32·i)`. -/
theorem plusWords_ok {L : Layout} {S : DSet} (s : String) (a i : Nat) :
    (plusWords (pn s a) i).toAExpr.ok L (lb ns [] S) = true ∧
    (plusWords (pn s a) i).toAExpr.stat [] = some (BitVec.ofNat 256 (a + 32 * i)) := by
  unfold plusWords
  split
  · next h => subst h; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, stat_add _ _ _⟩

/-- **The copy of a group of neighbours**: limbs `i` to `i + n - 1`, after the limbs before `i`. -/
theorem copyRun_ok (h : Fits C.L D) (hD : Sound D) (hy : y ≤ D.P.m) {v : Limbs (Fr p)}
    (hv : v ∈ D.copied) {i n : Nat} (hn : 1 ≤ n) (hi : i + n ≤ v.len)
    (ha : ∀ j < n, D.addr (v.read (i + j)) = D.addr (v.read i) + 32 * j) :
    AccM C fs ns [] [(copyRunPC D v i n).toACode] ns []
      (fun S => Mem C.L D z y As S ∧ Part C.L D (.vec v) i S)
      (fun S => Mem C.L D z y As S ∧ Part C.L D (.vec v) (i + n) S) := by
  -- Strategy: the target is word `i` of the vector's area; the source is `n` words of `data` from
  -- limb `i` on. One limb is a load and a store, more are one `mcopy`.
  refine AccM.one fun S ⟨hS, hP⟩ => ?_
  obtain ⟨c1, c2, c3⟩ := copied_spec hv
  have hb := vectors_plain (List.mem_filter.mp hv).1 c2
  have hro := h.isRom (r := "msm") (by decide)
  have room := h.area_room c3
  have hsz : (Area.vec v).size = v.len := rfl
  have o := h.order
  have hva : D.vecAddr v + 32 * i = C.L.addr "msm" (D.areaAt (.vec v) + i) := by
    rw [h.addrs.2.2.2.2.2]
    simp only [Placed.vecAddr, c1, Bool.false_eq_true, ite_false, Placed.msmAddr]
    omega
  have hd := plusWords_ok (L := C.L) (ns := ns) (S := S) (D.P.vecName v) (D.vecAddr v) i
  rw [hva] at hd
  have rd : ∀ j < n, D.dataAt (v.read i) + j = D.dataAt (v.read (i + j)) ∧
      Readable C.L S (D.addr (v.read (i + j))) ("data", D.dataAt (v.read (i + j))) := fun j hj => by
    obtain ⟨q1, q2, q3⟩ := hD.limb v hb i (by omega)
    refine ⟨?_, hS.read_data h (hD.limb v hb (i + j) (by omega))⟩
    simp only [Placed.dataAt, dataIx, ha j hj]
    omega
  have r0 := (rd 0 (by omega)).2
  rw [Nat.add_zero] at r0
  refine ⟨_, ?_, hS.write_area h hy c3 (k := i) (w := n) (by omega), hP.write h⟩
  unfold copyRunPC
  dsimp only
  split
  · next e =>
      subst e
      exact Acc1.storeS hd.1 (r0.ok rfl rfl) hd.2 (by omega) hro (DLe.refl _ _)
  · have rl := (rd (n - 1) (by omega)).2.room
    have e1 := (rd (n - 1) (by omega)).1
    exact Acc1.copyMS hd.1 rfl hd.2 (by
      simp only [readPX, PExpr.toAExpr, AExpr.stat, r0.addr]) (by omega)
      (by simp only at rl ⊢; omega) hro
      (fun j hj => by rw [(rd j hj).1]; exact (rd j hj).2.has) (DLe.refl _ _)

/-- **The copy of a vector.** -/
theorem copy_ok (h : Fits C.L D) (hD : Sound D) (hy : y ≤ D.P.m) {v : Limbs (Fr p)}
    (hv : v ∈ D.copied) : AccM C fs ns [] (toACodeL (copyPC D v)) ns [] (Mem C.L D z y As)
      (Mem C.L D z y (As ++ [.vec v])) := by
  -- Strategy: group by group; before group `q` as many limbs are written as the groups before have.
  obtain ⟨g1, g2⟩ := runLens_ok ((List.range v.len).map fun i => D.addr (v.read i))
  unfold copyPC
  dsimp only
  generalize runLens ((List.range v.len).map fun i => D.addr (v.read i)) = l at g1 g2
  rw [List.length_map, List.length_range] at g1
  rw [toACodeL_map]
  have key := AccM.map (C := C) (fs := fs) (ns := ns) (K := [])
    (fun n : Nat × Nat => (copyRunPC D v (l.take n.2).sum n.1).toACode)
    (fun done S => Mem C.L D z y As S ∧ Part C.L D (.vec v) (done.map Prod.fst).sum S) l.zipIdx []
    fun a rest pre e => ?_
  · refine key.imp (fun S hS => ⟨hS, Part.zero⟩) fun S hS => ?_
    refine hS.1.add (copied_spec hv).2.2 ?_
    have := hS.2
    rwa [List.nil_append, List.zipIdx_map_fst, g1] at this
  · -- the element `a` is number `pre.length`
    have hlt : pre.length < l.length := by
      have := congrArg List.length e
      simp only [List.length_zipIdx, List.length_append, List.length_cons] at this
      omega
    have ea : a = (l[pre.length], pre.length) := by
      have h1 : l.zipIdx[pre.length]? = some a := by rw [e]; simp
      rw [List.getElem?_zipIdx, List.getElem?_eq_getElem hlt] at h1
      simpa using h1.symm
    have ep : pre.map Prod.fst = l.take pre.length := by
      have h1 := congrArg (fun x => (x.take pre.length).map Prod.fst) e
      simp only [List.take_left', List.map_take, List.zipIdx_map_fst] at h1
      simpa using h1.symm
    obtain ⟨c1, c2⟩ := g2 pre.length hlt
    have hle : (l.take pre.length).sum + l[pre.length] ≤ v.len := by
      have h1 : (l.take (pre.length + 1)).sum ≤ l.sum := by
        conv_rhs => rw [← List.take_append_drop (pre.length + 1) l, List.sum_append]
        omega
      rw [List.sum_take_succ _ _ hlt] at h1
      omega
    subst ea
    simp only [List.nil_append, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Nat.add_zero, ep]
    refine copyRun_ok h hD hy hv c1 hle fun j hj => ?_
    have := c2 j hj
    rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      Option.getD_some, Option.getD_some, List.getElem_map, List.getElem_map, List.getElem_range,
      List.getElem_range] at this

/-- **All copies**: afterwards every limb of the copied vectors is there. -/
theorem copies_ok (h : Fits C.L D) (hD : Sound D) (hy : y ≤ D.P.m) :
    AccM C fs ns [] (toACodeL (copiesPC D)) ns [] (Mem C.L D z y [])
      (Mem C.L D z y (D.copied.map .vec)) := by
  rw [copiesPC, toACodeL_prePC, toACodeL_flatMap]
  exact AccM.flatMap (fun v => toACodeL (copyPC D v))
    (fun done => Mem C.L D z y (done.map .vec)) D.copied [] fun v rest pre e => by
      simpa using copy_ok h hD hy (As := pre.map .vec) (v := v) (by rw [e]; simp)

end Midfall.Proofs.Coverage.Direct
