import Midfall.Compiler.Opening.Simulate
import Midfall.Compiler.Opening.Build

/-!
Static point sets are paired with their evaluation arrays, then each
row gets a proof evaluation and an inverse slot. The non-singleton in
the schedule witnesses rejection on the collapsed rotation grid.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Opening

open Midfall Midfall.Halo2 Midfall.Assumptions

open Midfall.Lowering (FrR)
open Midfall.CheckedGenerator.Vm (Memory Term)
open Midfall.CheckedGenerator.Vm.Execution (plus times)


def qAt (i : Nat) : Term := .load (1,i)

def qTerms (n : Nat) : List Term := (List.range n).map qAt

def Table (m : Memory) (qs : List FrR) : Prop := ∀ i, m 1 i = qs[i]?.getD 0

theorem Table.values {m : Memory} {qs : List FrR} (h : Table m qs) {n : Nat}
    (hn : n = qs.length) : Opening.values m (qTerms n) = qs := by
  subst n
  apply List.ext_getElem
  · simp [Opening.values,qTerms]
  · intro i _ hi
    simp only [Opening.values,qTerms,List.getElem_map,List.getElem_range,qAt,
      Term.eval,show ∀ j, m 1 j = qs[j]?.getD 0 from h,List.getElem?_eq_getElem hi,Option.getD_some]

abbrev StaticRow := Array FrR × Array Term

def Joint.tables (z : Joint) : List StaticRow := z.sets.toList.zip z.evaluations.toList

def makeRow (rot : FrR → Term) (p : StaticRow × Nat) : Row :=
  ⟨p.1.1.map rot,p.1.2,qAt p.2,.load (4,p.2)⟩

def Joint.rows (z : Joint) (rot : FrR → Term) : List Row :=
  z.tables.zipIdx.map (makeRow rot)

def Joint.valid (z : Joint) (n : Nat) : Bool :=
  decide (z.tables.length = n ∧ z.sets.size = n ∧ z.evaluations.size = n ∧
    z.commitments.size = n) &&
  z.tables.all (fun t => decide (t.1.size = t.2.size ∧ t.1.toList.Nodup)) &&
  z.tables.any (fun t => decide (1 < t.1.size))

structure Shape (z : Joint) (n : Nat) : Prop where
  count : z.tables.length = n
  nsets : z.sets.size = n
  nevals : z.evaluations.size = n
  points : z.commitments.size = n
  align : ∀ t ∈ z.tables, t.1.size = t.2.size ∧ t.1.toList.Nodup
  multi : ∃ t ∈ z.tables, 1 < t.1.size

variable {G : Type} {u : Rename G} {z : Joint} {n : Nat}
  {m m' : Memory} {rot : FrR → Term} {qs : List FrR}

theorem Joint.valid_sound (h : z.valid n = true) : Shape z n := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.any_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2.1,h.1.1.2.2.2,h.1.2,h.2⟩

def inverseAt (rows : List Row) (base : Memory) (x3 : Term) (i : Nat) : FrR :=
  match rows[i]? with
  | none => 0
  | some row => ((row.guard x3).eval base)⁻¹

def Rotates (m : Memory) (rot : FrR → Term) (u : Rename G) : Prop :=
  ∀ f, (rot f).eval m = u.scale f

theorem Rotates.array (h : Rotates m rot u) (xs : Array FrR) :
    fieldArray m (xs.map rot) = xs.map u.scale := by
  rw [fieldArray,Array.map_map,show Term.eval m ∘ rot = u.scale from funext h]

theorem Row.same_guard (r : Row) (x3 : Term) (hx : x3.eval m = x3.eval m')
    (he : fieldArray m r.points = fieldArray m' r.points) :
    (r.guard x3).eval m = (r.guard x3).eval m' := by
  rw [guard,product_eval,product_eval,factor_values,factor_values,hx,he]

theorem inverse_at (z : Joint) (hr : Rotates m rot u) (hr' : Rotates m' rot u)
    {x3 : Term} (hx : x3.eval m = x3.eval m')
    (hi : ∀ i, m 4 i = inverseAt (z.rows rot) m' x3 i) :
    ∀ row ∈ z.rows rot, row.inverse.eval m = ((row.guard x3).eval m)⁻¹ := by
  rw [Joint.rows,List.forall_mem_map]
  rintro ⟨t,i⟩ ht
  have hi' : (z.rows rot)[i]? = some (makeRow rot (t,i)) := by
    rw [Joint.rows,List.getElem?_map,List.getElem?_zipIdx,
      List.mem_zipIdx_iff_getElem?.mp ht,Option.map_some,Option.map_some,Nat.zero_add]
  change m 4 i = _
  rw [hi,inverseAt,hi']
  dsimp only
  rw [Row.same_guard _ _ hx (by rw [makeRow]; dsimp only; rw [hr.array,hr'.array])]

theorem Shape.rows_valid (h : Shape z n) (hr : Rotates m rot u)
    (hx : u.x ≠ 0) {x3 : Term}
    (hi : ∀ row ∈ z.rows rot, row.inverse.eval m = ((row.guard x3).eval m)⁻¹) :
    ∀ row ∈ z.rows rot, row.Valid m x3 := by
  intro row hm
  refine ⟨?_,?_,hi row hm⟩ <;>
    obtain ⟨⟨t,i⟩,ht,rfl⟩ := List.mem_map.mp hm <;>
    obtain ⟨ha,hn⟩ := h.align t (List.mem_iff_getElem?.mpr
      ⟨i,List.mem_zipIdx_iff_getElem?.mp ht⟩)
  · simp only [makeRow,Array.size_map,ha]
  · simp only [makeRow,hr.array,Array.toList_map]
    exact hn.map (fun _ _ he => mul_left_cancel₀ hx he)

theorem Shape.collapsed (h : Shape z n) (hr : Rotates m rot u)
    (hx : u.x = 0) (x3 : Term) : ¬Clean m (guards (z.rows rot) x3) := by
  obtain ⟨t,ht,hs⟩ := h.multi
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp ht
  let row := makeRow rot (t,i)
  have hm : row ∈ z.rows rot := List.mem_map.mpr
    ⟨(t,i),List.mem_zipIdx_iff_getElem?.mpr hi,rfl⟩
  intro hc
  apply hc (row.guard x3) (List.mem_map.mpr ⟨row,List.mem_reverse.mpr hm,rfl⟩)
  apply row.collapsed m x3 (by simpa only [row,makeRow,Array.size_map] using hs)
  simp only [row,makeRow,Array.toList_map,List.forall_mem_map,show ∀ f, (rot f).eval m = u.scale f
    from hr,Rename.scale,hx,zero_mul,implies_true]

theorem Joint.rows_eq (z : Joint) (hr : Rotates m rot u)
    (hq : Table m qs) (hl : z.tables.length = qs.length) :
    (z.rows rot).map (fun row => row.native m) =
      (((z.sets.map (Array.map u.scale)).toList.zip
        (z.evaluations.map (fieldArray m)).toList).zip qs) := by
  nth_rw 1 [← hq.values hl]
  rw [Array.toList_map,Array.toList_map,List.zip_map,values,qTerms,List.map_map,
    List.zip_map,rows,List.map_map,List.zipIdx_eq_zip_range',List.range_eq_range']
  unfold tables
  apply List.map_congr_left
  intro p _
  simp only [Function.comp_apply,makeRow,Row.native,hr.array,Prod.map]

theorem Shape.fEval (h : Shape z n) (hr : Rotates m rot u) (hx : u.x ≠ 0)
    (hq : Table m qs) (hn : n = qs.length) (x2 x3 : Term)
    (hi : ∀ row ∈ z.rows rot, row.inverse.eval m = ((row.guard x3).eval m)⁻¹) :
    Reflects m (guards (z.rows rot) x3) (fValue (z.rows rot) x2 x3)
      (MultiPrepare.fEval (z.sets.map (Array.map u.scale))
        (z.evaluations.map (fieldArray m)) qs (x2.eval m) (x3.eval m)) :=
  simulate_rows _ _ _ _ _ _ _ (z.rows_eq hr hq (h.count.trans hn)) (h.rows_valid hr hx hi)

#assert_axioms Shape.fEval [propext, Classical.choice, Quot.sound] native []
#assert_axioms Shape.collapsed [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Opening
