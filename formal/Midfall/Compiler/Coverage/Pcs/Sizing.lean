import Midfall.Compiler.Coverage.Pcs.Requirements
import Midfall.Compiler.Coverage.Pcs.Reservation

/-! Size the PCS scratch directly from the key, including the nonempty linearization bucket. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator
open Midfall.LoweringV3 (listGetMut_eq_ok listSetMut_eq_ok)
namespace Pcs
attribute [local instance] ecTest ecLaw Allocation.columns_lawful
open Streams
variable {s : Streams} {f : PcsQuerySource → Query} {a : PcsQuerySource} {d : Data}

open Allocation
variable {vk : Key} {n i j b : Nat} {cs : Array Nat}
  {m : VerifierMemoryLayout} {v : Halo2VerifyingKey}
  {q : QueryKey} {g : Nat → Allocation.Cell} {ys : List Nat}



theorem Indexed.mono {z : IntermediateSets} (h : Indexed i z) (hi : i ≤ j) :
    Indexed j z := ⟨h.size.trans hi, h.width.trans hi,
  fun _ ha => ⟨(h.rows _ ha).1,(h.rows _ ha).2.trans hi⟩,h.aligned,h.filled⟩

theorem needed_positive (s : Streams) : 0 < needed s := by
  have step (xs : List (List Nat)) (t : Index) (ht : 0 < t.length) :
      0 < (xs.foldl btreeMapEntryOrInsert t).length := by
    induction xs generalizing t with
    | nil => exact ht
    | cons x xs ih =>
      apply ih
      cases hx : t.any fun p => p.1 == x with
      | true => rw [Midfall.LoweringV3.btreeMapEntryOrInsert_of_mem _ _ hx]; exact ht
      | false => rw [Midfall.LoweringV3.btreeMapEntryOrInsert_length_of_not_mem _ _ hx]; omega
  have hl : 0 < ((order s).map Prod.fst).length := by
    rw [List.length_map,order,List.length_map,(ZData.perm s).length_eq,s.length_pcs]
    omega
  obtain ⟨a,ha⟩ := List.exists_mem_of_length_pos hl
  have hw : 0 < (masks (order s)).length := by
    rw [masks,List.length_map]
    exact List.length_pos_of_mem ((first_mem a _).mpr ha)
  unfold needed
  cases he : masks (order s) with
  | nil => rw [he] at hw; contradiction
  | cons x xs =>
    rw [List.foldl_cons]
    exact step _ _ (by rw [Midfall.LoweringV3.btreeMapEntryOrInsert_length_of_not_mem _ _ rfl]; decide)

theorem linear_small (h : Initial vk n b cs) (k : Nat) :
    linearizationTermCount ((schedule vk b cs).metadata.setNumPointSets k) ≤ 136 := by
  let t := schedule vk b cs
  have hs : t.selectors.length ≤ 128 := by
    change ((List.range vk.cs.numFixedColumns).filter _).length ≤ 128
    exact (List.length_filter_le _ _).trans ((List.length_range).le.trans h.dimensions.fixed)
  have hd := h.dimensions.degree
  change vk.csDegree - 1 + t.selectors.length ≤ 136
  omega

theorem sizing (h : Initial vk n b cs) (ha : Available (schedule vk b cs) d)
    (hd : d.dummyEvalWords = []) :
    let t := schedule vk b cs
    ∃ z bs, Planned (t.metadata.setNumPointSets (needed t)) d z bs := by
  let t := schedule vk b cs
  let m := t.metadata.setNumPointSets (needed t)
  have eq : queries m d = queries t.metadata d := Midfall.LoweringV3.queries_setNumPointSets _ _ _
  obtain ⟨z,hz,hi⟩ := positioned (ha.single (form h).unique)
    (eq.trans (ha.answered (form h).unique)) hd
  have hr : z.pointSets.length = needed t := by
    have he : intermediateSets t.metadata d = .ok z := by
      rw [intermediateSets] at hz ⊢
      rw [eq] at hz
      exact hz
    have hp := (form h).width ha hd
    rw [numPointSets,he] at hp
    exact Except.ok.inj hp
  obtain ⟨bs,hb,hg⟩ := buckets hi.bounded
  refine ⟨z,bs,hz,hi.mono ?_,hr,hr.symm ▸ needed_positive t,hb,hg,linear_small h _⟩
  rw [List.length_map]
  exact h.fits.traces

end Pcs


#assert_axioms Pcs.Indexed.mono [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.needed_positive [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.linear_small [propext, Classical.choice, Quot.sound] native []
#assert_axioms Pcs.sizing [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
