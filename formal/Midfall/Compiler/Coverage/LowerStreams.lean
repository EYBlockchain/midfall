import Midfall.Compiler.Coverage.StreamLength
import Midfall.Compiler.Coverage.Chunks

/-! A schedule for every admissible native key. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances

variable {vk : Key} {n i : Nat}

variable {b : Nat} {cs : Array Nat}

def site (q : Column × Rotation) := QueryKey.new q.1.index q.2.int

def schedule (v : Key) (b : Nat) (cs : Array Nat) : Streams :=
  let c := v.cs
  { adv := c.numAdviceColumns
    fixed := c.numFixedColumns
    simple := c.numSimpleSelectors
    quotient := v.csDegree - 1
    adviceQ := c.adviceQueries.toList.map site
    fixedQ := c.fixedQueries.toList.map site
    instanceQ := c.instanceQueries.toList.map site
    selectors := (List.range c.numFixedColumns).filter c.hasSimpleSelectorCol
    columns := c.permutation.columns.toList
    stride := v.csDegree - 2
    sets := if c.permutation.columns.toList.isEmpty then 0
            else divCeil c.permutation.columns.toList.length (v.csDegree - 2)
    chunks := cs.toList
    trash := c.trashcans.size
    rotation := -((b : Int) + 1)
    gates := (c.gates.map fun g => g.polynomials.size).foldl (fun a b => a + b) 0 }

theorem ceil_bound (a d : Nat) (h : 0 < d) : divCeil a d ≤ a := by
  rw [divCeil,← Nat.lt_succ_iff,Nat.div_lt_iff_lt_mul h,Nat.succ_mul]
  have h' : a ≤ a * d := Nat.le_mul_of_pos_right a h
  omega

theorem Circuit.sets (h : Circuit vk n) : (schedule vk b cs).sets ≤ 64 := by
  obtain ⟨_,m⟩ := h.bounded
  have hd := m.degree
  simp only [schedule,Array.length_toList]
  split
  · exact Nat.zero_le _
  · exact le_trans (ceil_bound _ _ (by omega)) m.permutation

theorem Circuit.columns (h : Circuit vk n) :
    (schedule vk b cs).instanceQ = [QueryKey.new 0 0,QueryKey.new 1 0] := by
  have hq := congrArg (List.map fun x : Nat × Int => QueryKey.new x.1 x.2) h.queries.inputs
  rw [List.map_map] at hq
  exact hq

theorem Circuit.committed (h : Circuit vk n) :
    (schedule vk b cs).committed = [QueryKey.new 0 0] := by
  rw [Streams.committed,h.columns]
  rfl

theorem Circuit.ordinary (h : Circuit vk n) :
    (schedule vk b cs).ordinary.length = vk.cs.numFixedColumns - vk.cs.numSimpleSelectors := by
  simp only [Streams.ordinary,schedule,List.filter_map,List.length_map]
  refine Eq.trans (congrArg List.length ?_) h.queries.ordinary
  apply List.filter_congr
  intro q hq
  have hb := (h.queries.fixed _ hq).2.1
  simp [site,QueryKey.new,hb]

theorem Circuit.selectors (h : Circuit vk n) : vk.cs.numSimpleSelectors ≤ vk.cs.numFixedColumns := by
  rw [h.queries.selectors]
  exact (List.length_filter_le _ _).trans (le_of_eq List.length_range)

theorem Circuit.fits (h : Circuit vk n) (hl : cs.size = vk.cs.lookups.size)
    (hw : ∀ c ∈ cs.toList, c ≤ 33) : (schedule vk b cs).Fits := by
  refine ⟨h.queries.selectors,h.committed,?_,?_⟩
  · intro j hj
    simp only [schedule,List.map_map]
    exact h.queries.covers j hj
  · obtain ⟨_,m⟩ := h.bounded
    have hd := m.opened
    have hb := m.fixed
    have hp := m.permutation
    have ht := m.trash
    have hs := h.sets (cs := cs) (b := b)
    have hx := m.lookups
    have hz : Streams.zCount (schedule vk b cs).sets ≤ 3 * 64 := by
      unfold Streams.zCount; split <;> omega
    have hl' : cs.toList.sum ≤ cs.size * 33 := by
      simpa using List.sum_le_length_nsmul cs.toList 33 hw
    rw [Streams.length_pcs,Streams.length_evals,h.committed,h.ordinary]
    simp only [schedule,List.length_cons,List.length_nil,List.length_map,Array.length_toList] at hz ⊢
    omega


#assert_axioms ceil_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.sets [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.columns [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.committed [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.ordinary [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.selectors [propext, Classical.choice, Quot.sound] native []
#assert_axioms Circuit.fits [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
