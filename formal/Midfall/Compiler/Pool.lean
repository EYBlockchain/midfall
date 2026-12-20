import Midfall.Compiler.Frame
import Midfall.Generator.Vk

/-! Direct constant pooling. The ordinary expression path of
`quotient_numerator/direct/mod.rs` pools scalars longer than three bytes in
first-use order. The table stores the actual scalars, each as a 256-bit
word. A later pass may prepend coefficient runs. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Direct

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions

abbrev Gates := List (Identity FrR)

def pooled (x : FrR) : Bool := decide (2^24 ≤ x.val)

def coefficients : Expr FrR → List FrR
  | .constant x => if pooled x then [x] else []
  | .simpleSelector _ | .slot _ => []
  | .negated e => coefficients e
  | .sum a b | .product a b => coefficients a ++ coefficients b

def pool (gs : Gates) : List FrR := (gs.flatMap fun g => coefficients g.2).eraseDups

def entry (x : FrR) (i : Nat) : VkTableWord :=
  { value := frWord x
    label := s!"QC_{i} = {x.val}"
    headers := if i = 0 then ["scalar constants QC_i of the identity trees, by first use"] else [] }

def table (gs : Gates) : List VkTableWord :=
  (pool gs).zipIdx.map fun (x, i) => entry x i

theorem mem_pool {gs : Gates} {x : FrR} :
    x ∈ pool gs ↔ ∃ g ∈ gs, x ∈ coefficients g.2 := by
  simp [pool]

theorem table_length (gs : Gates) : (table gs).length = (pool gs).length := by
  simp [table]

theorem table_at {gs : Gates} {i : Nat} {x : FrR} (hx : (pool gs)[i]? = some x) :
    (table gs)[i]? = some (entry x i) := by
  simp [table, List.getElem?_zipIdx, hx]

theorem constant_slot {gs : Gates} {g : Identity FrR} {x : FrR}
    (hg : g ∈ gs) (hx : x ∈ coefficients g.2) :
    let i := (pool gs).idxOf x
    i < (table gs).length ∧ ((table gs)[i]?.map fun w => w.value.toNat) = some x.val := by
  have hm : x ∈ pool gs := mem_pool.mpr ⟨_, hg, hx⟩
  have hit := table_at (gs := gs) (List.getElem?_idxOf hm)
  refine ⟨by rw [table_length]; exact List.idxOf_lt_length_of_mem hm, ?_⟩
  rw [hit]
  simp only [Option.map_some, entry, frWord_toNat (p := r) (by decide)]

theorem small_constant {x : FrR} (hx : pooled x = false) : x.val < 2^24 := by
  simpa [pooled] using hx

#assert_axioms constant_slot [propext, Classical.choice, Quot.sound] native []
#assert_axioms small_constant [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Direct
