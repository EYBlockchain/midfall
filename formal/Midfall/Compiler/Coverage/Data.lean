import Midfall.Compiler.Coverage.WriteResult
import Midfall.Compiler.Coverage.TranscriptSize

/-! Raw and finalized data table coverage for the input profile. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances

variable {vk : Key} {n i : Nat}

variable {b : Nat} {cs : Array Nat}

theorem Initial.data (h : Initial vk n b cs)
    (key : Halo2VerifyingKey) (memory : VerifierMemoryLayout) :
    Data.new (schedule vk b cs).metadata key memory =
      .ok (Allocation.result (schedule vk b cs) key memory) :=
  Allocation.data_exact (Allocation.fresh_queries h) key memory 0

theorem Initial.data_at (h : Initial vk n b cs)
    (key : Halo2VerifyingKey) (memory : VerifierMemoryLayout) (k : Nat) :
    Data.new ((schedule vk b cs).metadata.setNumPointSets k) key memory =
      .ok (Allocation.result (schedule vk b cs) key memory) :=
  Allocation.data_exact (Allocation.fresh_queries h) key memory k

theorem Initial.commitments (h : Initial vk n b cs) :
    (schedule vk b cs).commitments.length ≤ 1000 := by
  have ha := h.dimensions.advice
  have ht := h.dimensions.trash
  have hl := h.length.trans_le h.dimensions.lookups
  have hz := h.key.sets (cs := cs) (b := b)
  have hd := h.dimensions.degree
  have hh : cs.toList.sum ≤ cs.size * 33 := by
    simpa using List.sum_le_length_nsmul cs.toList 33 h.bound
  rw [Streams.length_commitments]
  simp only [schedule,Array.length_toList] at hz ⊢
  omega

theorem Initial.evals (h : Initial vk n b cs) : (schedule vk b cs).evals.length < 2000 := by
  have he := h.fits.traces
  rw [Streams.length_pcs] at he
  omega

theorem Initial.top_bound (h : Initial vk n b cs) (hk : i ≤ 2000) :
    WirePlan.top (schedule vk b cs) n i ≤ 32 * n + 274000 := by
  apply WirePlan.top_bound
  · exact h.dimensions.advice
  · exact le_of_lt h.evals
  · exact h.commitments
  · change vk.csDegree - 1 ≤ 8
    have := h.dimensions.degree
    omega
  · exact hk
  · exact h.key.selectors.trans h.dimensions.fixed


#assert_axioms Initial.data [propext, Classical.choice, Quot.sound] native []
#assert_axioms Initial.data_at [propext, Classical.choice, Quot.sound] native []
#assert_axioms Initial.commitments [propext, Classical.choice, Quot.sound] native []
#assert_axioms Initial.evals [propext, Classical.choice, Quot.sound] native []
#assert_axioms Initial.top_bound [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
