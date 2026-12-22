import Midfall.Proofs.Coverage.Sections.QuotientPlan.DirectSizes
import Midfall.Proofs.Coverage.Sections.QuotientSize

/-!
# Midfall.Proofs.Coverage.Sections.QuotientPlan.DirectBounds: the direct quotient is small

## Purpose
The proof that memory ends below `2^32` needs a bound on each size of the quotient. This file gives
them for the direct quotient, from the condition `DirectOk` and the size of the key. Layer: coverage
(SPEC §3, §11).

## Main definitions
None.

## Main statements
* `program_m_le`: the number of identities, from the counts of the key.
* `direct_small`: **the sizes of a plan with the direct quotient.**

## Proof strategy
The number of identities is a count of the key. `DirectOk` bounds the table of constants and the
words of the vectors and tables, for the program at the addresses of the first plan; the program of
the final plan is the same (`program_resize`). The scratch of the permutation argument and of the
lookups has the bounds that the interpreter uses.

## Assumptions
None.

## Not covered
Nothing.

## References
`Midfall/Gen/Plan/Direct/Condition.lean` (`DirectOk`), `Midfall/Gen/Plan/Direct/Parts.lean`
(`directSizes`); PLAN §3, decision 107; ADR 0009.
-/
set_option autoImplicit false

namespace Midfall.Proofs.Coverage.QuotientPlan
open Midfall.Ir Midfall.Ir.Qvm Midfall.Halo2 Midfall.Gen Midfall.Gen.Direct Midfall.Gen.Quotient
open Midfall.Spec Midfall.Assumptions Midfall.Proofs Midfall.Proofs.Quotient

/-- **The gates of a program are the gate polynomials of the key**: there is one for each. -/
theorem program_gates_len {p : ℕ} {cs : ConstraintSystem (Fr p)} {L : QLayout} {deg : Nat}
    {P : DProgram (Fr p)} (h : program cs L deg = .ok P) :
    P.gates.length = (cs.gates.toList.map (·.polys.size)).sum := by
  obtain ⟨gs, hg, h⟩ := bind_ok h
  obtain ⟨n, -, h⟩ := bind_ok h
  rw [← Except.ok.inj h]
  obtain ⟨gg, hm, hg⟩ := bind_ok hg
  cases hg
  rw [List.length_map, List.length_flatten]
  have h2 : cs.gates.toList.map (·.polys.size) =
      cs.gates.toList.zipIdx.map fun g => g.1.polys.size := by
    conv_lhs => rw [← List.zipIdx_map_fst 0 cs.gates.toList, List.map_map]
    rfl
  rw [h2]
  congr 1
  have := mapM_ok hm
  generalize cs.gates.toList.zipIdx = gs' at this ⊢
  clear * - this
  induction this with
  | nil => rfl
  | cons h1 _ ih =>
      obtain ⟨t, -, h1⟩ := bind_ok h1
      rw [List.map_cons, List.map_cons, ih, mapM_len h1, List.length_zipIdx, Array.length_toList]

/-- **The number of identities** is at most twice the counts of the key, and one. -/
theorem program_m_le {p : ℕ} {cs : ConstraintSystem (Fr p)} {L : QLayout} {deg : Nat}
    {P : DProgram (Fr p)} (h : program cs L deg = .ok P) : P.m ≤ 2 * keyTerms cs + 1 := by
  have h1 := program_gates_len h
  obtain ⟨gs, -, h⟩ := bind_ok h
  obtain ⟨n, hn, h⟩ := bind_ok h
  have h2 := counts_le hn
  have h3 : P.counts = n := by rw [← Except.ok.inj h]
  simp only [DProgram.m, h1, h3, keyTerms]
  omega

/-- **The sizes of a plan with the direct quotient are small.** Reading guide:
    * `h`: `p` is the plan of the key before the quotient's sizes are known, and `resize p s` the
      final one; `hQ`: the condition on the direct quotient, at the addresses of `p`; `hd`: `d` are
      the planner's steps at the final addresses, and `s` are the sizes of their result.
    * Conclusion, in order: the table of constants, no program, a power for each identity, and the
      areas with the scratch. -/
theorem direct_small {I : GenInput} {p : Plan} (h : Checked I ⟨0, 0, 0, 0, 0⟩ p)
    (hQ : DirectOk I.vk.cs I.vk.csDegree p.qWords) {s : QuotientSizes} {d : DirectPlan}
    (hd : DirectOf (resize p s) d) :
    s.consts ≤ 2 ^ 16 ∧ s.len = 0 ∧ s.powers ≤ 2 * keyTerms I.vk.cs + 1 ∧
      s.stack ≤ 2 ^ 16 + (5 * keyTerms I.vk.cs + 3) := by
  obtain ⟨h1, h2, h3, -⟩ := directPlan_inv hd.plan
  have hi : (resize p s).input = I := h.input
  rw [hi] at h1 h2 h3
  have h1' := h1
  rw [program_resize h s] at h1'
  obtain ⟨r1, r2⟩ := hQ.room _ h1'
  have hs : s = directSizes ((resize p s).placed d) d.perm d.lookups := hd.sizes
  have h4 : ((resize p s).placed d).areaWords ≤ 2 ^ 16 := (areaWords_le _).trans r2
  have h5 := perm_scratch h2
  have h6 := lookup_scratch h3
  have h7 : scratchWords d.perm d.lookups ≤ 5 * keyTerms I.vk.cs + 3 := by
    unfold scratchWords
    split <;> split <;> omega
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [hs]
  · exact r1
  · rfl
  · exact program_m_le h1
  · exact Nat.add_le_add h4 h7

end Midfall.Proofs.Coverage.QuotientPlan
