import Midfall.Proofs.Algebra.Stages.QuotientEval
import Midfall.Proofs.Algebra.Stages.TranscriptVEvals

/-!
# Midfall.Proofs.Algebra.Stages.Quotient.PermSizes: the plan of the permutation

## Purpose
The code of the permutation's body is made from the numbers and addresses of a plan (`PermPlan`),
and the typed identities from a list of values (`PermArg`). This file reads the plan off the planner
and compares the sizes. Layer: algebra (SPEC §10).

## Main definitions
None.

## Main statements
* `QCommon.perm_eq`: **the plan of the permutation, field by field**: which address is the word of
  what.
* `permArg_z`: the values of product number `s`, by name.
* `permSizes`: **the sizes of the plan are those of the argument.**
* `frDelta_nat`: the generator's `δ`, a number, is the field's `δ`.

## Proof strategy
The planner's function `permPlan` is a sequence of three tests and a record; its success gives the
tests' equations. The two length tests compare the words with the columns and with the sets.

## Assumptions
None.

## Not covered
The words at the addresses: `PermTables.lean`.

## References
`Midfall/Gen/Plan/Quotient/Plans.lean:76` (`permPlan`); `Midfall/Gen/Plan/Blocks.lean:368-375`
(`sigmaPtrs`, `productPtrs`). Rust: `src/lowering/protocol/mod.rs:333-339`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir (Store Slot)
open Midfall.Ir.Qvm (EvalWord PermPlan LookupPlan QTrash)
open Midfall.Gen (Plan ProtocolPlan)
open Midfall.Gen.Quotient hiding frDelta
open Midfall.Proofs.Algebra Midfall.Proofs.Quotient

/-- **The generator's `δ` is the field's**: the number that the planner computes by squaring is the
    canonical representative of `frDelta`. Used by `permSizes`. -/
theorem frDelta_nat : Midfall.Gen.Quotient.frDelta = (frDelta : Fr r).val := by decide +kernel

section
variable {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {pp : PermPlan}
  {ls : List LookupPlan} {ts : List QTrash}

/-- **The permutation's plan, read off the key.**

    In words: when the planner succeeded, the evaluation of every column has a word (`vals`, in the
    order of the columns; none for a simple selector); a set has `deg - 2` columns, and this is not
    0; the plan of the proof has one permutation evaluation for each column, and as many products as
    sets are needed for the columns; and the plan `pp` has these numbers, with the addresses
    that the plan `p` gives to the evaluations.

    What it does not say: which values the words have.

    Used by `permSizes`, `perm_ok`, and for the words by `permTables_sem`. -/
theorem QCommon.perm_eq (S : QCommon p vk pp ls ts) :
    ∃ vals, vk.cs.permutation.columns.toList.mapM (fun c =>
        liftQ (evalWord vk.cs p.qLayout (colKind c) c.index 0)) = .ok vals ∧
      vk.csDegree - 2 ≠ 0 ∧ p.protocol.permColumns = vk.cs.permutation.columns.size ∧
      p.protocol.permSets =
        (vk.cs.permutation.columns.size + (vk.csDegree - 2) - 1) / (vk.csDegree - 2) ∧
      pp = { vals, chunk := vk.csDegree - 2, delta := Midfall.Gen.Quotient.frDelta
             sigmas := p.sigmaPtrs.map .at
             zs := p.productPtrs.map fun z => (.at z.1, .at z.2.1, z.2.2.map .at) } := by
  have h := S.perm
  obtain ⟨vals, h1, h⟩ := bind_ok h
  simp only [bind, Except.bind] at h
  split at h
  · cases h
  next h2 =>
  split at h
  · cases h
  next h3 =>
  split at h
  · cases h
  next h4 =>
  refine ⟨vals, h1, h2, ?_, ?_, (Except.ok.inj h).symm⟩
  · simpa [Plan.qWords, Plan.sigmaPtrs] using h3
  · simpa [Plan.qWords, Plan.productPtrs] using h4

end

section
variable {G : Type} {p : Plan} {vk : VerifyingKey (Fr r) G} {pp : PermPlan}
  {ls : List LookupPlan} {ts : List QTrash}
  {rd : Reads (Fr r) G} {lg : Lagr (Fr r)}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- The permutation argument on these values. -/
local notation "permA" => permArgOf vals vk.cs vk.csDegree frDelta

/-- **The values of product number `s`**, by name: at `x`, at `ωx`, and, except for the last
    product, at `ω^last x`. Used by `permSizes` and `permTables_sem`. -/
theorem permArg_z {s : Nat} (hs : s < p.protocol.permSets) :
    (permA).zs.getD s (0, 0, none) = (rd.evalNamed p.protocol (.permProduct 0 s) 0,
      rd.evalNamed p.protocol (.permProduct 0 s) 1,
      if s + 1 < p.protocol.permSets then some (rd.evalNamed p.protocol (.permProduct 0 s)
        (-(p.protocol.rotationLast : Int))) else none) := by
  simp [permArgOf, idInOf, permEvalsOf, List.getD_eq_getElem?_getD, hs]

/-- **The permutation's plan has the sizes of the argument.**

    In words: every field of `PermSizes`. The plan of the body and the typed argument have as many
    columns, permutation evaluations and products; a set has the same number of columns, at least
    one; there are as many sets as the columns need; `δ` is the same; and every product but the last
    has a value at `ω^last x`.

    Used by every proof on the permutation, and by `counts_eq`. -/
theorem permSizes (S : QCommon p vk pp ls ts) :
    PermSizes pp permA := by
  obtain ⟨vs, h1, h2, h3, h4, h5⟩ := S.perm_eq
  have hl : vk.cs.permutation.columns.size = vs.length := by
    simpa using (mapM_ok h1).length_eq
  have hm : pp.m = p.protocol.permSets := by simp [h5, PermPlan.m, Plan.productPtrs]
  have hn : pp.n = vs.length := by rw [h5]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun s hs => ?_⟩
  · simp [permArgOf, hn, hl]
  · simp [permArgOf, idInOf, hn, h3, hl]
  · simp [permArgOf, idInOf, hm]
  · rw [h5]; rfl
  · rw [h5]; exact Nat.pos_of_ne_zero h2
  · rw [hm, h4, hn, ← hl, h5]
  · rw [h5]; exact frDelta_nat
  · rw [hm] at hs ⊢
    rw [permArg_z hs]
    by_cases h : s + 1 < p.protocol.permSets <;> simp [h]

end

end Midfall.Proofs.Algebra.Stages
