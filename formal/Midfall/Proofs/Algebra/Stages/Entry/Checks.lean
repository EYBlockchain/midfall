import Midfall.Proofs.Algebra.Stages.EarlyCode
import Midfall.Proofs.Algebra.Stages.Garbage
import Midfall.Proofs.Domain
import Midfall.Proofs.Planned

/-!
# Midfall.Proofs.Algebra.Stages.Entry.Checks: what an accepted key satisfies

## Purpose
The planner refuses a key that does not fit together. This file turns "the planner accepts the
input" (`Plan.of I z = .ok p`) into the facts that the algebra theorem uses: about the domain of the
key, the permutation's queries, the size of the Lagrange table and the accumulator. Layer: algebra
(SPEC §10); docs/STAGES.md §5 lists all facts about the plan.

## Main definitions
None.

## Main statements
* `domain_of_plan`: **the domain facts of a planned key**.
* `weight_of_plan`: **the key's barycentric weight is `1 / 2^k`**: the hypothesis `hw` of
  `lagrange_values`.
* `permQueried_of_plan`: **every column of the permutation has its query**, for the typed key: the
  field `queried` of the quotient's statements (`QPlanned`).
* `lagrFits_of_plan`: **the Lagrange table ends below `Q_EVAL_CPTR_MPTR`** (`LagrFits`).

## Proof strategy
The facts are read off the raw key `I.vk` (`checked_of_plan`, `Midfall/Proofs/Planned.lean`) and
carried to the typed key: `VerifyingKey.mapG` changes only commitments, and no fact looks at one.

## Assumptions
None.

## Not covered
The checks themselves: `Checked` (`Midfall/Proofs/Planned.lean`). That the accumulator of a
generated contract has no scalar for a fixed base: `Generated.tail` (`Stages/Glue/OfGen.lean`).

## References
`Midfall/Gen/Plan/Protocol.lean` (`checkInput`, `checkCounts`), `Midfall/Gen/Plan/Opening.lean`
(`openingSets`), `Midfall/Gen/Plan/Build.lean`; docs/PLAN.md §3, decision 37.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (Plan QuotientSizes)

variable {I : GenInput} {z : QuotientSizes} {p : Plan}

/-! ### The facts, for the typed key -/

/-- **The domain facts of a planned key.**

    In words: if the planner accepts the key, then the domain has `2^k` rows for the plan's `k`,
    `ω^(2^k) = 1`, `ω · ω⁻¹ = 1`, the blinding factors can be computed, and the number of rows after
    the last usable one is one more than the number of blinding factors, which is at least 1. -/
theorem domain_of_plan {G : Type} {vk : VerifyingKey (Fr r) G} {f : G → Bytes}
    (hp : Plan.of I z = .ok p) (hvk : I.vk = vk.mapG f) :
    vk.n = 2 ^ p.lagrange.k ∧ vk.domain.omega ^ 2 ^ p.lagrange.k = 1 ∧
      vk.domain.omega * vk.domain.omegaInv = 1 ∧
      ∃ bf, vk.cs.blindingFactors = .ok bf ∧ p.lagrange.numNegLagranges = bf + 1 ∧ 1 ≤ bf := by
  have h := checked_of_plan hp
  have hk : p.lagrange.k = vk.domain.k := by
    show p.protocol.k = _
    rw [h.protocol, hvk]; rfl
  obtain ⟨⟨-, h1, -⟩, h2, -⟩ := domainOk_facts h.domain
  obtain ⟨b, hb⟩ := h.blinding
  have hn := h.key.rows
  rw [hvk] at h1 h2 hb hn
  rw [hk]
  refine ⟨hn, h1, h2, b, hb, ?_, by have := (blinding_bounds hb).1; omega⟩
  show p.protocol.rotationLast = _
  rw [h.protocol, hvk]
  show Schedule.blinding (vk.mapG f) + 1 = _
  unfold Schedule.blinding
  rw [hb]

/-- **The key's barycentric weight is `1 / 2^k`**, for the plan's `k`. The Rust verifier multiplies
    by the weight of the key, the contract by `1 / 2^k`; the planner refuses a key where the two
    differ. This is the hypothesis `hw` of `lagrange_values`. -/
theorem weight_of_plan {G : Type} {vk : VerifyingKey (Fr r) G} {f : G → Bytes}
    (hp : Plan.of I z = .ok p) (hvk : I.vk = vk.mapG f) :
    vk.domain.barycentricWeight = ((2 ^ p.lagrange.k : ℕ) : Fr r)⁻¹ := by
  have h := checked_of_plan hp
  have hk : p.lagrange.k = vk.domain.k := by
    show p.protocol.k = _
    rw [h.protocol, hvk]; rfl
  obtain ⟨-, -, h3⟩ := domainOk_facts h.domain
  rw [hvk] at h3
  rw [hk]; exact h3

/-- **Every column of the permutation argument is queried in the current row**, for the typed key:
    the field `queried` of `QPlanned`, with which the statements about the quotient begin. -/
theorem permQueried_of_plan {G : Type} {vk : VerifyingKey (Fr r) G} {f : G → Bytes}
    (hp : Plan.of I z = .ok p) (hvk : I.vk = vk.mapG f) : Midfall.Gen.permQueried vk.cs = true := by
  have h := (checked_of_plan hp).permutation
  rw [hvk] at h
  exact h

/-- **The table of the Lagrange block fits**: it ends below the slot `Q_EVAL_CPTR_MPTR`, so it lies
    over no value of the transcript that is read later. -/
theorem lagrFits_of_plan (hp : Plan.of I z = .ok p) : LagrFits p := by
  have h := checked_of_plan hp
  have ht := h.table
  have hl : p.lagrange.numNegLagranges = Schedule.blinding I.vk + 1 := by
    show p.protocol.rotationLast = _
    rw [h.protocol]; rfl
  have hn : p.lagrange.numInstances = I.ni := by
    show p.input.config.numInstances = _
    rw [h.input]; rfl
  have hd : p.lagrange.den + 1 = Midfall.Gen.lagrangeWords I.vk I.ni := by
    unfold Midfall.Ir.LagrangePlan.den Midfall.Gen.lagrangeWords
    rw [hl, hn]
    split <;> omega
  have hr : Midfall.Gen.lagrangeRoom = 175 := rfl
  have h1 : p.lagrange.xN = p.layout.thetaMptr + 32 * 26 := rfl
  have h2 : p.layout.window .qEvalCptr = p.layout.thetaMptr + 32 * 201 := rfl
  have h3 : p.layout.challengeMptr ≤ p.layout.thetaMptr := Nat.le_add_right _ _
  have h4 : p.lagrange.challengeMptr = p.layout.challengeMptr := rfl
  unfold LagrFits Midfall.Ir.LagrangePlan.tab datIx Midfall.Ir.dataIx
  rw [h1, h2, h4]
  omega

end Midfall.Proofs.Algebra.Stages
