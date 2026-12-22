import Midfall.Proofs.Algebra.Stages.TranscriptVQueries
import Midfall.Proofs.Planned

/-!
# Midfall.Proofs.Algebra.Stages.TranscriptVKey: the key facts, from the planner's checks

## Purpose
If the planner accepts an input, the facts `TraceKey` hold of the typed key. The comparison of the
transcript with the Reference (group V1 of docs/STAGES.md) needs them. Layer: algebra (SPEC §10),
part 2.

## Main definitions
None.

## Main statements
* `traceKey_mapG`: no fact looks at a commitment.
* `traceKey_of`: **the key facts**.

## Proof strategy
The checks of the planner (`checked_of_plan`, `Midfall/Proofs/Planned.lean`) are the facts, for the
raw key; `traceKey_mapG` carries them to the typed one.

## Assumptions
None.

## Not covered
The code of the contract (`Stages/Transcript/`).

## References
`Midfall/Gen/Plan/Protocol.lean` (`checkInput`, `checkCounts`);
Rust `proofs/src/plonk/circuit.rs:2443-2512`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Gen (Plan ProtocolPlan QuotientSizes)

/-! ### The key facts -/

/-- **No field of `TraceKey` looks at a commitment**: the facts of a key whose commitments were
    changed are those of the key. -/
theorem traceKey_mapG {q : ℕ} [Fact (Nat.Prime q)] {G G' : Type} {vk : VerifyingKey (Fr q) G}
    {f : G → G'} {F : Features} {P : ProtocolPlan} (h : TraceKey (vk.mapG f) F P) :
    TraceKey vk F P := by
  have hs : (vk.mapG f).permutation.commitments.size = vk.permutation.commitments.size :=
    Array.size_map ..
  have hq : Schedule.queryShape (vk.mapG f) F = Schedule.queryShape vk F := by
    unfold Schedule.queryShape
    rw [hs]
    rfl
  have hP : ProtocolPlan.ofKey (vk.mapG f) F = ProtocolPlan.ofKey vk F := by
    unfold ProtocolPlan.ofKey
    rw [hq]
    rfl
  exact
    { plan := h.plan.trans hP
      committed := h.committed
      columns := h.columns
      rotations := h.rotations
      instances := h.instances
      rows := h.rows
      adviceSize := h.adviceSize
      challengeSize := h.challengeSize
      challenges := h.challenges
      degree := h.degree
      chunks := h.chunks
      selectors := h.selectors
      counts := ⟨h.counts.1, hs ▸ h.counts.2.1, h.counts.2.2⟩
      evals := h.evals }

/-- **The key facts, for the typed key.** If the planner accepts an input whose raw key is the typed
    key `vk` with every commitment encoded, the facts of `TraceKey` hold of `vk`. -/
theorem traceKey_of {G₁ : Type} {I : GenInput} {q : QuotientSizes} {p : Plan}
    {vk : VerifyingKey (Fr r) G₁} {f : G₁ → Bytes} (hp : Plan.of I q = .ok p)
    (hvk : I.vk = vk.mapG f) : TraceKey vk (Features.of I.render) p.protocol := by
  have h := checked_of_plan hp
  have k := h.key
  refine traceKey_mapG (f := f) (hvk ▸ ?_)
  exact
    { plan := h.protocol
      committed := rfl
      columns := h.columns
      rotations := fun e he => h.instances e (Array.mem_toList_iff.mp he)
      instances := fun e he => h.columns ▸ k.instanceQueries e (Array.mem_toList_iff.mp he)
      rows := k.rows
      adviceSize := k.advicePhases
      challengeSize := k.challengePhases
      challenges := fun e he => h.challenges e (Array.mem_toList_iff.mp he)
      degree := degree_ge h.degree
      chunks := h.chunks
      selectors := k.selectors
      counts := h.counts
      evals := h.protocol ▸ evals_nodup h.sets h.counts.2.1 (blinding_le _) }

end Midfall.Proofs.Algebra.Stages
