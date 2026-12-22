import Midfall.Proofs.Algebra.Stages.OpeningRel
import Midfall.Proofs.Planned

/-!
# Midfall.Proofs.Algebra.Stages.Opening.Sources: the entry gives what the schedule reads

## Purpose
The entry of the opening section says where the values are by position (the evaluations of the
proof) and by name (the commitments). The code computes addresses. This file shows that they are the
same words, so every later sub-block can be stated with the addresses of the code. Layer: algebra
(SPEC §10), part 1, group W6 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `slot_key`, `slot_data`: the region and the word of an address, below and from `CHALLENGE_MPTR`
  on.
* `fixedCom_lt`, `permCom_lt`: the commitments of the key are in its payload.
* `challenge_le_coms`: those of the proof are after it.
* `repOpenIn_sources`: **every evaluation and every commitment is where the schedule reads it.**

## Proof strategy
The addresses of `LayoutPlan` are sums of the sizes of the parts before them, so the comparisons are
linear arithmetic. Then a case for each kind of commitment.

## Assumptions
`OpenShape`: every opened evaluation and commitment is one that the plan lists.

## Not covered
That a plan has this shape: `openShape_of_plan` (`Stages/OpeningRef/Shape.lean`).

## References
`Midfall/Gen/Plan/ProofLayout.lean` (`comRef`, `evalRef`); Rust
`proofs/solidity-verifier/src/lowering/encoding/mod.rs:362-520`.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Ir (Store Slot)
open Midfall.Gen (Plan ProtocolPlan ThetaSlot VkSlot comRef evalRef g1Bytes)
open Midfall.Gen.LayoutPlan (quotientLimbBase trashcanBase lookupZBase lookupHelperBase permZBase
  lookupMBase)

/-! ### Where an address is -/

/-- **An address below `CHALLENGE_MPTR` is a word of the key**: the schedule's `slot` is then the
    index that `RepOpenKey` counts with. -/
theorem slot_key {p : Plan} {a : ℕ} (h : a < p.layout.challengeMptr) :
    p.opening.slot a = ("vk", vkIx p a) := by
  have h' : a < p.opening.challengeMptr := h
  rw [Midfall.Ir.OpeningSchedule.slot, ite_eq_left h']
  rfl

/-- **An address from `CHALLENGE_MPTR` on is a word of `data`**, at the index that `RepReads` counts
    with. -/
theorem slot_data {p : Plan} {a : ℕ} (h : p.layout.challengeMptr ≤ a) :
    p.opening.slot a = ("data", datIx p a) := by
  have h' : ¬ a < p.opening.challengeMptr := Nat.not_lt.mpr h
  rw [Midfall.Ir.OpeningSchedule.slot, ite_eq_right h']
  rfl

/-- The commitments of the key are inside its payload. -/
theorem fixedCom_lt {p : Plan} {c : ℕ} (h : c < p.protocol.fixedColumns) :
    p.fixedCom c < p.layout.challengeMptr := by
  change p.layout.challengeMptr - g1Bytes * p.protocol.permColumns -
    g1Bytes * p.protocol.fixedColumns + g1Bytes * c < p.layout.challengeMptr
  have hw : 4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns ≤ p.layout.payloadWords :=
    show _ ≤ _ + _ + _ + 4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns by omega
  have hc : p.layout.challengeMptr = p.layout.vkMptr + 32 * p.layout.payloadWords := rfl
  simp only [g1Bytes]
  omega

/-- The commitments of the permutation's columns are its last words. -/
theorem permCom_lt {p : Plan} {i : ℕ} (h : i < p.protocol.permColumns) :
    p.layout.permCommsBase p.protocol.permColumns + g1Bytes * i < p.layout.challengeMptr := by
  change p.layout.challengeMptr - g1Bytes * p.protocol.permColumns + g1Bytes * i <
    p.layout.challengeMptr
  have hw : 4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns ≤ p.layout.payloadWords :=
    show _ ≤ _ + _ + _ + 4 * p.protocol.fixedColumns + 4 * p.protocol.permColumns by omega
  have hc : p.layout.challengeMptr = p.layout.vkMptr + 32 * p.layout.payloadWords := rfl
  simp only [g1Bytes]
  omega

/-- **The commitments of the proof are after the payload**: every kind starts after the evaluations
    (`LayoutPlan.commsBase`), which start after the challenges. -/
theorem challenge_le_coms (p : Plan) :
    p.layout.challengeMptr ≤ p.layout.commsBase ∧ p.layout.commsBase ≤ p.layout.lookupMBase ∧
    p.layout.commsBase ≤ p.layout.permZBase ∧ p.layout.commsBase ≤ p.layout.lookupHelperBase ∧
    p.layout.commsBase ≤ p.layout.lookupZBase ∧ p.layout.commsBase ≤ p.layout.trashcanBase ∧
    p.layout.commsBase ≤ p.layout.quotientLimbBase := by
  have h : p.layout.challengeMptr ≤ p.layout.commsBase :=
    show _ ≤ p.layout.challengeMptr + _ + _ + _ by omega
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [quotientLimbBase, trashcanBase, lookupZBase, lookupHelperBase, permZBase,
      lookupMBase] <;> omega

/-! ### The theorem -/

section
variable {G : Type} [Group G] [PrimeOrderWith G r] [Module (ZMod r) (Additive G)]
  {g1 : G1Codec G}

/-- **The entry gives every evaluation and every commitment at its scheduled place.**

    Reading: `RepReads` says where the proof's values are by position (evaluations) and by name
    (commitments), `RepOpenKey` where the key's are; the schedule computes addresses with `evalRef`,
    `comRef` and `slot`. They are the same words: the evaluation of a polynomial at a rotation is at
    the position of that pair in the reading order, and the linearized polynomial's is at
    `QUOTIENT_EVAL_MPTR`; a commitment below `CHALLENGE_MPTR` is a word of `vk`, any other a word of
    `data`.

    Used by `opening_refines`. -/
theorem repOpenIn_sources {env : ExecEnv} {p : Plan} (hs : OpenShape p)
    {vk : VerifyingKey (Fr r) G} {g : G} {a : OpenArg G} {σ : Store}
    (h : RepOpenIn g1 env p vk g a σ) : EvalsAt p a.1 a.2.1 σ ∧ ComsAt g1 p vk a σ := by
  obtain ⟨b₀, b₁, b₂, b₃, b₄, b₅, b₆⟩ := challenge_le_coms p
  refine ⟨fun S hS c hc rot hrot => ?_, fun S hS s hsc ad had => ?_, fun j hj => ?_,
    fun c hc => ?_, h.reads.fCom⟩
  · cases c with
    | none => exact h.quotEval
    | some s =>
        exact h.reads.evals _ (List.idxOf_lt_length_iff.mpr (hs.evals S hS s hc rot hrot))
  · have hcs := hs.coms S hS s hsc
    cases s
    case fixed c =>
      cases had
      rw [show _ + _ = p.fixedCom c from rfl, slot_key (fixedCom_lt hcs)]
      exact h.key.fixed c hcs
    case sigma i =>
      cases had
      rw [show p.addresses.permCommsBase _ = p.layout.permCommsBase _ from rfl,
        slot_key (permCom_lt hcs)]
      exact h.key.perm i hcs
    case instance_ => cases had
    case anon => cases had
    all_goals
      cases had
      rw [slot_data (Nat.le_trans (Nat.le_trans b₀
        (by first | exact Nat.le_refl _ | assumption)) (Nat.le_add_right _ _))]
      exact h.reads.coms _ hcs _ rfl
  · have hl : p.layout.challengeMptr ≤ p.opening.limbMptr + 128 * j :=
      Nat.le_trans (Nat.le_trans b₀ b₆) (Nat.le_add_right _ _)
    rw [slot_data hl]
    exact h.reads.limbs j hj
  · rw [slot_key (fixedCom_lt (hs.selectors c hc))]
    exact h.key.fixed c (hs.selectors c hc)
end

end Midfall.Proofs.Algebra.Stages
