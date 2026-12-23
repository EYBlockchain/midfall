import Midfall.Proofs.Algebra.Stages.Entry.Calldata
import Midfall.Proofs.Algebra.Stages.Entry.Key
import Midfall.Proofs.Algebra.Stages.Entry.Kinds
import Midfall.Proofs.Algebra.Stages.Entry.Run

/-!
# Midfall.Proofs.Algebra.Stages.Entry.Main: the entry of the contract

## Purpose
The generated contract starts with the selector, the pointer to free memory, the load of the key
contract, and the tests on the header of the calldata. This file puts together what the other files
of this folder prove about these steps: on the calldata of an encoded proof the run of the whole
contract is the run of its sections, from a state in which the region `vk` holds the typed key.
Layer: algebra (SPEC §10), part 1, the result of group WE of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `entry`: **the entry fact**, `EntryFact`, the hypothesis `hentry` of
  `goodPath_of_sections`.

## Proof strategy
Five facts, each from its own file: the head of the calldata is the one the contract tests
(`calldata_head`); the contract's own plan of messages is the Reference's schedule
(`planKinds_eq_schedule`); the run passes the tests and loads the key (`entry_run`); the loaded
words are the payload's (`Assembled.key`); and these are the words of the typed key
(`repKey_of_payload`).

## Assumptions
The hypotheses of the statement: the contract is assembled from an accepted input and linked to its
key contract, the raw input is the encoding of the typed key, and the codec of `G₁` has its laws.

## Not covered
Calldata that is not an encoding: the second half of `entry_run`, and `garbage`
(`Stages/Garbage/Accepted.lean`).

## References
`Midfall/Proofs/Algebra/Stages/Glue/ChainGood.lean` (`goodPath_of_sections`); SPEC §10.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Gen (Plan QuotientSizes QuotientCode QuotientSection)

section
variable {H : Halo2.Hash} {I : GenInput} {z : QuotientSizes} {p : Plan} {c : QuotientCode}
  {Q : QuotientSection} {codehash : ℕ} {A : Artifacts}
  {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv r G₁ G₂ Gₜ} {c₂ : G2Enc G₂} {vk : VerifyingKey (Fr r) G₁}
  {params : ParamsVerifierKZG G₁ G₂}

/-- **The entry fact.**

    In words: take the generated contract, linked to its key contract, in a world whose raw key is
    the encoding of the typed one. Run it on the calldata of `ni` public inputs and messages of the
    scheduled kinds. Then the function is selected; and the run is the run of the sections from
    variables with the flags and a store in which the region `vk` holds the key.

    It is the hypothesis `EntryFact` of `goodPath_of_sections`. `fmp` is the free-memory pointer;
    for the raised layout it must not be above the layout's first address (`hfmp`), a hypothesis of
    `Statements.Algebra`. -/
theorem entry (hA : Assembled H I z p c Q codehash A) {W : ExecEnv} (hl : Linked A W)
    (hd : Decodes E c₂ I vk params) (hc : G1CodecLaws E.g1) (Pc : Precompiles) (fmp v : U256)
    (hfmp : I.render.layout = .raised → fmp.toNat ≤ I.layoutBase) (inst : Array (Fr r))
    (ms : List (Msg (Fr r) G₁)) (hn : inst.size = I.ni)
    (hk : ms.map Msg.slot = schedule vk (Features.of I.render)) :
    Shell.Selects (calldataOf E.g1 ms (inst.toList.map frWord)) ∧ ∃ V σ, Flags V ∧
      RepEntry E.g1 c₂ P.g₁ params p vk c (calldataOf E.g1 ms (inst.toList.map frWord))
        (inst, ms) σ ∧
      runOn A fmp W Pc H v (calldataOf E.g1 ms (inst.toList.map frWord)) =
        semL A.ctx (callEnv W H v (calldataOf E.g1 ms (inst.toList.map frWord))) (.ordinary Pc)
          (restC p Q) V σ := by
  have hn' : inst.size = p.ni := by
    rw [hn]; show I.config.numInstances = p.input.config.numInstances
    rw [(checked_of_plan hA.plan).input]
  have hk' : ms.map Msg.slot = planKinds p := hk.trans (planKinds_eq_schedule hA.plan hd.key).symm
  have hb := calldata_bound hA
  obtain ⟨hsel, hsh⟩ := calldata_head hc hb inst ms hn' hk'
  have hsz : (calldataOf E.g1 ms (inst.toList.map frWord)).size < 2 ^ 256 := by
    have := hsh.size
    rw [Array.length_toList] at this
    exact lt_of_eq_of_lt this hb
  refine ⟨hsel, entryV W, entryS A fmp p, ⟨rfl, rfl⟩, ⟨hn', hk', rfl, ?_⟩,
    (entry_run hA hl Pc fmp v _ hsz).1 hsh hfmp⟩
  obtain ⟨name, K, hK, hpl⟩ := hA.key
  refine repKey_of_payload hA.plan hd hK _ fun i hi => ?_
  show (if RegionName.vk = .vk ∧ 0 ≤ i ∧ i < 0 + p.layout.payloadWords then
    wordFrom A.payload (0 + 32 * (i - 0)) else _) = _
  rw [ite_eq_left ⟨rfl, Nat.zero_le _, by omega⟩, hpl, Nat.zero_add, Nat.sub_zero]

end

end Midfall.Proofs.Algebra.Stages
