import Midfall.Proofs.Algebra.Stages.Entry.Key
import Midfall.Proofs.Algebra.Stages.Accumulator.Section
import Midfall.Proofs.Algebra.Stages.Entry.Calldata
import Midfall.Proofs.Algebra.Stages.Lagrange.Refines

/-!
# Midfall.Proofs.Algebra.Stages.Accumulator.Refines: the accumulator section of a planned key

## Purpose
For a key that the planner accepts, the accumulator's section computes `accT`. Layer: algebra
(SPEC §10), part 1, the result of group W1 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `acc_refines`: **the section computes `accT`**, with and without an accumulator.

## Proof strategy
With an accumulator, `acc_sem`. Without one the code is empty and `accT` is `some none`.

## Assumptions
`HonestPrecompiles`, `Eip2537.Holds`, `G1CodecLaws`, as hypotheses.

## Not covered
That `accT` is what the Reference computes: `accT_some`, `accT_check`
(`Stages/Entry/Accumulator.lean`). That the section keeps the relation of the entry: `chainFrames`
(`Stages/Glue/ChainFrames.lean`).

## References
`Stages/EarlyRel.lean` (`accW`, `RepAcc`), docs/STAGES.md §2.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Gen (Plan QuotientSizes QuotientCode)

section Msm
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  {g1 : G1Codec G₁} {c₂ : G2Enc G₂} {Pc : Precompiles} {product : Midfall.Yul.PairingProduct}

/-- **The accumulator's section computes `accT`**, with and without an accumulator.

    In words: with an accumulator it is `acc_sem` (`Section.lean`): the section ends normally with
    the two points of `accT`, or it is rejected when `accT` has no value. Without an accumulator
    there is no code and the value is `some none`. The variables are unchanged. The input relation
    does not look at the store. -/
theorem acc_refines {I : GenInput} {z : QuotientSizes} {p : Plan} (hp : Plan.of I z = .ok p)
    (ht : p.accTail = 0) (hP : HonestPrecompiles Pc product)
    (hH : Eip2537.Holds g1 c₂ product) (hc : G1CodecLaws g1) (C : Ctx) (env : ExecEnv)
    (hcd : p.layout.instanceCptr + 32 * p.ni < 2 ^ 256) (hF : AccHelpers C p)
    (vk : VerifyingKey (Fr r) G₁) :
    RefinesIn (accW p) (fun inst _ => InstCd env p inst) (RepAcc g1 p) (accT g1 P.g₁ p vk)
      (semL C env (.ordinary Pc) (accC p)) := by
  cases hA : p.acc with
  | some A => exact acc_sem hp hA ht hP hH hc C env hcd hF vk
  | none =>
      intro inst V σ hV hi
      have h : p.input.config.accumulator = none := by
        have : p.input.config.accumulator.map _ = none := hA
        exact Option.map_eq_none_iff.mp this
      have hT : accT g1 P.g₁ p vk inst = some none := by unfold accT; rw [h]
      have hC : accC p = [] := by unfold accC; rw [hA]; rfl
      rw [hT, hC]
      exact ⟨V, σ, rfl, ⟨rfl, trivial⟩, fun _ _ => rfl⟩

end Msm

end Midfall.Proofs.Algebra.Stages
