import Midfall.Proofs.Algebra.Stages.Entry.Key
import Midfall.Proofs.Algebra.Stages.Entry.Checks
import Midfall.Proofs.Algebra.Stages.Lagrange.Section

/-!
# Midfall.Proofs.Algebra.Stages.Lagrange.Refines: the Lagrange section of a planned key

## Purpose
For a key that the planner accepts, the Lagrange section of the contract computes `lagrangeT`.
Layer: algebra (SPEC §10), part 1, the result of group W3 of docs/STAGES.md.

## Main definitions
None.

## Main statements
* `lagrange_refines`: **the section computes `lagrangeT`**, for a planned key.

## Proof strategy
`lagrange_section` proves the section for a correct domain; `domain_of_plan` says that the planner
accepts no other.

## Assumptions
`HonestPrecompiles` (one call of `0x05`).

## Not covered
That the section keeps what the sections before it have left: `chainFrames`
(`Stages/Glue/ChainFrames.lean`). That `lagrangeT` is what the Reference computes:
`lagrange_none`, `lagrange_values` (`Stages/Entry/Lagrange.lean`).

## References
`Midfall/Ir/Blocks/Lagrange.lean`, docs/STAGES.md §2.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open YulSemantics.EVM (U256 ExecEnv wordFrom)
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec
open Midfall.Ir Midfall.Proofs.Algebra
open Midfall.Gen (Plan QuotientSizes QuotientCode ThetaSlot)

/-- **The Lagrange block computes `lagrangeT`.**

    In words: let the planner accept the key, whose typed form is `vk`. Let the public inputs be in
    the calldata, the three words of the domain in the region `vk`, and the challenge `x` at
    `X_MPTR` (`LagrIn`). If `x^n ≠ 1` the section ends normally, with the flags and the same
    variables, and leaves the six values of `lagrangeT` (`RepLagr`). If `x^n = 1` it is rejected: an
    input of the inversion is 0 and the test of `success` stops the run. It writes the table and the
    scratch of the inversion only (`lagrangeW`).

    `x = 0` is no special case: `0^n = 0`, the denominators are `-ω^i`, and every value is `n⁻¹`.
    This is the only section where exclusion A2 matters, and it enters in the comparison with the
    Reference (`lagrange_none`), not here.

    What it needs of the plan, and where from: `l ≥ 2`, `ω^(2^k) = 1`, `ω · ω⁻¹ = 1`
    (`domain_of_plan`: `PlanError.blindingFactors`, `.domain`). **It does not need that the table
    fits** (`LagrFits`): the block reads its inputs before it writes, except `x`, which is below the
    table. A long table is harmful to the *other* sections:
    `lagrange_reaches_qEvalCptr` (`Stages/Transcript/Frames.lean`).

    `hb` is `calldata_bound`; `ha` is `lagrange_bound`.
    Honest precompile used: `0x05` once (`batchInvert_sem`). Helper: `batch_invert`
    (`batchInvert_table`).

    Proved from `lagrange_section` and `domain_of_plan`. Test: EarlyStage, `lagrangeChecks`: the
    code against `lagrangeT` at 8 values of `x`, with the slots written, on every recorded
    circuit. -/
theorem lagrange_refines {C : Ctx} {env : ExecEnv} {Pc : Precompiles}
    {product : Midfall.Yul.PairingProduct}
    (hP : HonestPrecompiles Pc product) {I : GenInput} {z : QuotientSizes} {p : Plan}
    (hp : Plan.of I z = .ok p) {G : Type} {vk : VerifyingKey (Fr r) G} {f : G → Bytes}
    (hvk : I.vk = vk.mapG f) (s : ℕ)
    (hF : C.F.lookup "batch_invert" = some (PFn.sig (batchInvertPF (p.lagrange.batchAt 0))).2)
    (hb : p.layout.instanceCptr + 32 * p.ni < 2 ^ 256)
    (ha : p.lagrange.xN + 32 * (p.lagrange.den + 1) < 2 ^ 256) :
    RefinesIn (lagrangeW p) (LagrIn env p vk) (RepLagr p) (fun a => lagrangeT p vk a.1 a.2)
      (semL C env (.ordinary Pc) (toACodeL (lagrangePC p.lagrange s))) := by
  obtain ⟨-, hω, hi, bf, -, hbf, hbf1⟩ := domain_of_plan hp hvk
  exact lagrange_section hP (by omega) hω hi s hF hb ha

end Midfall.Proofs.Algebra.Stages
