import Harness

/-!
# LagrangePieces: the batch inversion and the Lagrange block

## Purpose
The pieces of the deployed contract at lines 427–525 (`batch_invert`, with the comment on the curve
helpers before it) and 1233–1313 (the Lagrange block and the test after it): printed from the
builders, compared, and checked.

## Main definitions
* `nightfallLagrange`: the plan of the deployed contract.
* `lagrangePieces`, `lagrangeChecks`: the comparisons and the check runs of this part.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Harness`.

## References
`test/nightfall/README.md`; `Midfall.Ir.Blocks.BatchInvert`, `Midfall.Ir.Blocks.Lagrange`.
-/
set_option autoImplicit false

namespace Midfall.Nightfall
open Midfall.Ir Midfall.Gen

/-- **The deployed contract's plan.** V l.n is line n of the verifier. The number of negative
    rotations is read off the loop bound at V l.1279 (`0x0140 = 32 · 10`). -/
def nightfallLagrange (d : Deployed) : LagrangePlan where
  k := d.word 2                  -- header word 2; printed at V l.1238
  numInstances := d.word 1       -- header word 1; `0x0260 = 32 · 19` at V l.1291
  numNegLagranges := 10          -- V l.1279
  vkMptr := vkMptr               -- V l.71
  challengeMptr := challengeMptr -- V l.88
  thetaMptr := 0x69a0            -- V l.94
  instanceCptr := 0x1ee4         -- V l.59
  batchInvMptr := selMptr        -- V l.160

/-- The helper table of this part: `batch_invert`; its entry is the same for every call site
    (`batchInvertPF_sig`). -/
def lagrangeFns : Fns := [(batchInvertPF ⟨0, "data", 0, "inv", 0, 0⟩).sig]

/-- A call of `batch_invert` on `n` words of `data` followed by the test of `success`, for the runs
    on small numbers of inputs. The first input is `X_N_MPTR`, word 26 of `data`. -/
def smallBatch (n : Nat) (b : BatchAt) : List PCode :=
  [.call false ["success"] "batch_invert"
     [pv "success", ph 0x6ce0, ph (0x6ce0 + 32 * n), ph selMptr, pv "r"] (batchInvertI b),
   requireSuccess]

/-- The comparisons of this part. -/
def lagrangePieces (d : Deployed) : Except String (List Piece) :=
  let P := nightfallLagrange d
  return [
    piece "batch_invert" 427 525 12 (batchInvertPF (P.batchAt 0)).toCst,
    piece "Lagrange block" 1233 1313 12 (toCstL (lagrangePC P 0))]

/-- The check runs of this part: the section; the calls on 0 to 3 inputs, which take the paths the
    deployed call does not; and three controls. -/
def lagrangeChecks (d : Deployed) : Except String (List CheckRun) :=
  let P := nightfallLagrange d
  let run (tag : String) (code : List PCode) (accept : Bool) : CheckRun :=
    { tag, fns := lagrangeFns, start := segStart, code, accept }
  return [
    run "Lagrange block" (lagrangePC P 0) true,
    run "Lagrange block without public inputs" (lagrangePC { P with numInstances := 0 } 0) true] ++
    (List.range 4).map (fun n =>
      run s!"batch_invert on {n} input(s)" (smallBatch n ⟨n, "data", 26, "inv", 0, 0⟩) true) ++ [
    run "batch_invert on 3 inputs, annotated for 4"
      (smallBatch 3 ⟨4, "data", 26, "inv", 0, 0⟩) false,
    run "batch_invert, scratch annotated one word off"
      (smallBatch 3 ⟨3, "data", 26, "inv", 1, 0⟩) false,
    -- the key's address one word off: the read of `omega` is not at its annotated slot
    run "Lagrange block with VK_MPTR one word off"
      (lagrangePC { P with vkMptr := P.vkMptr + 32 } 0) false]

end Midfall.Nightfall
