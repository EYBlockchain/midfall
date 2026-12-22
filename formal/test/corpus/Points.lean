import Corpus
import Midfall.Spec.Externals

/-!
# Points: the points of a key are points of the curves

`Midfall.Witness.hypotheses_hold` (`Midfall/Proofs/Witness/Headline.lean`) says that the hypotheses of
the main theorem can hold together, for every input whose points are points (`RealPoints`). This
program computes that condition: `midfall-points <directory of a circuit>...`.

One part cannot be computed: that `sG2` is a multiple of `g2`. This is what a setup is, and nobody
knows the factor. The program tests that `sG2` is a point of the right order.

As a control, the last byte of the first commitment is changed, and must be refused. A circuit
whose options are outside version 1 is skipped, and says so.
-/

open Midfall Midfall.Yul Midfall.Corpus

/-- The condition `IsG1`, computed. -/
def g1Ok (b : Bytes) : Bool := b.size == g1Bytes && ((g1Of? b).map g1PointMsmValid).getD false

/-- The condition on `g2`, computed: a canonical point of order `r`, not infinity. -/
def g2Ok (b : Bytes) : Bool := b.size == g2Bytes && ((g2Of? b).map fun P =>
  g2PointValid P && P != ((0, 0), (0, 0)) && bytesEq (g2PointBytes P) b).getD false

/-- The last byte plus 1. -/
def damaged (b : Bytes) : Bytes := ⟨b.data.set! 127 (b.data[127]! + 1)⟩

def main (dirs : List String) : IO UInt32 := do
  let mut fails := 0
  let mut done := 0
  for d in dirs do
    match ← Case.read d with
    | .error e =>
      if (e.splitOn "outside the v1 profile").length > 1 then IO.println s!"{d}: skipped, {e}"
      else fails := fails + 1; IO.println s!"{d}: FAIL, not read: {e}"
    | .ok c =>
      let points := c.input.vk.fixedCommitments ++ c.input.vk.permutation.commitments
      let ok := points.all g1Ok && g2Ok c.input.srs.g2 && g2Ok c.input.srs.sG2
      let control := (points[0]?.map fun b => !g1Ok (damaged b)).getD false
      done := done + 1
      unless ok && control do fails := fails + 1
      IO.println s!"{c.name}: {points.size} commitments, {if ok then "all points" else "FAIL"}; \
        control {if control then "refused" else "FAIL"}"
  IO.println s!"{done} keys, {fails} failures"
  return if fails == 0 && done > 0 then 0 else 1
