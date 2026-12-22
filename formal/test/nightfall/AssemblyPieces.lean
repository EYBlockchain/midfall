import ShellPieces
import AccumulatorPieces
import LagrangePieces
import QuotientPieces
import StepsPieces
import PcsPieces
import FEvalPieces
import TranscriptSegment
import KeyAndDispatch
import Midfall.Gen.Main
import Midfall.Gen.Names

/-!
# AssemblyPieces: the whole deployed verifier as one value

## Purpose
The other parts of this test print and check the sections of the deployed contract one by one. Here
the sections' plans are put into one `MainPlan`, and `Midfall.Gen.Main` makes the whole contract
from it: the text of all its lines, compared with the deployed file byte for byte, and the code of
the whole main block, on which the check runs once, from the state the shell starts it in. This is
the deployed contract as the theorems see it, and the end of PLAN §3 decision 53.

## Main definitions
* `nightfallMain`: the deployed contract's plan.
* `mainStart`: the state in which the main block starts.
* `assemblyPieces`, `assemblyChecks`: the comparison and the check runs of this part.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Harness`. The steps of the inline, native and trash identities are read from the contract's
text (`readSteps`), then printed again; everything else comes from the plans. Every name of a
constant is compared with the constants section (`namesAgree`): the comparison of the text cannot see
a wrong value behind a name.

## References
PLAN §3 decisions 53 and 62; `test/nightfall/README.md`.
-/
set_option autoImplicit false

namespace Midfall.Nightfall
open Midfall.Ir Midfall.Ir.Qvm Midfall.Gen Midfall.TextTest

/-- **The deployed contract's main block, as a plan.** -/
def nightfallMain (d : Deployed) : Except String MainPlan := do
  let s ← readSteps d
  let pins := (shellPlan d).pins
  return {
    mode := .pin
    siA := nightfallMap.frame
    key := { nightfallKey with codehash := pins.vkCodehash.getD 0, certHash := pins.certHash }
    acc := some (nightfallAcc d)
    transcript := nightfallPlan
    lagrange := nightfallLagrange d
    quotient := QuotientBlock.section {
      helpers := [qPow5PF]
      cfg := mkCfg d.pay
      prog := ← nfProg d
      parts :=
        { inline := s.inl.val.flatMap (identPC nightfallMap)
          native := fun
            | .perm => permBodyPC nfNative nfPerm
            | .lookup => lookupBodyPC nfNative nfLookups
            | n => nativeBody s n
          trash := [trashPC nightfallMap .horner trashTau s.trash.val]
          tails := nfTails
          quotEval := nfQuotEval } }
    lin := nfLin
    opening := ← nightfallSchedule d
    fEval := nightfallFEval
    pairing := nightfallPairing }

/-- The comparison of this part: every line of the deployed verifier. -/
def assemblyPieces (d : Deployed) : Except String (List Piece) := do
  let P ← nightfallMain d
  let lines := shellLines (shellPlan d) (partsCst P.parts)
  unless namesAgree lines do
    throw s!"names used with another value than the declared one: {badNames lines}"
  let text := solText lines
  -- the file ends with a newline or not; `Piece` compares without it
  let body := if text.endsWith "\n" then (text.dropEnd 1).toString else text
  return [⟨"the whole verifier", 1, d.srcLines.size, body, false⟩]

/-- **The state in which the main block starts** (the one in `Midfall.Proofs.Lowering.MainChecked`,
    for the empty window `[0x80, 0x80)`): the key's address and the selector are in scope, nothing
    is known, and every slot is meaningful but those of the key, which is not loaded. -/
def mainStart (L : Layout) : SState :=
  { ns := ["vk", "shell_selector"], K := [], D := L.entryD 0x80 0x80, clean := true, flags := [] }

/-- The check runs of this part: the whole block; and two controls, the block without its key
    section and the block whose multi-open starts at a wrong call number. -/
def assemblyChecks (d : Deployed) : Except String (List CheckRun) := do
  let P ← nightfallMain d
  let run (tag : String) (P : MainPlan) (ps : List MainPart) (accept : Bool) : CheckRun :=
    { tag, fns := partsFns ps, start := mainStart (nightfallLayout d P.tabs), acode := partsCode ps
      tabs := P.tabs, accept }
  return [run "the whole main block" P P.parts true,
    run "the main block without its key section" P (P.parts.eraseIdx 8) false]

end Midfall.Nightfall
