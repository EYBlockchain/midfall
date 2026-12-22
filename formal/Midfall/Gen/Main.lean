import Midfall.Gen.Quotient
import Midfall.Gen.Shell
import Midfall.Ir.Blocks.VkLoad
import Midfall.Ir.Blocks.Final
import Midfall.Ir.Blocks.Transcript
import Midfall.Ir.Blocks.Accumulator
import Midfall.Ir.Blocks.Lagrange
import Midfall.Ir.Blocks.Linearization
import Midfall.Ir.Blocks.Pairing
import Midfall.Ir.Blocks.Opening.Segment
import Midfall.Ir.Blocks.Opening.FEval
import Midfall.Ir.Blocks.Quotient.Steps
import Midfall.Ir.Blocks.Quotient.Tail

/-!
# Midfall.Gen.Main: the main assembly block, put together

## Purpose
The verifier's main assembly block is a sequence of helper functions and of sections, each with its
own builder. This file puts them in the template's order, once. From that one list come the printed
text, the annotated code that the check runs on and the theorems speak of, and the table of the
helpers the code calls. Layer 3 (`Gen`) of SPEC §5.3.

## Main definitions
* `MainPart`: a part of the block: blank lines, helpers, or code.
* `partsCst`, `partsCode`, `partsFns`: the printed tree, the code and the helper table of a list of
  parts.
* `QuotientSection`: what the quotient's own planner gives to the block.
* `MainPlan`: what the block is generated from: one plan per section.
* `MainPlan.parts`: the block.
* `MainPlan.tabs`: the fixed tables its code stages.

## Main statements
None here. `Midfall.Proofs.Text.Main` proves that, for every list of parts, the printed tree is the
helpers of the table and the erasure of the code.

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
The variants of the block that are outside version 1 (`docs/PLAN.md` §1): the key embedded in the
contract, the quotient in another contract, trace logs, gas checkpoints.

## References
`proofs/solidity-verifier/templates/contracts/Halo2Verifier.sol:91-125`, and the files it includes
from `templates/partials/verifier/`. Deployed lines 313–3492.
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall.Ir Midfall.Ir.Qvm

/-! ### Parts -/

/-- **A part of a main block.** -/
inductive MainPart where
  /-- Blank lines and comments. -/
  | gap (t : List Trivia)
  /-- Helper functions, after the comment `t`. With `glue := some s` the comment `// s` continues
      the last line (a template file whose last newline is dropped). -/
  | fns (t : List Trivia) (fs : List PFn) (glue : Option String)
  /-- Statements. -/
  | code (c : List PCode)

namespace MainPart

/-- The printed tree of a part. -/
def cst : MainPart → List Cst
  | gap t => t.map .trivia
  | fns t fs none => t.map .trivia ++ fs.flatMap PFn.toCst
  | fns t fs (some s) => postLast 12 s (t.map .trivia ++ fs.flatMap PFn.toCst)
  | code c => toCstL c

/-- The code of a part: none for helpers. -/
def acode : MainPart → List ACode
  | code c => toACodeL c
  | _ => []

/-- The helpers a part defines. -/
def table : MainPart → Fns
  | fns _ fs _ => fs.map PFn.sig
  | _ => []

end MainPart

/-- **The printed tree of a list of parts.** -/
def partsCst (ps : List MainPart) : List Cst := ps.flatMap MainPart.cst

/-- **The code of a list of parts**: what the check runs on. -/
def partsCode (ps : List MainPart) : List ACode := ps.flatMap MainPart.acode

/-- **The helper table of a list of parts**, in the order of the definitions. -/
def partsFns (ps : List MainPart) : Fns := ps.flatMap MainPart.table

/-! ### The block -/

/-- **The quotient's part of the main block.** The generator has two planners for it, one for the
    interpreter and one for the direct quotient (ADR 0009); this is what the rest of the generator
    knows of either: functions, the block that calls them, and how both are printed. -/
structure QuotientSection where
  /-- Groups of functions after the first helpers and before all code, each after its comment. The
      direct quotient's functions are here, because they have a parameter `r`, and Yul does not
      allow that where the variable `r` of the block is visible. -/
  early : List (List Trivia × List PFn) := []
  /-- The lines after these groups, before the first statement `let r := …`: an include tag whose
      template prints nothing, if there are no groups. -/
  afterEarly : List Trivia := emptyInclude
  /-- The comment before `helpers`. -/
  intro : List Trivia
  /-- Functions right before the block: the interpreter's helpers. -/
  helpers : List PFn := []
  /-- The comment that continues the last line of `helpers`. -/
  glue : Option String := none
  /-- The block that computes `QUOTIENT_EVAL_MPTR` and the selector buckets. -/
  code : PCode
  /-- Named constants for the contract. -/
  consts : List SolConst := []

/-- All functions of the quotient's part, in the order of the text. -/
def QuotientSection.fns (Q : QuotientSection) : List PFn := Q.early.flatMap (·.2) ++ Q.helpers

/-- **What the main block is generated from**: the plan of each section. The plans repeat a few
    addresses (`VK_MPTR`, `CHALLENGE_MPTR`, …); the planner computes each address once. -/
structure MainPlan where
  /-- Which of the two layouts: the raised one starts with a guard (`guardPC`). -/
  mode : Spec.LayoutMode
  /-- The address of `scalar_inv`'s frame (`scalar_inv_scratch_mptr`, `memory.rs:437`). -/
  siA : Nat
  /-- The key's check and load, and the checks on the shape of the calldata. -/
  key : VkLoadPlan
  /-- The public accumulator, if there is one. -/
  acc : Option AccPlan
  /-- The transcript. -/
  transcript : TranscriptPlan
  /-- The Lagrange evaluations and the instance evaluation. -/
  lagrange : LagrangePlan
  /-- The quotient. -/
  quotient : QuotientSection
  /-- The linearization. -/
  lin : LinPlan
  /-- The multi-open section. -/
  opening : OpeningSchedule
  /-- The evaluation of `f` in it. -/
  fEval : FEvalPlan
  /-- The final pairing. -/
  pairing : PairingPlan

namespace MainPlan

variable (P : MainPlan)

/-! ### Call numbers

The precompile calls are numbered in the order in which the block makes them. Each section says
how many it has: the accumulator's check 2, the Lagrange section 2, the evaluation of `f` one per
point set, the rest of the multi-open 5
(`Midfall.Ir.sitesL` counts them; the check of the block fails when one is wrong). -/

/-- The number of the Lagrange section's first precompile call. -/
def lagrangeSite : Nat := if P.acc.isSome then 2 else 0
/-- The number of the multi-open's first precompile call. -/
def openingSite : Nat := P.lagrangeSite + 2
/-- The number of the final pairing's first precompile call. -/
def pairingSite : Nat := P.openingSite + P.fEval.sets.length + 5

/-- **The helpers printed before the code** (`AssemblyHelpers.yul`, `AccumulatorHelpers.yul`). The
    numbers and annotations of a helper's body are those of one call; the table keeps only what is
    printed, which is the same for every call. -/
def helperParts : List MainPart :=
  [.fns [] [scalarInvPF P.siA 0, transcriptInitPF P.transcript.transcriptMptr, commonWordPF 0,
     g1PF 0] none,
   .gap [.blank],
   .fns [] [squeezePF P.transcript.transcriptMptr 0 "data" 0] none,
   .gap [.blank],
   .fns [] ([batchInvertPF (P.lagrange.batchAt 0), ecPairingPF P.pairing 0 0 0] ++
     accHelpersPF P.acc) none]

/-- **The accumulator's early check**, when there is an accumulator (`VkLoading.yul:117-131`). -/
def accPart : List PCode :=
  match P.acc with
  | some A => accPrecheckPC (accValidateI A 0)
  | none => []

/-- **The main block** (`Halo2Verifier.sol:91-125`): in the raised layout the guard, which is not
    in the Rust template; the helpers; then the sections in the order of execution. -/
def parts : List MainPart :=
  .code (guardPC P.mode) :: P.helperParts ++
  P.quotient.early.map (fun g => .fns g.1 g.2 none) ++
  [.code (rAndSuccessPC P.quotient.afterEarly),
   .gap keyGap,
   .code (vkLoadPC P.key :: P.accPart),
   .gap [.blank],
   .code (transcriptPC P.transcript),
   .code (lagrangePC P.lagrange P.lagrangeSite),
   .fns P.quotient.intro P.quotient.helpers P.quotient.glue,
   .code [P.quotient.code],
   .code [linearizationPC P.lin],
   .gap [.blank],
   .code [P.opening.openingPC P.openingSite P.fEval.sets.length
     (fEvalBodyPC P.fEval P.openingSite)],
   .code (finalPairingPC P.pairing P.acc.isSome P.pairingSite),
   .gap returnGap,
   .code (finalPC P.pairing.lowMptr)]

/-- **The fixed tables the block stages** (`Midfall.Ir.Layout.tabs`): the addresses of the opened
    evaluations, one table for each large point set. -/
def tabs : List (RegionName × List Nat) := P.opening.tabs

end MainPlan

end Midfall.Gen
