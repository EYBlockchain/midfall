import Midfall.Ir.Blocks.Transcript.Absorb
import Midfall.Ir.Blocks.Transcript.Plan
import Midfall.Ir.Blocks.Transcript.Reads
import Midfall.Ir.Blocks.Transcript.Segment

/-!
# Midfall.Ir.Blocks.Transcript: the transcript family

## Purpose
The transcript family of builders (SPEC §6), from the banner "Transcript: VK digest + instances +
proof" to the proof parser's closing checks, in four modules that this one gathers, so that its
users import one name. Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `Midfall.Ir.Blocks.Transcript.Reads`: the G1 read loop (`g1LoopPC`, erased `g1LoopP`) and its
  advice instance (`advLoopPC`), the single G1 read (`g1ReadPC`), the scalar loop (`frLoopPC`),
  the squeeze call site (`sqCallPC`), the `x3` mask (`x3MaskPC`).
* `Midfall.Ir.Blocks.Transcript.Absorb`: the banner and digest (`headPC`), the identity
  (`idAbsorbPC`), the instance block (`instBlockPC`, erased `instBlockP`), the preamble of the
  proof reads (`proofCursorPC`), the closing checks (`closePC`).
* `Midfall.Ir.Blocks.Transcript.Plan`: the plan record `TranscriptPlan`.
* `Midfall.Ir.Blocks.Transcript.Segment`: the segment `transcriptPC`.

## Main statements
None here (see the four modules: `g1LoopPC_toACode`, `advLoopPC_toACode`, `sqCallPC_toACode`,
`instBlockPC_toACode`).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §9 ("Text"), §6; template
`proofs/solidity-verifier/templates/partials/verifier/TranscriptProofParser.yul`; deployed
contract lines 899–1232.
-/
