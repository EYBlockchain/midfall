import Midfall.Ir.PCode

/-!
# Midfall.Ir.Blocks.Comments.Shell: the comments printed in the two small assembly blocks

## Purpose
The comment lines that `Midfall.Ir.Blocks.Shell` prints in the layout guard and in the probe
(`require_eip2537_precompiles`), kept here as data so that the builders read as code; and the
comment the main assembly block starts with, which `Midfall.Gen.mainIntro` prints. Each
definition is the list of lines printed before one statement; its docstring says which statement
and where it is in the deployed contract. They are `abbrev`s, so that `simp` sees through them in
the proofs about the printed text, as it did when the lines were written in the builders. Layer 2
(`Ir`) of SPEC §5.3.

## Main definitions
* `layoutGuard`: before the layout guard of the `raised` layout.
* `probeScratch`, `probeMcopy`, `probeZero`, `probeG1Add`, `probeMsmScratch`, `probeMsmCall`,
  `probePairing`: before the steps of the probe.
* `mainIntro`: the first lines of the main assembly block (`Midfall.Gen.mainIntro`).

## Main statements
None (data only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
Template `proofs/solidity-verifier/templates/partials/verifier/PrecompileSmoke.sol:4-53`. The line
numbers are those of the deployed `Halo2VerifierFee12345B8.sol` (deployed lines 199–248).
-/
set_option autoImplicit false

namespace Midfall.Ir.Comments.Shell

/-! ### The layout guard -/

/-- Before the layout guard (`Midfall.Ir.layoutGuardPC`). Only the `raised` layout prints it, so
    it is not in the deployed contract. -/
abbrev layoutGuard : List Trivia :=
  [c' "solc keeps variables that do not fit on the stack in memory below",
   c' "the free-memory pointer. Stop if they could reach the generated",
   c' "scratch, which starts at TRANSCRIPT_MPTR."]

/-! ### The probe -/

/-- Before `let scratch`, the probe's first statement (deployed line 200). -/
abbrev probeScratch : List Trivia :=
  [c' "Scratch is reused for every runtime-prerequisite probe."]

/-- Before the store that `MCOPY` copies (deployed lines 202–205). -/
abbrev probeMcopy : List Trivia :=
  [.blank,
   c' "MCOPY must be available because the verifier uses it for",
   c' "proof-time point/scratch staging. Execute the opcode here so a",
   c' "non-Cancun fork fails during deployment instead of later proofs."]

/-- Before the loop that zeroes the low inputs (deployed lines 209–211). -/
abbrev probeZero : List Trivia :=
  [.blank,
   c' "Start the EIP-2537 probes with the identity encoding for G1/G2:",
   c' "all-zero padded words."]

/-- Before the call of `G1ADD` (precompile `0x0b`; deployed lines 215–218). -/
abbrev probeG1Add : List Trivia :=
  [.blank,
   c' "G1ADD(identity, identity) -> identity, 128-byte return.",
   c' "This catches chains where the precompile is missing or returns a",
   c' "non-standard success shape."]

/-- Before `let msm_scratch`, the longest multiplication's input (deployed lines 224–228). -/
abbrev probeMsmScratch : List Trivia :=
  [.blank,
   c' "Worst-case generated G1MSM with all identity/zero terms ->",
   c' "identity, 128-byte return. This exercises the largest MSM input",
   c' "length rendered by this verifier instead of only a one-pair",
   c' "smoke call."]

/-- Before the call of `G1MSM` (precompile `0x0c`; deployed lines 233–234). -/
abbrev probeMsmCall : List Trivia :=
  [c' "The production verifier uses G1MSM both for commitments and as",
   c' "the subgroup validator for absorbed proof points."]

/-- Before the call of the pairing check (precompile `0x0f`; deployed lines 240–244). -/
abbrev probePairing : List Trivia :=
  [.blank,
   c' "PAIRING_CHECK([(identity_g1, identity_g2), (identity_g1, identity_g2)])",
   c' "-> true, 32-byte return. This matches the runtime two-pair KZG",
   c' "pairing input size and catches absent pairing precompiles,",
   c' "short return data, and obviously incompatible semantics."]

/-- The comment the main assembly block starts with, as texts (`Halo2Verifier.sol:96-99`; deployed
    lines 309–312). `low` is the address where generated scratch starts, as printed. -/
abbrev mainIntro (low : String) : List String :=
  ["This block owns the call-frame memory and remains terminal.",
   "Generated scratch starts at TRANSCRIPT_MPTR (" ++ low ++ "), preserving",
   "Solidity's reserved scratch, free-memory-pointer, and zero-slot",
   "words. See docs/MEMORY_LAYOUT.md."]

end Midfall.Ir.Comments.Shell
