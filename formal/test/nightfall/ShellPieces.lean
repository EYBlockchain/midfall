import Harness

/-!
# ShellPieces: the Solidity text around the main block, and the key contract

## Purpose
Prints the deployed verifier outside its main assembly block (lines 1–312: licence, documentation,
constants, probe, constructor, the head of `verifyProof`; and lines 3493–3495) and the whole key
contract, compares both with the files, and checks the two small assembly blocks: the argument guard
and the constructor's probe.

The builders take the circuit's sizes and compute every address. The sizes are below, each with the
line of the contract it is read from, always a line OUTSIDE the text that is compared, so that the
comparison tests the computation. The same builders are compared with the outputs for other circuits
by `ShellCorpus`.

## Main definitions
* `shellLayout`: the sizes. `shellPlan`, `shellKey`: the records of the two contracts.
* `shellFacts`: what must agree besides the text: the map of `Harness`, the key's hash and header.
* `shellPieces`, `shellChecks`: the comparisons and the check runs of this part.

## Main statements
None (a test).

## Proof strategy
Not applicable.

## Assumptions
See `Harness`. Two sizes cannot be read from the contract and are set to 0, because no printed
address depends on them: `quotientStackWords`, as long as it is at most 339 (the room between the
stack's base and `TRACE_U256_MPTR`); `qComTraceTerms`, which is always smaller than `finalMsmTerms`
(`kzg/mod.rs:668-703`).

## References
`test/nightfall/README.md`; `Midfall.Gen.Shell`, `Midfall.Gen.KeyContract`,
`Midfall.Ir.Blocks.Shell`.
-/
set_option autoImplicit false

namespace Midfall.Nightfall
open Midfall.Ir Midfall.Gen

/-! ### The records -/

/-- **The sizes of the deployed circuit**; V l.n is line n of the verifier. -/
def shellLayout (d : Deployed) : LayoutPlan where
  mode := .pin
  userAdvices := [15]               -- V l.996: one phase, 0x0780 = 15 · 128
  userChallenges := 0               -- V l.1004–1006: nothing is squeezed before `theta`
  lookupHelpers := [1, 1]           -- V l.1053, 1069: two lookups, 0x80 = 1 · 128 each
  numPermutationZs := 6             -- V l.1035: 0x0300 = 6 · 128
  numTrashcans := 1                 -- V l.1094: 0x80 = 1 · 128
  numQuotients := 4                 -- V l.1117: 0x0200 = 4 · 128
  numSimpleSelectors := 10          -- V l.1443: 0x0140 = 10 · 32, the buckets zeroed
  numEvals := 102                   -- V l.1142: 0x0cc0 = 102 · 32
  numPointSets := 5                 -- V l.1197: 0xa0 = 5 · 32
  numInstances := 19                -- V l.951
  rotationLast := 10                -- V l.2808–2820: the oldest rotated point, `x · omega^-10`
  payloadWords := d.pay.size / 32   -- the key contract
  quotientStateWords := 51          -- V l.1583: the stack starts 51 words after 0xa320 (V l.1439)
  quotientStackWords := 0           -- not in the contract; see the module docstring
  qEvalSourceWords := 43            -- V l.2841: 43 commitments, one evaluation each
  qComTraceTerms := 0               -- not in the contract; see the module docstring
  finalMsmTerms := 78               -- V l.3376: 0x30c0 = 78 · 160
  accMsmTerms := 1                  -- V l.748: 0xa0 = 1 · 160

/-- **The verifier's record.** Its name and its key's hash can only be read where they are printed
    (V l.36 and V l.46, the only copies); `shellFacts` compares the hash with that of the key
    contract. The certificate hash is word 11 of the key's payload. -/
def shellPlan (d : Deployed) : ShellPlan where
  name := "Halo2VerifierFee12345B8"
  layout := shellLayout d
  pins :=
    { vkCodehash := some 0x98837efbcb6b372f0ad6438d4e79e34690ac1df7d6b3df9f7c6ebf41ac8fda76
      certHash := d.word VkSlot.certHash.word }

/-- **The key's record**: the words from the key contract, the sizes of its sections from the
    verifier. -/
def shellKey (d : Deployed) : Except String KeyPlan :=
  KeyPlan.of "Halo2VerifyingKeyFee12345B8" ((List.range (d.pay.size / 32)).map d.word).toArray
    ((0x4140 - 0x2b00) / 32)        -- V l.1431, 1434: from the constants to the program
    ((0x11cf + 31) / 32)            -- V l.1581: the program's bytes, in whole words
    ((0x6020 - 0x5320) / 128 + 1)   -- V l.3238, 3258: the first and last fixed commitments used
    ((0x6920 - 0x60a0) / 128 + 1)   -- V l.3260, 3294: the same for the permutation

/-- **What must agree besides the text**; an error names the first disagreement.
    * The addresses computed here are those `Harness` reads from the contract, which the other parts
      use for their regions.
    * The hash the verifier pins is that of the key contract's code.
    * The key's header has the number of public inputs of the record. -/
def shellFacts (d : Deployed) : Except String Unit := do
  let p := shellLayout d
  let m := nightfallMap
  for (what, here, there) in
      [("TRANSCRIPT_MPTR", p.low, m.low), ("VK_MPTR", p.vkMptr, m.vk),
       ("the frame of scalar_inv", p.vkMptr - 256, m.frame),
       ("CHALLENGE_MPTR", p.challengeMptr, m.dataBase),
       ("SELECTOR_ACC_MPTR", p.selectorAccMptr, m.sel),
       ("the interpreter's state", p.quotientTmp, m.numer),
       ("the interpreter's stack", p.quotientTmp + 32 * p.quotientStateWords, m.stack),
       ("TRACE_U256_MPTR", p.traceMptr, m.top),
       ("the number of public inputs", p.numInstances, d.word VkSlot.numInstances.word)] do
    unless here = there do throw s!"{what}: computed {here}, but the contract has {there}"
  let hash := (keccak256 (ByteArray.mk (← shellKey d).runtime.toArray)).toNat
  unless (shellPlan d).ok do throw "a value of the verifier's record does not fit its hole"
  unless (shellPlan d).pins.vkCodehash = some hash do
    throw s!"the verifier does not pin the key contract's hash {hexPadded 64 hash}"

/-! ### The comparisons and the checks -/

/-- The comparisons of this part. -/
def shellPieces (d : Deployed) : Except String (List Piece) := do
  shellFacts d
  let key ← shellKey d
  -- the whole contract with an empty main block; `head` counts its lines before that block
  let all := solLines (shellLines (shellPlan d) [])
  let head := (solLines (shellHead (shellPlan d))).length + 1 + (linesL 12 (mainIntro (shellLayout d).low)).length
  return [⟨"contract head, constants, probe, constructor, verifyProof head", 1, 312,
             "\n".intercalate (all.take head), false⟩,
          ⟨"contract end", 3493, 3495, "\n".intercalate (all.drop head), false⟩,
          ⟨"key contract", 1, d.keyLines.size, solText (keyLines key), true⟩]

/-- The state both small blocks start in: no variable in scope (each is the whole body of an
    assembly block), and no generated word meaningful. -/
def shellStart : SState :=
  { ns := [], K := [], D := DSet.all.kill nightfallMap.low nightfallMap.top, clean := true,
    flags := [] }

/-- **The check runs of this part**: the guard and the probe are accepted. Two controls must be
    rejected: the probe without the loop that zeroes the long input, whose words the multiplication
    would then read unwritten; and the probe with one term more than the memory map has room for. -/
def shellChecks (d : Deployed) : Except String (List CheckRun) := do
  let p := shellLayout d
  let room := (p.traceMptr - p.selectorAccMptr) / msmPairBytes
  return [{ tag := "argument guard (lines 300-302)", fns := [], start := shellStart,
            code := abiGuardPC p.numInstanceCptr },
          { tag := "constructor probe (lines 200-247)", fns := [], start := shellStart,
            code := probePC p.probe 0 },
          { tag := "probe, the long input not zeroed", fns := [], start := shellStart,
            code := (probePC p.probe 0).eraseIdx 8, accept := false },
          { tag := s!"probe, {room + 1} terms", fns := [], start := shellStart,
            code := probePC { p.probe with msmTerms := room + 1 } 0, accept := false }]

end Midfall.Nightfall
