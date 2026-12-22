import Midfall.Gen.KeyContract
import Midfall.Gen.Plan.Blocks
import Midfall.Reference.Exec.Native

/-!
# Midfall.Gen.Plan.Key: the key contract's payload

## Purpose
The words of the key contract, from the verifying key and the quotient's program, and the hash of
the contract's code, which the verifier checks. Layer 3 (`Gen`) of SPEC §5.3.

## Main definitions
* `wordsOf`: a string of bytes as 256-bit words.
* `QuotientCode`: what the quotient's planner puts in the payload.
* `Plan.headerWords`: the 32 words of the header. `Plan.keyWords`: the whole payload.
* `Plan.keyPlan`: the record that the key contract is printed from.
* `codehashOf`: the hash that the verifier pins.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None. That a commitment has 128 bytes and an SRS point 256 is a check of the planner (`keyChecks`).

## Not covered
Nothing.

## References
`proofs/solidity-verifier/src/lowering/vk.rs` at the pin `33281c58`: 36-160 (header and
commitments), 266-300 (the quotient's words); `src/lowering/render/models.rs:347-352` (the code);
`src/lowering/artifacts.rs:100-103` (its hash). SPEC §6.
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall.Halo2 Midfall.Spec Midfall.Assumptions

/-- Word `i` of a string of bytes, the first byte the highest; bytes after the end are 0. -/
def wordAt (bs : Bytes) (i : Nat) : Nat :=
  (List.range 32).foldl (fun a j => 256 * a + (bs.data.getD (32 * i + j) 0).toNat) 0

/-- **A string of bytes as words**, filled up with zeros at the end. -/
def wordsOf (bs : Bytes) : List Nat := (List.range ((bs.size + 31) / 32)).map (wordAt bs)

/-- **What the quotient's planner puts in the key's payload.** -/
structure QuotientCode where
  /-- The constants, in the order of the program's table. -/
  consts : List Nat
  /-- The program. -/
  program : Bytes
  /-- The hash of the certificate (`quotient_certificate_hash_for_plan`); 0 without a program. -/
  certHash : Nat
  /-- For each constant the comment lines before it and the comment after it (`KeyPlan.constNotes`).
      -/
  notes : List (List String × String) := []

namespace Plan

variable (p : Plan)

/-- **The header of the payload** (`vk.rs:36-139`), in the order of `VkSlot.word`. -/
def headerWords (certHash : Nat) : List Nat :=
  let vk := p.input.vk
  let acc := fun (f : AccumulatorEncoding → Nat) => (p.input.config.accumulator.map f).getD 0
  [ vk.transcriptRepr.val, p.ni, vk.domain.k,
    (((2 ^ vk.domain.k : Nat) : Fr r)⁻¹).val, vk.domain.omega.val, vk.domain.omegaInv.val,
    (powVartime vk.domain.omegaInv p.protocol.rotationLast).val,
    acc fun _ => 1, acc (·.offset), acc (·.numLimbs), acc (·.numLimbBits), certHash ] ++
  g1GeneratorWords ++ wordsOf p.input.srs.g2 ++ wordsOf (g2NegEip p.input.srs.sG2)

/-- **The payload**: the header, the quotient's constants and its program, the fixed and the
    permutation commitments. -/
def keyWords (c : QuotientCode) : List Nat :=
  p.headerWords c.certHash ++ c.consts ++ wordsOf c.program ++
  p.input.vk.fixedCommitments.toList.flatMap wordsOf ++
  p.input.vk.permutation.commitments.toList.flatMap wordsOf

/-- **The key contract**, or an error when the quotient's part has not the sizes of the plan, or
    when the sections do not fill the payload (`KeyPlan.of`). The name in the Rust template is
    `Halo2VerifyingKey`. -/
def keyPlan (c : QuotientCode) (name : String := "Halo2VerifyingKey") : Except String KeyPlan := do
  let q := p.quotient
  if c.consts.length ≠ q.consts ∨ c.program.size ≠ q.len then
    throw "the quotient's program has not the sizes that the memory map was made for"
  KeyPlan.of name (p.keyWords c).toArray q.consts q.programWords
    p.protocol.fixedColumns p.protocol.permColumns c.notes

end Plan

/-- **The hash of the key contract's code** (`expected_vk_codehash`, `artifacts.rs:100-103`), for
    the hash function `H` of the contract and of the transcript (`Midfall.Generator`); it is
    `Midfall.keccak256`. -/
def codehashOf (H : Hash) (K : KeyPlan) : Nat := (H ⟨K.runtime.toArray⟩).toNat

end Midfall.Gen
