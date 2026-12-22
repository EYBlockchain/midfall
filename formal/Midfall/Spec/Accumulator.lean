import Midfall.Spec.Input

/-!
# Midfall.Spec.Accumulator: which accumulator encodings the generator accepts

## Purpose
The conditions that the Rust generator puts on a configured accumulator before it plans anything
(`validate_for_num_instances`, `validate_for_vk`). They are a file of their own because both the
planner (`Midfall/Gen/Plan/Protocol.lean`, which tests them) and the supported class
(`Midfall/Spec/Supported.lean`, which has them as a condition) use them. Layer: the statements
(SPEC §3).

## Main definitions
* `accPayloadWords`: the number of public-input words of an accumulator's fixed payload.
* `AccSupported`: an accumulator encoding the generator accepts for a key and a count.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
Version 1 of the Lean generator accepts less: no word may follow the payload
(`Supported.accNoTail`).

## References
SPEC §2.3 (the accumulator table and "the limb shape is fixed"). Rust, at commit `33281c58`:
`proofs/solidity-verifier/src/api.rs:82-91` (supported limb shape and payload widths), `:166-239`
(`validate_for_num_instances`, `fixed_scalar_count`, `validate_for_vk`).
-/

set_option autoImplicit false

namespace Midfall.Spec

open Midfall.Halo2

/-- The number of public-input words the fixed accumulator payload occupies, for the supported
    limb shape (7 limbs of 56 bits, so 2 words per coordinate). Rust's constants
    `FULLY_COLLAPSED_PUBLIC_INPUT_WORDS = 12` and `POINT_PAIR_PUBLIC_INPUT_WORDS = 8`
    (`api.rs:88-91`): for point and scalar, two points of 2 + 2 coordinate words and a flag, then
    two scalars; for a point pair, two points of 2 + 2 coordinate words.

    The port's old `AccumulatorEncoding.fixedPayloadWords` was not used here: its point-pair count
    was stale (it added flag words the pinned Rust does not have), and it has been removed. -/
def accPayloadWords : AccumulatorEncodingKind → Nat
  | .pointAndScalar => 12
  | .pointPair => 8

/-- **An accumulator encoding the Rust generator accepts** for `ni` public inputs and a key with
    `nFixed` fixed and `nPerm` permutation commitments (`validate_for_vk`, `api.rs:222-239`):
    * the limb shape is 7 limbs of 56 bits (`api.rs:170-180`);
    * the payload fits: `offset + accPayloadWords kind ≤ ni` (`api.rs:182-192`);
    * for a point pair, no word follows the payload (`api.rs:201-211`);
    * for point and scalar, the words after the payload (the fixed-base scalar tail) are none,
      or one per fixed base: `-G`, then each fixed and each permutation commitment
      (`api.rs:228-236`). -/
def AccSupported (enc : AccumulatorEncoding) (ni nFixed nPerm : Nat) : Prop :=
  enc.numLimbs = 7 ∧ enc.numLimbBits = 56 ∧ enc.offset + accPayloadWords enc.kind ≤ ni ∧
    match enc.kind with
    | .pointPair => enc.offset + 8 = ni
    | .pointAndScalar =>
        ni = enc.offset + 12 ∨ ni = enc.offset + 12 + (1 + nFixed + nPerm)

end Midfall.Spec
