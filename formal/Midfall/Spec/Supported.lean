import Midfall.Spec.Input
import Midfall.Spec.Assumptions.TwoAdicity

/-!
# Midfall.Spec.Supported: the inputs on which the generator must succeed

## Purpose
The hypothesis of the coverage statement (SPEC §2.4, `coverage`; §11): a condition on the
generator input alone, so that it can be checked before generating. Without coverage every other
statement could be empty, because a generator that always fails satisfies them. Layer: the
statements (SPEC §3). Imported by `Statements.lean`.

This file contains only conditions that are certain today: the v1 profile of the render options,
and the checks the Rust generator's constructor `SolidityGenerator::try_new` makes before it
plans anything (`proofs/solidity-verifier/src/builder/api.rs:33-78`, at the pin). Every one of
them is a check the Rust generator makes, so `Supported` excludes no input the Rust generator
accepts for these reasons; it is not yet strong enough for coverage to be provable.

### To be completed when the generator is ported
The Lean generator does not exist yet, so the conditions under which its later stages succeed
are not known. The kinds still missing are:
* sizes that must fit operand widths: every address, length and count the generator prints must
  fit the width of the Yul literal or bytecode operand it is printed in, and the key contract's
  payload must fit the code size limit;
* counts bounded by the layout: the numbers of columns, queries, lookups, permutation chunks and
  public inputs must leave every region of the memory layout below its bound (`Layout.bounded`,
  `2^32`) and, for the `raised` layout, the low regions within their room;
* the key's domain: its size `2^k` must lie in the range the generator plans for, and its other
  domain constants (`n`, `omega_inv`) must be the ones the Rust key carries. That `omega` has
  order `2^k` is already a field below;
* the shape conditions of the Reference verifier that the generator relies on
  (`VerifyingKey.WellFormed`), if the generator does not check them itself;
* any further rejection the Rust planning stage makes (`GeneratorError::Planning`).

## Main definitions
* `accPayloadWords`: the number of public-input words of an accumulator's fixed payload.
* `AccSupported`: an accumulator encoding the generator accepts for a key and a count.
* `Supported`: the input is in the supported class.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None.

## References
SPEC §2.4, §2.3 (the accumulator table and "the limb shape is fixed"), §11. Rust, at commit
`33281c58`: `proofs/solidity-verifier/src/builder/api.rs:33-78` (`try_new`), `:85-114`
(`validate_instance_column_shape`); `proofs/solidity-verifier/src/api.rs:82-91` (supported limb
shape and payload widths), `:166-239` (`validate_for_num_instances`, `fixed_scalar_count`,
`validate_for_vk`), `:556-597` (`GeneratorError`).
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

/-- **The generator input is in the supported class** (SPEC §2.4, `coverage`). Each field is a
    condition the Rust generator checks before planning; see the module docstring for what is
    still to be added. -/
structure Supported (I : GenInput) : Prop where
  /-- The render options are the v1 profile's: separate key contract, inline quotient, no
      diagnostics. Truncated challenges and the layout mode are free. -/
  inV1 : I.render.inV1 = true
  /-- The key has at least one advice column (`try_new`, `builder/api.rs:38-40`,
      `GeneratorError::NoAdviceColumns`). -/
  advice : 0 < I.vk.cs.numAdviceColumns
  /-- The key has exactly two instance columns: the committed one (fixed to one column by v1,
      see `GeneratorConfig`) and the public-input one (`validate_instance_column_shape`,
      `builder/api.rs:85-114`, `GeneratorError::UnsupportedInstanceColumnShape`). -/
  instanceColumns : I.vk.cs.numInstanceColumns = 2
  /-- Every instance query is at the current row (`try_new`, `builder/api.rs:57-67`,
      `GeneratorError::RotatedInstanceQuery`). -/
  instanceQueriesCur : ∀ q ∈ I.vk.cs.instanceQueries.toList, q.2.int = 0
  /-- The key's `omega` has order exactly `2^k` in the scalar field: `omega^(2^k) = 1` and no
      smaller positive power is 1. The Rust generator does not check this; a key built by Rust
      satisfies it. The Lean generator checks it (`k` squarings) and refuses a key that fails
      it, so the algebra theorem need not assume it (PLAN §3, decision 37). -/
  domain : Assumptions.orderExactly I.vk.domain.omega (2 ^ I.vk.domain.k)
  /-- The accumulator encoding, if one is configured, is one the generator accepts for the
      configured number of public inputs and this key (`try_new`, `builder/api.rs:49-56`). -/
  accumulator : ∀ enc, I.config.accumulator = some enc →
    AccSupported enc I.ni I.vk.fixedCommitments.size I.vk.permutation.commitments.size

end Midfall.Spec
