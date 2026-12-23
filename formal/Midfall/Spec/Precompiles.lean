import Midfall.Spec.Externals
import Midfall.Ir.Sem

/-!
# Midfall.Spec.Precompiles: which precompile function the algebra theorem is stated for

## Purpose
The contract's verdict takes the precompiles as a function `P` from address and input bytes to
output bytes or failure (`Midfall.Ir.Precompiles`). The named assumption `Eip2537.Holds` is not
about such a function: it is about the byte-level model of `Midfall.Spec.Externals` and an
abstract pairing-product oracle `product`. This file states the link: `P` answers, at each of
the four addresses the generated verifier calls and on every input of a shape that it sends there,
as that model does. SPEC §2.4 writes the hypothesis as `Eip2537.Holds E.g1 c₂ P.product`,
presupposing that `P` carries a product; this is that presupposition made explicit. Layer: the
statements (SPEC §3), named assumptions. Imported by `Statements.lean`.

## Main definitions
* `SentByContract address input`: the input has the length, and for modexp the header, of the calls
  that a generated contract makes to `address`.
* `HonestPrecompiles P product`: `P` is the honest EIP-2537 / EIP-198 model with pairing oracle
  `product`, at the addresses `0x05` (modexp), `0x0b` (G1ADD), `0x0c` (G1MSM), `0x0f`
  (PAIRING_CHECK), on the inputs that `SentByContract` admits.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None is made here; `HonestPrecompiles` is a hypothesis of the algebra theorem. It says nothing
about any other address: the generated code calls only these four, which is a fact to prove about
the generator, not an assumption.

It also says nothing about inputs of other shapes. That the shapes are enough is not assumed: the
proofs show it for each answer they use, or they would not go through (`siIn_honest`,
`msm_answer`, `msm_points`, `add_answer`, `pairing_answer` in `Midfall/Proofs/Algebra`).

## References
SPEC §2.4 (`algebra`), §2.6 (`Eip2537.Holds`). EIP-2537, EIP-198, EIP-7823 as cited in
`Midfall.Spec.Externals` (`honestRelations`, `ExternalCallRelation.respond`).
-/

set_option autoImplicit false

namespace Midfall.Spec

open Midfall.Ir (Precompiles)
open Midfall.Yul

/-- **The inputs that a generated contract sends to the precompile at `address`**, by their shape:

    * modexp (`0x05`): `0xc0` bytes that begin with the three length words 32, 32, 32. The base, the
      exponent and the modulus, one word each, are the rest. The contract has one such frame, for
      the inverse of a scalar (`scalar_inv`, `batch_invert`).
    * G1ADD (`0x0b`): `0x100` bytes, two points.
    * G1MSM (`0x0c`): `k` records of `0xa0` bytes, a point and a scalar, with `k` at least 1. One
      record for the single multiplications and the accumulator's points, as many as the plan has
      terms for the final multiplication.
    * PAIRING_CHECK (`0x0f`): `0x300` bytes, the two pairs of `ec_pairing`.

    These are the lengths written into the text as literals, so no calldata changes them. The
    constructor's probe has the same shapes at `0x0b`, `0x0c` and `0x0f`.

    Only the shape is fixed. The contents of points and scalars are free, because a caller chooses
    them: a coordinate of `p` or more, or a point off the curve or outside the subgroup, is
    admitted here, and the assumption below then says that the call fails. No address but the four
    is admitted. -/
def SentByContract (address : Word256) (input : List UInt8) : Prop :=
  (address = modexpAddress ∧ input.length = modexpFrameBytes ∧
    input.take modexpHeaderBytes = (bytesOfWords [32, 32, 32]).data.toList) ∨
  (address = g1AddAddress ∧ input.length = g1AddInputBytes) ∨
  (address = g1MsmAddress ∧ 0 < input.length ∧ g1MsmPairBytes ∣ input.length) ∨
  (address = pairingAddress ∧ input.length = pairingTwoPairBytes)

/-- **The precompile function is the honest model with pairing oracle `product`.**

    For each of the four precompiles of `Midfall.Yul.honestRelations product` (G1ADD, G1MSM,
    PAIRING_CHECK, modexp) and every input of a shape that the contract sends to it
    (`SentByContract`), `P` at that precompile's address fails exactly when the model rejects the
    call, and otherwise returns the model's return data
    (`ExternalCallRelation.respond`, which ignores the forwarded gas, the call kind and the
    value). `product` is the one quantity the model does not compute: whether the pairing product
    of a valid PAIRING_CHECK input is the identity. `Eip2537.Holds` then says what `product` and
    the two codecs must satisfy.

    What it does not say: anything about `P` at any other address, or on an input of another shape.
    So it does not depend on what a chain does with a modexp input that ends inside its header, with
    lengths over 1024 bytes (refused since EIP-7823, computed before it), or with an empty or
    oddly long input of the other three. It says nothing about gas either: `P` has no gas
    argument, and stands for the answer when the call has enough. The contract forwards `gas()`;
    a call that runs out of it is a failed call (`Midfall.Ir.mayFail`). -/
def HonestPrecompiles (P : Precompiles) (product : Midfall.Yul.PairingProduct) : Prop :=
  ∀ rel ∈ Midfall.Yul.honestRelations product, ∀ input : List UInt8,
    SentByContract rel.address input →
    P rel.address input =
      (rel.respond ⟨.staticcall, 0, rel.address, 0, ⟨input.toArray⟩⟩).map
        (fun o => o.returndata.data.toList)

end Midfall.Spec
