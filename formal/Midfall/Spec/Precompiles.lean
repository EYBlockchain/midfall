import Midfall.Spec.Externals
import Midfall.Ir.Sem

/-!
# Midfall.Spec.Precompiles: which precompile function the algebra theorem is stated for

## Purpose
The contract's verdict takes the precompiles as a function `P` from address and input bytes to
output bytes or failure (`Midfall.Ir.Precompiles`). The named assumption `Eip2537.Holds` is not
about such a function: it is about the byte-level model of `Midfall.Spec.Externals` and an
abstract pairing-product oracle `product`. This file states the link: `P` answers, at each of
the four addresses the generated verifier calls, as that model does. SPEC §2.4 writes the
hypothesis as `Eip2537.Holds E.g1 c₂ P.product`, presupposing that `P` carries a product; this
is that presupposition made explicit. Layer: the statements (SPEC §3), named assumptions.
Imported by `Statements.lean`.

## Main definitions
* `HonestPrecompiles P product`: `P` is the honest EIP-2537 / EIP-198 model with pairing oracle
  `product`, at the addresses `0x05` (modexp), `0x0b` (G1ADD), `0x0c` (G1MSM), `0x0f`
  (PAIRING_CHECK).

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None is made here; `HonestPrecompiles` is a hypothesis of the algebra theorem. It says nothing
about any other address: the generated code calls only these four, which is a fact to prove about
the generator, not an assumption.

## References
SPEC §2.4 (`algebra`), §2.6 (`Eip2537.Holds`). EIP-2537, EIP-198, EIP-7823 as cited in
`Midfall.Spec.Externals` (`honestRelations`, `ExternalCallRelation.respond`).
-/

set_option autoImplicit false

namespace Midfall.Spec

open Midfall.Ir (Precompiles)

/-- **The precompile function is the honest model with pairing oracle `product`.**

    For each of the four precompiles of `Midfall.Yul.honestRelations product` (G1ADD, G1MSM,
    PAIRING_CHECK, modexp) and every input, `P` at that precompile's address fails exactly when
    the model rejects the call, and otherwise returns the model's return data
    (`ExternalCallRelation.respond`, which ignores the forwarded gas, the call kind and the
    value). `product` is the one quantity the model does not compute: whether the pairing product
    of a valid PAIRING_CHECK input is the identity. `Eip2537.Holds` then says what `product` and
    the two codecs must satisfy.

    What it does not say: anything about `P` at any other address. -/
def HonestPrecompiles (P : Precompiles) (product : Midfall.Yul.PairingProduct) : Prop :=
  ∀ rel ∈ Midfall.Yul.honestRelations product, ∀ input : List UInt8,
    P rel.address input =
      (rel.respond ⟨.staticcall, 0, rel.address, 0, ⟨input.toArray⟩⟩).map
        (fun o => o.returndata.data.toList)

end Midfall.Spec
