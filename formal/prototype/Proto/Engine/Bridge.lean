import YulSemantics

/-!
# Proto.Engine.Bridge

## Purpose
The open EVM dialect with external calls and gas as parameters (Yul layer, SPEC §4).

## Main definitions
* `Bridge.Dialect`: `evmWithExternal` with no contract creation.

## Main statements
* `externalCreate_none_ne`: with no creations, `create` never succeeds.

## Proof strategy
Unfolding.

## Assumptions
None.

## References
`Midfall/Yul/Bridge.lean` (TRIMMED: only `Bridge.Dialect`, verbatim, and `externalCreate_none_ne`,
verbatim proof; determinism, observation, call relations and Keccak plumbing dropped).
Documentation exemption: this is a copied engine file. Declarations keep the comments they had
in the source; declarations without a docstring there are documented only where the
`missingDocs` linter requires it (definitions, structures, fields, options). Theorem docstrings
do not follow the four-part form of SPEC §13.4.
-/
set_option autoImplicit false

namespace Proto.Bridge
open YulSemantics YulSemantics.EVM

/-- The EVM dialect with call relation `calls`, gas oracle `gas`, and no contract creation. -/
@[reducible] def Dialect (calls : ExternalCalls) (gas : ExternalGas) : YulSemantics.Dialect :=
  evmWithExternal calls ExternalCreates.none gas

theorem externalCreate_none_ne {kind : EVM.CreateKind} {value offset size : U256}
    {salt : Option U256} {st : EvmState} {r : BuiltinResult U256 EvmState}
    (h : externalCreate ExternalCreates.none kind value offset size salt st r) : False := by
  obtain ⟨resp, hcr, _⟩ := h
  exact absurd hcr (by simp [ExternalCreates.none])

end Proto.Bridge
