import Midfall.Ir.Sem

/-!
# Midfall.Ir.World: what a precompile call may answer in the Yul semantics

## Purpose
The two call relations that the statements (`Midfall.Spec.Shell`, `Midfall.Statements`) and the
lowering proofs (`Midfall.Proofs.Yul.World`) both name: the ordinary one, in which a call answers
exactly as the precompile model `P` says, and SPEC §2.2's `mayFail`, in which a call may also fail
as the EVM makes it fail. They are definitions only, so that no statement file imports a proof
file. Layer: the code type (SPEC §3), its link to the vendored semantics.

## Main definitions
* `failedResponse`: the response of a failed call.
* `responseOf`: the response a precompile answer (or failure) makes.
* `mayFail`: SPEC §2.2's relation, a failure or `P`'s answer.
* `ordinaryCalls`: exactly `P`'s answer.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
What the vendored semantics does with a response (checked against the EVM in round 2): failure
gives flag 0, empty return data, memory and world unchanged; success gives flag 1, return data
`out`, and the first `min outSize |out|` bytes of the output area are `out`'s. Neither relation
reads the gas the call forwards (`req.gas`): the precompile model has no gas argument.

## References
SPEC §2.2 (`mayFail`), §5.6 (the worlds). Moved from `Midfall.Proofs.Yul.World`, which keeps the
worlds built on these relations. Vendored semantics: `ExternalCalls`, `CallResponse`,
`CallWorld.ofState` in `vendor/yul-semantics/YulSemantics/Dialect/EVMExec.lean`.
-/
set_option autoImplicit false

namespace Midfall.Ir
open YulSemantics YulSemantics.EVM

/-- The response of a failed call, as the EVM makes it: flag 0, no return data, world unchanged. -/
def failedResponse (st : EvmState) : CallResponse := ⟨false, [], CallWorld.ofState st⟩

/-- The response of a precompile: a failure, or success with the output as return data. -/
def responseOf (o : Option (List UInt8)) (st : EvmState) : CallResponse :=
  match o with
  | none => failedResponse st
  | some out => ⟨true, out, CallWorld.ofState st⟩

/-- **SPEC §2.2 `mayFail`, verbatim**: a call either fails as the EVM makes it fail, or answers as
    `P`. The gas the call forwards is not read. -/
def mayFail (P : Precompiles) : ExternalCalls where
  Call req st resp := resp = failedResponse st ∨ resp = responseOf (P req.target req.input) st

/-- The call relation of the ordinary world: exactly `P`'s answer. The gas the call forwards is
    not read. -/
def ordinaryCalls (P : Precompiles) : ExternalCalls where
  Call req st resp := some (responseOf (P req.target req.input) st) = some resp

end Midfall.Ir
