import Midfall.Spec.Shell

/-!
# Midfall.Spec.Verdict: the generated code's meaning, read as a verdict

## Purpose
The middle object of the headline theorems (SPEC §2.4): what SPEC writes
`A.run (Env.of W P H call) = .accept`. It is the meaning `semL` (SPEC §5.4) of the generator's
annotated code, a total function with no Yul in it, run from the state the shell hands to the
generated code, and read as accept or reject. The lowering theorem says the contract returns
`true` exactly when this verdict is accept (and the call carries no value); the algebra theorem
says this verdict is accept exactly when the Rust verifier accepts. Layer: the statements
(SPEC §3), at the boundary between the Yul layer and the word-level meaning. Imported by
`Statements.lean`.

### A correction to SPEC §2.4
SPEC reads `A.run` as the meaning of the main block's code alone. With that reading both
`lowering` and `algebra` are false, for two reasons found while writing this file:
* **The selector.** The shell dispatches on the first four bytes of the calldata; the generated
  code never reads them (it reads from offset 4 on). A call whose calldata is an accepted one with
  another selector is rejected by the contract (the getter answers, or the shell reverts) and by
  the Reference (`repack` writes the `verifyProof` selector), but the main block's meaning would
  accept it.
* **The ABI head.** The first assembly block (`Artifacts.headGuard`) checks the two head words
  at `0x04` and `0x24`. The main block checks the proof length, the instance count and the
  calldata size (`partials/verifier/VkLoading.yul:102-112`), but never reads the head words again.
  The same counterexample applies with another head.

So the verdict here is: the calldata selects `verifyProof` (`Shell.Selects`), and the meaning of
the first block followed by the main block returns `true`. The first block is given as annotated
code (`Artifacts.headCode`) for this reason. The ABI decoder that solc runs between the two is
left out, as SPEC §12 says: the lowering proof must show that the generated checks imply its nine
checks.

## Main definitions
* `Shell.Selects`: the calldata reaches the `verifyProof` arm of the dispatcher.
* `Shell.entryMemory`: memory when the generated code starts: zero, except the free pointer.
* `Shell.headVars`, `Shell.entryVars`: the Yul variables in scope at the first and the second
  assembly block.
* `Shell.entryStore`: the meaning's store read off `Shell.entryMemory`.
* `Meaning.run`: the meaning of the generated code on a call.
* `Meaning.Accepts`: the calldata selects `verifyProof` and that meaning returns the 32 bytes of
  the ABI word `true`.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
None. The entry state is a fact of the shell model (`Midfall.Spec.Shell`), not an assumption:
the docstrings below say which statements of `Shell.runtime` produce it.

## References
SPEC §2.4 (`A.run`), §5.4 (the meaning), §5.6 (the invariant, which relates the meaning's
variables and store to the Yul state), §12 (the shell). `Midfall.Ir.Sem` (`semL`, `Res`,
`Oracle.ordinary`), `Midfall.Ir.Layout` (`Store.ofMem`), `Midfall.Proofs.Lowering.Sound`
(`Post`: a meaning result `.returned w σ` corresponds to a Yul run that halts returning
`Bytes.wordBytes w`). Template: `templates/contracts/Halo2Verifier.sol:74-78` (the head guard),
`partials/verifier/VkLoading.yul:102-112` (the main block's shape checks).
-/

set_option autoImplicit false

namespace Midfall.Spec

open YulSemantics
open YulSemantics.EVM hiding Layout
open Midfall.Ir (Precompiles Res Vars Store Layout semL Oracle)

/-- **The calldata reaches the `verifyProof` arm**: it has at least 4 bytes, and its first word
    shifted right by 224 bits (its first four bytes) is the selector `0x1e8e1e13`. This is the
    dispatcher's condition in `Shell.runtime`, `iszero(lt(calldatasize(), 4))` then
    `shr(224, calldataload(0))` matched against the case literal, stated on the bytes. -/
def Shell.Selects (cd : Midfall.Bytes) : Prop :=
  4 ≤ cd.data.toList.length ∧
    wordFrom cd.data.toList 0 >>> 224 = BitVec.ofNat 256 selectorVerifyProof

/-- **Memory when the generated code starts**: every byte is zero except the free-memory
    pointer, the word at `0x40`, which holds `fmp`.

    Why: a call frame starts with zero memory (`Shell.callState`, from `EvmState.init`); the
    prologue `mstore(64, fmp)` writes the word `fmp` at `0x40` (`Shell.prologue`: `fmp` is the
    literal solc compiled in for `memoryguard(128)`); between the prologue and the first assembly
    block the shell runs the selector switch, the value check and the ABI decoder, none of which
    writes memory. Neither does `let vk := loadimmutable(…)` between the two blocks. -/
def Shell.entryMemory (fmp : U256) : Nat → UInt8 := storeWord (fun _ => 0) 0x40 fmp

/-- **The Yul variables in scope when the first assembly block starts**: `shell_selector`, bound
    by the dispatcher to `shr(224, calldataload(0))`, which is `0x1e8e1e13` in the `verifyProof`
    arm. (The ABI decoder's variables live in inner blocks and are gone.) The generated code may
    not use names starting with `shell_`, so the value does not affect the verdict; it is listed
    because the meaning's variable list mirrors the Yul one exactly (SPEC §5.6). -/
def Shell.headVars : Vars := [("shell_selector", BitVec.ofNat 256 selectorVerifyProof)]

/-- **The Yul variables in scope when the main block starts**, innermost first: `vk`, bound to
    the immutable `AUTHORIZED_VK` (by `Shell.bindVk`, with no cleanup of the word), then the
    variables of `Shell.headVars` (the first block is a nested block, so its own variables are
    gone when it ends). -/
def Shell.entryVars (W : ExecEnv) : Vars :=
  ("vk", W.immutable vkImmutableWord) :: Shell.headVars

/-- **The meaning's store when the generated code starts**: every memory slot of the layout `L`
    holds the word at its address in `Shell.entryMemory fmp`, and the failure ghost is 0
    (`Midfall.Ir.Store.ofMem`). So every slot is zero except those whose 32 bytes overlap
    the free-memory pointer's word. The `raised` layout has a one-word region there, which the
    guard reads (PLAN §3, decision 40); the pinned layout has none, and then the store does not
    depend on `fmp`. -/
def Shell.entryStore (L : Layout) (fmp : U256) : Store :=
  Midfall.Ir.Store.ofMem L (Shell.entryMemory fmp)

/-- **The meaning of the generated code on a call** (SPEC §2.4's `A.run (Env.of W P H call)`).

    First the annotated first block `A.headCode`, from the variables `Shell.headVars` and the
    store `Shell.entryStore A.ctx.L fmp`. If it ends normally with store `σ`, then the annotated
    main code `A.code`, from the variables `Shell.entryVars W` and `σ`; any other ending of the
    first block (a rejection) is the result. Both run in the context `A.ctx`, with:
    * the execution environment of the call: `(Shell.callState W H call).env`, the world `W` with
      the call's calldata and value and with `H` as the hash of `keccak256` and `extcodehash`;
    * the ordinary oracle `Oracle.ordinary P`: every precompile call site answers as `P`.

    For `raised`, `A.code` starts with the guard of the layout (`Shell.guard`; PLAN §3,
    decision 40), which reads the free-memory pointer's slot. That slot holds `fmp`, so the
    meaning rejects when `fmp` is above the layout's base (`Statements.GuardFailsClosed`) and
    goes on otherwise. -/
def Meaning.run (A : Artifacts) (fmp : U256) (W : ExecEnv) (P : Precompiles) (H : Halo2.Hash)
    (call : Call) : Res :=
  let env := (Shell.callState W H call).env
  match semL A.ctx env (Oracle.ordinary P) A.headCode Shell.headVars
    (Shell.entryStore A.ctx.L fmp)
  with
  | .next _ σ => semL A.ctx env (Oracle.ordinary P) A.code (Shell.entryVars W) σ
  | r => r

/-- **The generated code's verdict on the call is accept** (SPEC §2.4's `A.run … = .accept`).

    The calldata selects `verifyProof`, and the meaning ends by returning a word whose 32 bytes
    are those of the ABI word `true`. A meaning result `.returned w σ` matches a Yul run that
    halts with `return` of `Bytes.wordBytes w` (`Midfall.Proofs.Lowering.Post`). Every other
    ending (normal end, `leave`, rejection, returning another word) is a rejection. -/
def Meaning.Accepts (A : Artifacts) (fmp : U256) (W : ExecEnv) (P : Precompiles)
    (H : Halo2.Hash) (call : Call) : Prop :=
  Shell.Selects call.calldata ∧
    ∃ w σ, Meaning.run A fmp W P H call = .returned w σ ∧
      Midfall.Ir.Bytes.wordBytes w = abiTrue

end Midfall.Spec
