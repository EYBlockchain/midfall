import YulSemantics
import Midfall.Spec.Input
import Midfall.Ir.Check
import Midfall.Ir.World

/-!
# Midfall.Spec.Shell: the generator's output, and the contract's verdict on a call

## Purpose
The left side of the headline theorem (SPEC §2.2, §12): what a call to the deployed
`Halo2Verifier` does, as a run of the vendored Yul semantics. The contract is modelled as the
Yul that solc's IR pipeline makes of `Halo2Verifier.sol`: a trusted **shell** (everything solc
generates around the two `assembly` blocks of `verifyProof`) wrapped around the generator's own
Yul (the two assembly blocks). Layer: the statements (SPEC §3, top); the Solidity shell model.
Imported by `Spec/Verdict.lean` and `Midfall/Examples/Guard.lean`.

Every piece of solc output below carries a validation status:
* **[source]** read off the template (`templates/contracts/Halo2Verifier.sol` and its partials at
  commit `33281c58`) and the deployed instance (`Halo2VerifierFee12345B8.sol`); selectors were
  recomputed with Keccak-256.
* **[earlier model]** taken from the earlier project's `formal/Midfall/Yul/ShellModel.lean`, which
  was checked against solc's via-IR output for an older contract with the same ABI.
* **[solc knowledge]** from knowledge of solc's IR code generator (`IRGenerator`,
  `YulUtilFunctions`, `ABIFunctions`).

SPEC §12 records what was since read against solc 0.8.30 and 0.8.35 output for the Nightfall
verifier: the prologue, the dispatcher, the nine checks of the ABI decoder, the value checks and
the getter are the same statements in the same order; the `return false` after the main block is
dead code and absent from the optimized output. A mechanical comparison is still to be built.

## Main definitions
* `Artifacts`: the generator's output (SPEC §2.1): the two Solidity texts, the checked code and
  the context it is checked and run in, the two assembly blocks, the key contract's payload.
* `Shell.guard`: the guard of the `raised` layout, the Yul of the first statement of the checked
  code.
* `Shell.runtime`, `Shell.code`: the runtime object's code.
* `Call`, `Shell.callState`: a call, and the state it starts in.
* `Linked`: the deployed verifying-key contract is where the immutable points.
* `abiTrue`: the 32 bytes of the ABI word `true`.
* `Contract.Accepts`, `Contract.AcceptsDespiteFailures`: the contract's two verdicts.

## Main statements
None (definitions only).

## Proof strategy
Not applicable.

## Assumptions
The shell is trusted (SPEC §2.6, "Shell model"): solc's output for the wrapper behaves as
`Shell.runtime`, and solc compiles the two assembly blocks as the Yul they contain. The second
part holds only if the assembly keeps the memory-safe promise (SPEC §12.1, register F14). The
hash `H` is a parameter; that it is the EVM's Keccak is a deployment fact, not a hypothesis.

## References
SPEC §2.1, §2.2, §2.6, §12, §12.1; PLAN §3, decisions 30, 31, 33. Vendored semantics:
`vendor/yul-semantics/YulSemantics/Dialect/EVMExec.lean` (`ExecEnv`, `EvmState`, `stepOp`,
`evmWithExternal`), `BigStep.lean` (`Run`). The two call relations are those of
`Midfall.Ir.World` (`ordinaryCalls`, `mayFail`), reused so that the lowering proofs and
the statements speak of the same worlds.
-/

set_option autoImplicit false

namespace Midfall.Spec

open YulSemantics YulSemantics.EVM
open Midfall.Ir (Precompiles ACode Ctx)

/-! ### The generator's output -/

/-- **What the generator returns** (SPEC §2.1).

    The two assembly blocks are given AFTER solc's translation of identifiers: Solidity constants
    replaced by their literal values, and Yul names as the generator wrote them (solc prefixes
    assembly-local names with `usr$`, an α-renaming the model does not reproduce). The generator's
    Yul must not declare `vk` or any name starting with `shell_`. -/
structure Artifacts where
  /-- The text of `Halo2Verifier.sol`. With layout `pin` it is to be compared byte for byte with
      the Rust output; no theorem of this file reads it. -/
  verifierSol : String
  /-- The text of `Halo2VerifyingKey.sol`. No theorem of this file reads it. -/
  vkSol : String
  /-- The annotated code of the main block (SPEC §5.3): what the theorems talk about. Its
      erasure `Ir.emitL code` is the main block without its helper definitions. For
      `raised`, its first statement is the layout guard (`Shell.guard`; PLAN §3 decision 40),
      which reads the one-word region of the free-memory pointer at `0x40`; the check covers it
      like any other statement. -/
  code : List ACode
  /-- The annotated code of the FIRST assembly block (`headGuard` below), whose erasure
      `Ir.emitL headCode` is `headGuard`. Not in SPEC §2.1: it is here because that block
      checks two calldata words (the ABI head) that the main block never reads again, so the
      verdict of the generated code must include it (see `Midfall.Spec.Verdict`). -/
  headCode : List ACode
  /-- The context the code is checked and run in (SPEC §5.1): the memory layout (whose low
      regions start at `GenInput.layoutBase`, and whose read-only region is the key's
      payload, SPEC §7.1) and the helper table. -/
  ctx : Ctx
  /-- The statements of the FIRST assembly block of `verifyProof`, the ABI-shape guard
      (`templates/contracts/Halo2Verifier.sol:74-78`; deployed
      `Halo2VerifierFee12345B8.sol:299-303`): `if iszero(and(eq(calldataload(0x04), 0x40),
      eq(calldataload(0x24), sub(NUM_INSTANCE_CPTR, 0x04)))) { revert(0, 0) }`. Generated (it
      contains `NUM_INSTANCE_CPTR`). -/
  headGuard : Block EVM.Op
  /-- The SECOND assembly block of `verifyProof` (`Halo2Verifier.sol:95-126`): a block whose
      top-level function definitions are those of the helper table `ctx.F`, in table order, and
      whose other statements are the erasure of `code`, in order (`Ir.IsBlockOf`; PLAN §3
      decision 40). For `raised` the first of those statements is the layout guard. The
      definitions are not all at the start: the quotient helpers are defined in the middle of
      the block (`templates/partials/verifier/QuotientAndLinearization.yul:47-49`). It reads the
      local `vk`. Yul hoists every definition of a block (`BigStep.lean:114-117`, `:226`), so the
      place of the helper definitions in it is immaterial to the semantics. -/
  main : Block EVM.Op
  /-- The verifying-key payload: the runtime code of `Halo2VerifyingKey.sol` after its leading
      `0xfe` byte (`templates/contracts/Halo2VerifyingKey.sol:63-93`). -/
  payload : List UInt8

/-! ### The constants of the shell -/

/-- The key under which the shell reads the immutable `AUTHORIZED_VK`.
    **[solc knowledge]** solc writes `loadimmutable("<id>")` where `<id>` is the decimal AST id
    of the variable declaration (the earlier artifact had `"5"`). The vendored semantics keys
    immutables by the string literal's encoding, and the model uses the same key in `Shell.code`
    and in `Linked`, so the value of the string does not matter; only consistency does. -/
def vkImmutableKey : String := "AUTHORIZED_VK"

/-- The word `loadimmutable(vkImmutableKey)` is keyed by in `ExecEnv.immutable`. -/
def vkImmutableWord : U256 := litValue (.string vkImmutableKey)

/-- The selector of `verifyProof(bytes,uint256[])`: the first 4 bytes of its Keccak-256.
    **[source]** recomputed: `0x1e8e1e13`; equal to `FN_SIG_VERIFY_PROOF` (`src/evm.rs:15`). -/
def selectorVerifyProof : Nat := 0x1e8e1e13

/-- The selector of `AUTHORIZED_VK()`, the getter solc generates for
    `address public immutable AUTHORIZED_VK` (`partials/verifier/Constants.sol:5`; deployed
    line 40). **[source]** recomputed: `0x42b72597`. -/
def selectorAuthorizedVk : Nat := 0x42b72597

/-! ### The layout guard (SPEC §12.1) -/

/-- **The layout guard, the first statement of the main block** (SPEC §12.1; PLAN §3,
    decisions 33, 40).

    For `pin`, nothing. For `raised`, the single statement
    `if gt(mload(0x40), 0x1000) { revert(0, 0) }`: revert with no data unless the free-memory
    pointer is at or below the base of the low regions. This is what makes the `memory-safe`
    annotation true whatever solc reserves: solc may keep spilled stack variables from `0x80` up
    to the free pointer's value, and with the guard that range ends at or below the base.

    It is the Yul of the first statement of the checked code `Artifacts.code` (decision 40): the
    erasure of `.ifNZ (.op2 .gt (.load (.lit 0x40) "fmp" 0) (.lit 0x1000)) [.revert0]`, which
    reads the one-word region of the free-memory pointer at `0x40`
    (`Midfall.Examples.guard_erase`). It is inside the checked code, so the meaning of the code
    covers it and no theorem treats it specially. In the shell model the free pointer is the
    parameter `fmp` (`Shell.prologue`): the guard fires exactly when `fmp` is above the base
    (`Statements.GuardFailsClosed`). -/
def Shell.guard : LayoutMode → Block EVM.Op
  | .pin => []
  | .raised =>
      [.cond (.builtin .gt [.builtin .mload [.lit (.number 0x40)],
          .lit (.number (lowBase .raised))])
        [Midfall.Ir.revertYul]]

/-! ### The shell's code -/

/-- `mstore(64, fmp)`, the first statement of the runtime object: the free-memory pointer is
    set to `fmp`, the value solc writes for `memoryguard(128)`.

    solc emits `mstore(64, memoryguard(128))` because every assembly block of the contract is
    `("memory-safe")` (`Halo2Verifier.sol:74`, `:95`), and then replaces `memoryguard(128)` by a
    literal: `0x80` plus the memory it reserves for the variables it moves from the stack to
    memory, which then live in `[0x80, fmp)` (SPEC §12.1, register F14). The generator does not
    know that literal, so it is a parameter of the model and every statement is for all of its
    values (PLAN §3, decision 43). The model does not contain the moved variables: that solc
    compiles the blocks as the Yul they contain needs the blocks to leave `[0x80, fmp)` alone,
    which is `Statements.MemorySafe` when `fmp` is at or below the layout's base. -/
def Shell.prologue (fmp : U256) : Block EVM.Op :=
  [.exprStmt (.builtin .mstore [.lit (.number 64), .lit (.number fmp.toNat)])]

/-- `if callvalue() { revert(0, 0) }`: both public functions are non-payable (`verifyProof` is
    `external view`, `Halo2Verifier.sol:63-66`; the getter is a view getter).
    **[solc knowledge]**, read against solc 0.8.30 and 0.8.35 output (SPEC §12). -/
def Shell.callvalueCheck : Block EVM.Op := yul% {
  if callvalue() { revert(0, 0) }
}

/-- The ABI decoder for `(bytes calldata, uint256[] calldata)`, inlined. In order: the head
    region holds two words; for each argument, its offset is at most `2^64 - 1`, a length word
    fits before the end, the length is at most `2^64 - 1`, and the data ends within the calldata
    (stride 1 for `bytes`, 32 for `uint256[]`). Every failure is `revert(0, 0)`. The decoded
    positions and lengths are not used afterwards (the assembly parses calldata itself), so they
    are dropped.
    **[earlier model]** (`abiDecode`, `ShellModel.lean:240-253`), read against solc 0.8.30 and
    0.8.35 output (SPEC §12). -/
def Shell.abiDecodeVerifyProof : Block EVM.Op := yul% {
  if slt(sub(calldatasize(), 4), 64) { revert(0, 0) }
  {
    let shell_offset := calldataload(add(4, 0))
    if gt(shell_offset, 0xffffffffffffffff) { revert(0, 0) }
    let shell_pos := add(4, shell_offset)
    if iszero(slt(add(shell_pos, 0x1f), calldatasize())) { revert(0, 0) }
    let shell_length := calldataload(shell_pos)
    if gt(shell_length, 0xffffffffffffffff) { revert(0, 0) }
    if gt(add(add(shell_pos, 0x20), mul(shell_length, 0x01)), calldatasize()) { revert(0, 0) }
  }
  {
    let shell_offset := calldataload(add(4, 32))
    if gt(shell_offset, 0xffffffffffffffff) { revert(0, 0) }
    let shell_pos := add(4, shell_offset)
    if iszero(slt(add(shell_pos, 0x1f), calldatasize())) { revert(0, 0) }
    let shell_length := calldataload(shell_pos)
    if gt(shell_length, 0xffffffffffffffff) { revert(0, 0) }
    if gt(add(add(shell_pos, 0x20), mul(shell_length, 0x20)), calldatasize()) { revert(0, 0) }
  }
}

/-- `address vk = AUTHORIZED_VK;` (`Halo2Verifier.sol:85`; deployed line 307): bind the local
    the second assembly block reads. **[earlier model]** solc writes
    `let _2 := loadimmutable("<id>")  let var_vk_<n> := _2`, with no cleanup of the address. -/
def Shell.bindVk : Block EVM.Op :=
  [.letDecl ["vk"] (some (.builtin .loadimmutable [.lit (.string vkImmutableKey)]))]

/-- What runs if the second assembly block ends normally (it never should: it ends with
    `return` or `revert`): `verifyProof`'s return variable still holds its initial `false`, and
    the external wrapper ABI-encodes it at the free-memory pointer and returns 32 bytes.
    **[solc knowledge]**; dead code, absent from solc's optimized output (SPEC §12). -/
def Shell.returnFalse : Block EVM.Op := yul% {
  let shell_memPos := mload(64)
  mstore(shell_memPos, 0)
  return(shell_memPos, 32)
}

/-- The `verifyProof` arm: the value check, the ABI decoder, the first assembly block, the
    binding of `vk`, the second assembly block, then the unreachable `false` return.
    **[solc knowledge]** solc calls `external_fun_verifyProof_<n>()`, which calls
    `fun_verifyProof_<n>(…)`; the model inlines both. Each assembly block is a nested Yul block,
    as solc emits it. -/
def Shell.verifyProofArm (headGuard main : Block EVM.Op) : Block EVM.Op :=
  Shell.callvalueCheck ++ Shell.abiDecodeVerifyProof ++ [.block headGuard] ++ Shell.bindVk ++
    [.block main] ++ Shell.returnFalse

/-- The `AUTHORIZED_VK()` arm: value check, the empty-tuple decode (a check that never fails,
    since `calldatasize() ≥ 4` here), then the immutable, cleaned to 160 bits, returned as one
    ABI word. A call with this selector returns 32 bytes whatever follows the selector.
    **[earlier model]** (`authorizedVkArm`, `ShellModel.lean:270-276`) plus
    **[solc knowledge]** the `abi_decode_tuple_` check and the `cleanup_t_address` mask; read
    against solc 0.8.30 and 0.8.35 output (SPEC §12). -/
def Shell.getterArm : Block EVM.Op :=
  Shell.callvalueCheck ++ (yul% { if slt(sub(calldatasize(), 4), 0) { revert(0, 0) } }) ++
    [.letDecl ["shell_rval"] (some (.builtin .loadimmutable [.lit (.string vkImmutableKey)]))] ++
    (yul% {
      let shell_memPos := mload(64)
      mstore(shell_memPos, and(shell_rval, 0xffffffffffffffffffffffffffffffffffffffff))
      return(shell_memPos, 32)
    })

/-- **The runtime code**, as a function of the generator's two assembly blocks:

    ```
    mstore(64, <fmp>)
    if iszero(lt(calldatasize(), 4)) {
      let shell_selector := shr(224, calldataload(0))
      switch shell_selector
      case 0x1e8e1e13 { <verifyProofArm> }
      case 0x42b72597 { <getterArm> }
      default { }
    }
    revert(0, 0)
    ```

    Calldata shorter than 4 bytes, and any other selector, fall through to `revert(0, 0)`: the
    contract has no `receive` and no `fallback` (**[source]**, template and deployed file).
    **[earlier model]** the shape: one guarded switch with cases in ascending selector order, an
    empty default, then `revert(0, 0)`. The runtime object's helper functions are inlined;
    `require_eip2537_precompiles` and the constructor are not in the runtime object. -/
def Shell.runtime (fmp : U256) (headGuard main : Block EVM.Op) : Block EVM.Op :=
  Shell.prologue fmp ++
    [.cond (yulE% iszero(lt(calldatasize(), 4)))
      [.letDecl ["shell_selector"] (some (yulE% shr(224, calldataload(0)))),
       .switch (.var "shell_selector")
         [(.number selectorVerifyProof, Shell.verifyProofArm headGuard main),
          (.number selectorAuthorizedVk, Shell.getterArm)]
         (some [])]] ++
    (yul% { revert(0, 0) })

/-- The runtime code of the generated verifier, compiled with free-memory pointer `fmp`
    (`Shell.prologue`). -/
def Shell.code (A : Artifacts) (fmp : U256) : Block EVM.Op :=
  Shell.runtime fmp A.headGuard A.main

/-! ### The state a call starts in -/

/-- A call to the verifier: its calldata and the value it carries. -/
structure Call where
  /-- The call's input data. -/
  calldata : Midfall.Bytes
  /-- The wei sent with the call. The shell rejects every non-zero value. -/
  value : U256
  /-- The input is shorter than `2^256` bytes, as the input of every EVM call is. Without this
      `calldatasize()`, a 256-bit word, could not tell a call from one `2^256` bytes longer,
      and the contract would accept an input that is not the conversion of any proof. -/
  size_lt : calldata.size < 2 ^ 256

/-- **The state a call starts in.**

    From the world `W` (an `ExecEnv`: the frame context and the world maps): the executing
    address, caller, origin, block fields, the `static` flag, the code, balance, nonce and
    storage maps of every account (`extCodeOf` is what `Linked` constrains), and the immutable
    map. The immutable map is part of `W` because the vendored semantics treats an immutable as a
    constant supplied with the deployed code (`ExecEnv.immutable`, read by `loadimmutable`,
    `EVMExec.lean:816`); `Linked` says what it holds.

    Fixed by the call: the calldata and the value (`call`), and the hash: `keccak256` and
    `extcodehash` both use `keccakOf`, which is set to `H` (`EVMExec.lean:743-744`, `:307-310`).

    Fixed by the EVM: memory is all zero and no memory word is active (a fresh call frame;
    solc's prologue then writes the free-memory pointer, `Shell.prologue`); return data is empty;
    no logs; not halted (`EvmState.init`). The executing account's storage is the world's. -/
def Shell.callState (W : ExecEnv) (H : Halo2.Hash) (call : Call) : EvmState :=
  { EvmState.init with
    storage := W.storageOf W.address
    transient := W.transientOf W.address
    env := { W with
      calldata := call.calldata.data.toList
      callvalue := call.value
      keccakOf := fun bs => H (ByteArray.mk bs.toArray) } }

/-! ### Linking -/

/-- **The verifier is linked to its verifying-key contract** (SPEC §2.6, §12; PLAN §3,
    decision 31).

    The code at the address the immutable `AUTHORIZED_VK` holds is `0xfe` followed by the
    payload, and that address is not `1`.

    How the vendored semantics reads the three operations the first lines of the second assembly
    block use (`partials/verifier/VkLoading.yul:67-74`):
    * `extcodesize(a)` is the length of `env.extCodeOf a` (`EVMExec.lean:853`);
    * `extcodecopy(a, …)` copies from `env.extCodeOf a` (`EVMExec.lean:854-858`);
    * `extcodehash(a)` is `projectedCodeHash env env.balanceOf a` (`EVMExec.lean:859`, `:307-310`):
      `0` for an empty account, otherwise `env.keccakOf (env.extCodeOf a)`. It does NOT read the
      field `extCodeHashOf`.
    So with `code` below, `extcodesize` is `|payload| + 1` and `extcodehash` is
    `H (0xfe ‖ payload)`. The constants they are compared with are printed by the generator as
    `|payload| + 1` and `H (0xfe ‖ payload)` (`lowering/artifacts.rs:100-104`), so the check
    passes by a fact about `gen`, and `Linked` needs no clause about code hashes.

    The address is not `1` because the `AUTHORIZED_VK()` getter returns the address as one ABI
    word, and the word `1` is `abiTrue`: with the immutable equal to `1` a getter call would
    "accept". On a real chain address `1` is the ECRECOVER precompile, which has no code, so
    the clause excludes nothing that `code` allows. -/
structure Linked (A : Artifacts) (W : ExecEnv) : Prop where
  /-- The code at the immutable's address is `0xfe ‖ payload`. -/
  code : W.extCodeOf (W.immutable vkImmutableWord) = 0xfe :: A.payload
  /-- The immutable is not the word `1` modulo `2^160` (what the getter returns, cleaned). -/
  notOne : (W.immutable vkImmutableWord).toNat % 2 ^ 160 ≠ 1

/-! ### The verdicts -/

/-- The 32 bytes of the ABI word `true`: 31 zero bytes, then `0x01`. -/
def abiTrue : List UInt8 := Midfall.Ir.Bytes.wordBytes 1

/-- **The contract returns `true`** (SPEC §2.2).

    Some run of the runtime code, from the state the call starts in, halts by `return` with the
    32 bytes of the ABI word `true`. `fmp` is the free-memory pointer solc compiled in
    (`Shell.prologue`). Calls are answered exactly by `P`
    (`Midfall.Ir.ordinaryCalls`); `gas()` may report any word (the precompile model
    ignores the gas argument, and the generated code uses `gas()` only as that argument); the
    code creates no contract.

    `RunCommitted`'s rollback (`Observation.lean:39`) is not applied: it changes nothing but the
    world on a non-committing halt, and `halted` is all this reads. -/
def Contract.Accepts (A : Artifacts) (fmp : U256) (W : ExecEnv) (P : Precompiles)
    (H : Halo2.Hash) (call : Call) : Prop :=
  ∃ V' st', Run (evmWithExternal (Midfall.Ir.ordinaryCalls P) ExternalCreates.none
      ExternalGas.any) (Shell.code A fmp) (Shell.callState W H call) V' st' .halt ∧
    st'.halted = some (.ret, abiTrue)

/-- **The contract can return `true` when any precompile call may fail** (SPEC §2.2): the same,
    with every call free to fail as the EVM makes it fail (flag 0, no return data) or to answer
    as `P` (`Midfall.Ir.mayFail`, SPEC §2.2 verbatim). This is how running out of gas
    inside a precompile call is modelled: the call fails and the contract continues. -/
def Contract.AcceptsDespiteFailures (A : Artifacts) (fmp : U256) (W : ExecEnv)
    (P : Precompiles) (H : Halo2.Hash) (call : Call) : Prop :=
  ∃ V' st', Run (evmWithExternal (Midfall.Ir.mayFail P) ExternalCreates.none
      ExternalGas.any) (Shell.code A fmp) (Shell.callState W H call) V' st' .halt ∧
    st'.halted = some (.ret, abiTrue)

end Midfall.Spec
