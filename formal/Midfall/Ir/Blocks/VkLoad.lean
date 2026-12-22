import Midfall.Ir.Helpers

/-!
# Midfall.Ir.Blocks.VkLoad: the key check, the key load and the header checks

## Purpose
The first phase of `verifyProof`'s second `assembly` block, after the helper definitions: check
the length and the hash of the code at the pinned key address, copy that code from byte 1 to the
key region, compare the loaded header words with the constants the verifier was generated for, and
check the shape of the calldata. Each piece is one decorated code value (`PCode`), printed and
proved about (SPEC §9, "Text"), and compared with the deployed contract by the text test
(`test/text`, tests 9a–9c). Layer 2 (`Ir`) of SPEC §5.3.

## Main definitions
* `VkLoadPlan`: the values the block is generated from.
* `vkKeyPC`: the key check and the key load.
* `vkHeaderPC`: the seven header checks and `if iszero(success) { revert(0, 0) }`.
* `vkAbiPC`: the three length checks of the calldata, and the guard on `success`.
* `vkLoadPC`: the banner and the block `{ … }` of the three pieces above.
* `accPrecheckPC`: the call of `validate_public_accumulator` and its guard, after the block.

`vkKeyPC` prints (each line indented by 16)

```
if iszero(and(
    eq(extcodesize(vk), EXPECTED_VK_LENGTH),
    eq(extcodehash(vk), EXPECTED_VK_CODEHASH_WORD)
)) { revert(0, 0) }
extcodecopy(vk, VK_MPTR, 0x01, EXPECTED_VK_PAYLOAD_LENGTH)
```

with its comments. The key's words are read as read-only words (`PExpr.rom`): the check compares
each annotated value with the payload the layout carries, so a header word that differs from the
plan is found at generation.

| Slot | Use | Meaning |
| --- | --- | --- |
| `vk[0 … words-1]` (`VK_MPTR`) | written by `vkKeyPC` | the key's payload |
| `vk[1]`, `vk[2]`, `vk[7 … 11]` | read by `vkHeaderPC` | the header words it checks |

## Main statements
* `vkKeyPC_toACode`, `vkHeaderPC_toACode`, `vkAbiPC_toACode`, `vkLoadPC_toACode`,
  `accPrecheckPC_toACode`: the pieces, decorations dropped (`rfl`).

## Proof strategy
`rfl`.

## Assumptions
None.

## References
SPEC §7.1 (the read-only region), §9 ("Text"); template
`proofs/solidity-verifier/templates/partials/verifier/VkLoading.yul` lines 5–22 (banner), 56–74
(`vkKeyPC`), 77–89 (`vkHeaderPC`), 90–113 (`vkAbiPC`), 117–131 (`accPrecheckPC`); deployed
contract lines 810–897. The template's embedded-key branch (lines 24–54) is not written: the
deployed contract links its key.
-/
set_option autoImplicit false

namespace Midfall.Ir

/-- **What the block is generated from.** The addresses are the values of the Solidity constants
    named in the text; the header values are both what the text compares with and what the key's
    payload must hold. -/
structure VkLoadPlan where
  /-- `VK_MPTR`: the address of `vk[0]`. -/
  vkA : Nat
  /-- The payload's length in words (`EXPECTED_VK_PAYLOAD_LENGTH / 32`). -/
  words : Nat
  /-- `EXPECTED_VK_CODEHASH_WORD`: the hash of the key contract's runtime code. -/
  codehash : Nat
  /-- The number of public inputs. -/
  numInstances : Nat
  /-- The logarithm of the domain size. -/
  k : Nat
  /-- 1 if the public inputs carry an accumulator, else 0. -/
  hasAcc : Nat
  /-- The accumulator's offset in the public inputs. -/
  accOffset : Nat
  /-- The number of limbs of an accumulator coordinate. -/
  accLimbs : Nat
  /-- The number of bits of a limb. -/
  accBits : Nat
  /-- `EXPECTED_QUOTIENT_CERTIFICATE_HASH_WORD`. -/
  certHash : Nat
  /-- The proof's length in bytes. -/
  proofLen : Nat
  /-- `PROOF_LEN_CPTR`: the calldata position of the proof's length. -/
  proofLenC : Nat
  /-- `NUM_INSTANCE_CPTR`: the calldata position of the number of public inputs. -/
  numInstanceC : Nat
  /-- `INSTANCE_CPTR`: the calldata position of the first public input. -/
  instanceC : Nat

/-- `success := and(success, e)`. -/
def foldSuccess (e : PExpr) : PCode := .assign "success" (.op2 .and (pv "success") e)

/-- `if iszero(success) { revert(0, 0) }`. -/
def requireSuccess : PCode := .ifNZ (.op1 .iszero (pv "success")) [.revert0] true

/-- `success := and(success, eq(mload(name), e))`: header word `i` of the key, at the constant
    `name`, is `w`, which `e` writes. -/
def headerEq (P : VkLoadPlan) (name : String) (i w : Nat) (e : PExpr) : PCode :=
  foldSuccess (.op2 .eq (.rom .word (pn name (P.vkA + 32 * i)) w) e)

/-- **The key check and the key load**: revert unless the code at the address `vk` has the expected
    length (the payload of `words` words and one byte in front) and the hash `codehash`, then copy
    it from byte 1 to `vk[0 …]`, at address `vkA`. The interpreter's block starts with it too
    (`Midfall.Ir.Qvm.qBlockPC`). -/
def vkKeyPC (vkA words codehash : Nat) : List PCode :=
  [.pre [c' "Re-check the pinned VK dependency on every proof. The",
         c' "constructor check catches normal deployment mistakes, while",
         c' "this fresh check hardens forks or same-transaction edge",
         c' "cases where code at the authorized address could differ",
         c' "from the runtime originally pinned by this verifier.", c' "",
         c' "EXPECTED_VK_LENGTH includes the leading INVALID byte in the",
         c' "Halo2VerifyingKey runtime. EXPECTED_VK_CODEHASH_WORD is the",
         c' "full runtime hash, not only the payload hash."]
     (.ifNZ (.op1 .iszero (.brk (.op2 .and
        (.op2 .eq (.ext .size (pv "vk")) (pn "EXPECTED_VK_LENGTH" (32 * words + 1)))
        (.op2 .eq (.ext .hash (pv "vk")) (pn "EXPECTED_VK_CODEHASH_WORD" codehash)))))
       [.revert0] true),
   .pre [c' "Runtime byte 0 is INVALID so direct calls cannot execute the",
         c' "payload. Copy from byte 1 into VK_MPTR to reconstruct the",
         c' "exact payload layout used by the embedded branch."]
     (.codeCopy (pv "vk") (pn "VK_MPTR" vkA) words (.name "EXPECTED_VK_PAYLOAD_LENGTH"))]

/-- **The header checks**: seven words of the loaded key against the plan, folded into `success`,
    then the guard. The expected values are printed in decimal; the certificate hash is a named
    constant. -/
def vkHeaderPC (P : VkLoadPlan) : List PCode :=
  [.pre [.blank, c' "Cross-check loaded VK header words against the verifier",
         c' "constants used by later parser, domain, and accumulator",
         c' "paths. Codehash pinning protects the external VK address;",
         c' "these checks catch generator drift before calldata parsing",
         c' "chooses a stale schema."]
     (headerEq P "NUM_INSTANCES_MPTR" 1 P.numInstances (pd P.numInstances)),
   headerEq P "K_MPTR" 2 P.k (pd P.k),
   headerEq P "HAS_ACCUMULATOR_MPTR" 7 P.hasAcc (pd P.hasAcc),
   headerEq P "ACC_OFFSET_MPTR" 8 P.accOffset (pd P.accOffset),
   headerEq P "NUM_ACC_LIMBS_MPTR" 9 P.accLimbs (pd P.accLimbs),
   headerEq P "NUM_ACC_LIMB_BITS_MPTR" 10 P.accBits (pd P.accBits),
   headerEq P "QUOTIENT_CERTIFICATE_HASH_MPTR" 11 P.certHash
     (pn "EXPECTED_QUOTIENT_CERTIFICATE_HASH_WORD" P.certHash),
   requireSuccess]

/-- **The calldata's shape**: the proof's length (in the `hex` format), the number of public inputs
    (in decimal) and the calldata's size (it ends with the last public input), each folded into
    `success`, then the guard. -/
def vkAbiPC (P : VkLoadPlan) : List PCode :=
  [.pre [c' "", c' "The checks below validate the dynamic ABI envelope before the",
         c' "transcript parser starts walking raw calldata:",
         c' "  - proof bytes length equals the generated proof layout;",
         c' "  - instance array length equals the generated public input",
         c' "    count;",
         c' "  - total calldata length has no missing or trailing words.", c' "",
         c' "`success` is folded through `and` for consistency with later",
         c' "sections, then immediately enforced at the end of this block.",
         c' "A failure here means the verifier is not looking at the proof",
         c' "shape it was generated to parse."]
     (foldSuccess (.op2 .eq (ph P.proofLen) (.cd (pn "PROOF_LEN_CPTR" P.proofLenC)))),
   foldSuccess (.op2 .eq (pd P.numInstances) (.cd (pn "NUM_INSTANCE_CPTR" P.numInstanceC))),
   .pre [c' "Calldata must contain exactly the ABI selector, proof bytes,",
         c' "instance-array length, and generated number of instance",
         c' "words. Any trailing bytes fail closed."]
     (.assign "success" (.brk (.op2 .and (pv "success") (.op2 .eq .cdsize
       (padd (pn "INSTANCE_CPTR" P.instanceC) (ph (32 * P.numInstances))))))),
   .pre [c' "Stop before any transcript absorption if the ABI/proof shape",
         c' "is not exactly the generated one."] requireSuccess]

/-- The section's banner. -/
def vkBanner : List Trivia :=
  [c' bar, c' "VK loading: either bake in the embedded VK bytes or fetch",
   c' "them from the linked AUTHORIZED_VK contract.", c' "",
   c' "This is the first verifier phase after helper definitions. Its",
   c' "job is to make the generated VK payload available at VK_MPTR in",
   c' "one canonical memory layout, regardless of whether this render",
   c' "embeds the VK directly or links a separate Halo2VerifyingKey",
   c' "contract.", c' "",
   c' "Later template partials treat VK_MPTR as already populated with:",
   c' "  - header words: vk_digest, domain data, accumulator metadata;",
   c' "  - BLS12-381 base points used by the final pairing;",
   c' "  - compact quotient VM constants/program bytes, when enabled;",
   c' "  - fixed and permutation commitments in 4-word G1 slots.", c' bar]

/-- **The key section's block**, with its banner. -/
def vkLoadPC (P : VkLoadPlan) : PCode :=
  .pre vkBanner (.block (vkKeyPC P.vkA P.words P.codehash ++ vkHeaderPC P ++ vkAbiPC P))

/-- **The accumulator's early check**: `success := validate_public_accumulator(success, r)` and its
    guard. `inst` is the helper's body annotated for this call; the helper is not written yet. -/
def accPrecheckPC (inst : List ACode) : List PCode :=
  [.pre [c' "Fail malformed accumulator public inputs before transcript,",
         c' "quotient, PCS, and final pairing work. The late accumulator block",
         c' "only batches these already-validated G1 outputs into the final",
         c' "pairing equation.", c' "",
         c' "Accumulator validation decodes shifted public-input limbs into",
         c' "EIP-2537 G1 slots, checks canonical encodings, and routes points",
         c' "through G1MSM for curve/subgroup validation. Doing it here means",
         c' "invalid accumulator public inputs cannot influence transcript",
         c' "challenge derivation or waste gas in later quotient/PCS work.",
         c' "validate_public_accumulator returns a boolean to share the same",
         c' "success-plumbing style as other helper calls; this boundary is",
         c' "where the verifier converts failure to a revert."]
     (.call false ["success"] "validate_public_accumulator" [pv "success", pv "r"] inst),
   requireSuccess]

/-! ### The erasures -/

/-- `success := and(success, eq(mload(vk[i]), w))` as code. -/
def headerEqP (P : VkLoadPlan) (i w : Nat) : ACode :=
  .assign "success" (.op2 .and (av "success")
    (.op2 .eq (.rom .word (al (P.vkA + 32 * i)) w) (al w)))

/-- `if iszero(success) { revert(0, 0) }` as code. -/
def requireSuccessP : ACode := .ifNZ (.op1 .iszero (av "success")) [.revert0]

/-- **The key check and load, decorations dropped.** -/
theorem vkKeyPC_toACode (vkA words codehash : Nat) : toACodeL (vkKeyPC vkA words codehash) =
    [.ifNZ (.op1 .iszero (.op2 .and
        (.op2 .eq (.ext .size (av "vk")) (al (32 * words + 1)))
        (.op2 .eq (.ext .hash (av "vk")) (al codehash)))) [.revert0],
     .codeCopy (av "vk") (al vkA) words] := rfl

/-- **The header checks, decorations dropped.** -/
theorem vkHeaderPC_toACode (P : VkLoadPlan) : toACodeL (vkHeaderPC P) =
    [headerEqP P 1 P.numInstances, headerEqP P 2 P.k, headerEqP P 7 P.hasAcc,
     headerEqP P 8 P.accOffset, headerEqP P 9 P.accLimbs, headerEqP P 10 P.accBits,
     headerEqP P 11 P.certHash, requireSuccessP] := rfl

/-- **The calldata's length checks, decorations dropped.** -/
theorem vkAbiPC_toACode (P : VkLoadPlan) : toACodeL (vkAbiPC P) =
    [.assign "success" (.op2 .and (av "success") (.op2 .eq (al P.proofLen) (.cd (al P.proofLenC)))),
     .assign "success" (.op2 .and (av "success")
       (.op2 .eq (al P.numInstances) (.cd (al P.numInstanceC)))),
     .assign "success" (.op2 .and (av "success")
       (.op2 .eq .cdsize (aadd (al P.instanceC) (al (32 * P.numInstances))))),
     requireSuccessP] := rfl

/-- **The key section's block, decorations dropped**: one block of the three pieces. -/
theorem vkLoadPC_toACode (P : VkLoadPlan) : (vkLoadPC P).toACode =
    .block (toACodeL (vkKeyPC P.vkA P.words P.codehash) ++ toACodeL (vkHeaderPC P) ++
      toACodeL (vkAbiPC P)) := rfl

/-- **The accumulator's early check, decorations dropped.** -/
theorem accPrecheckPC_toACode (inst : List ACode) : toACodeL (accPrecheckPC inst) =
    [.call false ["success"] "validate_public_accumulator" [av "success", av "r"] inst,
     requireSuccessP] := rfl

end Midfall.Ir
