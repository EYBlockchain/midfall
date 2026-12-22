import Midfall.Gen.SolText
import Midfall.Gen.MemoryMap

/-!
# Midfall.Gen.KeyContract: the verifying-key contract

## Purpose
Prints the whole key contract, `Halo2VerifyingKey`. It has no function: its constructor returns, as
the code of the deployed contract, one byte `0xfe` (an invalid instruction, so that nobody can run
the data) followed by the **payload**, the key as 32-byte words. The verifier copies the payload to
its memory with `extcodecopy`. The text is a function of the payload's words and of how many of them
each section has; the comment at the end of each line names the word. Port of the template
`contracts/Halo2VerifyingKey.sol` and of the code that builds its model. Layer 3 (`Gen`) of SPEC
§5.3.

**The shape of the text** (for the statement `PrintedText`, PLAN §3 decision 59): fixed lines, one
line whose hole is the contract's name, and one assembly body, a tree. The words are literals of
that tree.

**The payload's sections**, in order: the header (32 words); the constants of the quotient program;
the quotient program, packed 32 bytes to a word; the commitments of the fixed columns, 4 words each;
those of the permutation columns, 4 words each. A verifier whose interpreter is a contract of its
own has the same payload.

## Main definitions
* `KeyPlan`: the payload's words and the sizes of its sections. `KeyPlan.of`: the record, or an
  error when the sizes do not add up to the number of words.
* `KeyPlan.runtime`: the bytes of the deployed key contract.
* `headerLabels`, `KeyPlan.labels`: the names of the words.
* `keyCode`: the constructor's assembly, a tree.
* `keyLines`: the contract.

## Main statements
None (a program; tested by comparison with the generator's outputs).

## Proof strategy
Not applicable.

## Assumptions
None.

**Not covered.** The words themselves are inputs: this file does not compute the digest, the
commitments, the quotient program or the certificate hash (`vk.rs:36-304`). The constructor is plain
Yul with no annotated form, because the code type has no `mstore8` and no `return` of more than a
word, and no theorem is about the constructor: the statements assume the key contract's code
(`Midfall.Spec.Linked`).

## References
SPEC §7.1, §9 ("Text"), §12. In `proofs/solidity-verifier`:
`templates/contracts/Halo2VerifyingKey.sol` (96 lines, cited by line); `src/lowering/vk.rs:80-304`
(the words and their names), `src/lowering/layout/vk_payload.rs:76-94` (the sections),
`src/lowering/layout/mod.rs:218-259` (the header), `src/lowering/render/models.rs:239-353`.
-/
set_option autoImplicit false

namespace Midfall.Gen
open YulSemantics YulSemantics.EVM Midfall.Ir

/-! ### The payload -/

/-- **What the key contract is printed from.** -/
structure KeyPlan where
  /-- The contract's name; the template's is `Halo2VerifyingKey` (`Halo2VerifyingKey.sol:51`). -/
  name : String
  /-- The payload, word by word (`Halo2VerifyingKey`'s `constants`, then `fixed_comms`, then
      `permutation_comms`, `models.rs:239-247`). -/
  words : Array Nat
  /-- The number of constants of the quotient program (`quotient_const_words`, `vk.rs:298`). -/
  quotientConsts : Nat
  /-- The number of words of the packed quotient program (`quotient_program_words`,
      `vk.rs:300`). -/
  quotientProgram : Nat
  /-- The number of fixed columns' commitments (`fixed_comms.len()`, `vk.rs:147-151`). -/
  fixedComms : Nat
  /-- The number of permutation columns' commitments (`permutation_comms.len()`,
      `vk.rs:152-156`). -/
  permutationComms : Nat
  /-- For each constant the comment lines before it and the comment after it. A constant without an
      entry has the comment `quotient_const`; the interpreter's constants have no entries. -/
  constNotes : List (List String × String) := []

/-- The number of words the sections have together (`VkPayloadLayout::for_vk`,
    `vk_payload.rs:76-94`). -/
def KeyPlan.size (P : KeyPlan) : Nat :=
  vkHeaderWords + P.quotientConsts + P.quotientProgram + 4 * P.fixedComms + 4 * P.permutationComms

/-- **The record, checked**: an error unless the sections fill the payload exactly, every word is
    below `2^256` and the name is an identifier (`solIdent`). Rust makes the first check at
    `vk.rs:249-253`. -/
def KeyPlan.of (name : String) (words : Array Nat) (quotientConsts quotientProgram fixedComms
    permutationComms : Nat) (constNotes : List (List String × String) := []) :
    Except String KeyPlan :=
  let P : KeyPlan :=
    { name, words, quotientConsts, quotientProgram, fixedComms, permutationComms, constNotes }
  if P.size ≠ words.size then
    .error s!"key payload of {words.size} words, but the sections have {P.size}"
  else if !solIdent name then .error s!"{repr name} cannot be a contract's name"
  else if words.any (· ≥ 2 ^ 256) then .error "a key payload word is not below 2^256"
  else .ok P

/-- **The code of the deployed key contract**: the byte `0xfe`, then the words, big-endian
    (`runtime_bytes`, `models.rs:347-352`). The verifier pins its length and its hash. -/
def KeyPlan.runtime (P : KeyPlan) : List UInt8 :=
  0xfe :: P.words.toList.flatMap fun w =>
    (List.range 32).map fun i => UInt8.ofNat (w / 256 ^ (31 - i))

/-! ### The names of the words -/

/-- The names of a G2 point's 8 words: the coordinates `x` and `y`, each with its parts `c0` and
    `c1`, each in a high and a low word (`vk.rs:111-120`, `:127-136`). -/
def g2Labels (p : String) : List String :=
  ["x", "y"].flatMap fun c => ["c0", "c1"].flatMap fun k => ["hi", "lo"].map fun h =>
    s!"{p}_{c}_{k}_{h}"

/-- The four words of a G1 point: the high and the low word of `x`, then of `y`. -/
def g1Parts : List String := ["x_hi", "x_lo", "y_hi", "y_lo"]

/-- **The names of the header's 32 words** (`vk.rs:80-139`): 12 numbers, the generator of G1, that
    of G2, and minus the secret's point. -/
def headerLabels : List String :=
  ["vk_digest", "num_instances", "k", "n_inv", "omega", "omega_inv", "omega_inv_to_l",
   "has_accumulator", "acc_offset", "num_acc_limbs", "num_acc_limb_bits",
   "quotient_manifest_hash"] ++
  g1Parts.map ("g1_" ++ ·) ++ g2Labels "g2" ++ g2Labels "neg_s_g2"

/-- The comments of the words before the commitments: for each word the lines before it and the
    comment after it, its name (the names in `constants`, `vk.rs:80-139`, `:266-271`). -/
def KeyPlan.labels (P : KeyPlan) : List (List String × String) :=
  headerLabels.map (fun s => ([], s)) ++
    (List.range P.quotientConsts).map (fun i => P.constNotes.getD i ([], "quotient_const")) ++
    List.replicate P.quotientProgram ([], "quotient_program")

/-! ### The constructor -/

/-- `mstore(add(payload, 0x…), 0x…) // label`: word `i` of the payload, its position written with at
    least 4 digits and its value with 64 (`Halo2VerifyingKey.sol:70`). -/
def KeyPlan.wordC (P : KeyPlan) (i : Nat) (label : String) : Cst :=
  .post 1 label (.expr (.builtin .mstore
    [.builtin .add [.var "payload", padded 4 (32 * i)], padded 64 (P.words.getD i 0)]))

/-- Word `i` with its comments. -/
def KeyPlan.labelC (P : KeyPlan) (i : Nat) (l : List String × String) : List Cst :=
  l.1.map (fun s => .trivia (.comment s)) ++ [P.wordC i l.2]

/-- The commitments of a section that starts at word `first`: for each, two comment lines that name
    it by its number, then its four words (`Halo2VerifyingKey.sol:72-89`). -/
def KeyPlan.commsC (P : KeyPlan) (first count : Nat) (vec : String)
    (comment : Nat → List String) : List Cst :=
  (List.range count).flatMap fun j =>
    (comment j).map (fun s => .trivia (.comment s)) ++
    g1Parts.mapIdx fun i part => P.wordC (first + 4 * j + i) s!"{vec}[{j}].{part}"

/-- **The constructor's code** (`Halo2VerifyingKey.sol:57-93`): put the invalid byte and the words
    in memory from `0x80` on, then return them. -/
def keyCode (P : KeyPlan) : List Cst :=
  let remark := fun (ls : List String) => ls.map fun s => Cst.trivia (.comment s)
  let hex := fun (n : Nat) => CExpr.lit n .hexEven
  let fixed := vkHeaderWords + P.quotientConsts + P.quotientProgram
  remark
    ["Runtime layout:",
     "  byte 0      : INVALID, so the payload cannot be executed",
     "  byte 1..end : generated VK payload copied by Halo2Verifier",
     "",
     "`runtime` includes the INVALID prefix; `payload` points to word",
     "zero of the verifier-key data described in the contract NatSpec."] ++
  [.letDecl ["runtime"] (some (hex lowStart)),
   .letDecl ["payload"] (some (.builtin .add [.var "runtime", hex 1])),
   .expr (.builtin .mstore8 [.var "runtime", hex 0xfe])] ++
  remark
    ["Header, base-point, and quotient-program words generated from",
     "VkPayloadLayout. The inline names on each mstore identify the",
     "exact slot in the rendered source."] ++
  (P.labels.mapIdx P.labelC).flatten ++
  P.commsC fixed P.fixedComms "fixed_comms" (fun j =>
    [s!"Fixed-column commitment {j}, stored as one",
     "EIP-2537 padded uncompressed G1 slot."]) ++
  P.commsC (fixed + 4 * P.fixedComms) P.permutationComms "permutation_comms" (fun j =>
    [s!"Permutation commitment {j}, also a 4-word",
     "EIP-2537 padded uncompressed G1 slot."]) ++
  [.trivia .blank] ++
  remark
    ["Return exactly the INVALID prefix plus the generated payload. The",
     "linked verifier pins this byte length and the resulting codehash."] ++
  [.expr (.builtin .ret [.var "runtime", hex (1 + 32 * P.size)])]

/-! ### The contract -/

/-- The licence, the compiler version, the documentation and the header
    (`Halo2VerifyingKey.sol:1-51`; deployed lines 1–51). -/
def keyBanner (name : String) : List SolLine :=
  fixedL
   ["// SPDX-License-Identifier: CC0-1.0",
   "",
   "pragma solidity ^0.8.24;",
   ""] ++
  docL 0
    ["@title Halo2 BLS12-381 verifying-key payload.",
     "@notice Contract whose deployed runtime is `INVALID || generated verifier-key payload`.",
     "@dev Byte 0 is an unconditional INVALID opcode so direct calls cannot execute payload bytes \
       as code. The linked verifier pins the full runtime by length/codehash and copies the \
       payload starting at byte 1.",
     "@dev The layout follows the verifier inputs derived from",
     "`midfall/proofs/src/plonk/mod.rs::VerifyingKey` and the transcript",
     "`vk.hash_into` behavior used by `midfall/proofs/src/plonk/verifier.rs`.",
     "",
     "Layout (in 32-byte words, big-endian). The header slots are generated from",
     "Rust's `VkHeaderLayout`; the byte offsets are absolute from the start of the",
     "VK payload, not from byte 0 of the runtime. Runtime byte 0 is the INVALID",
     "prefix; the verifier loads the payload via",
     "`extcodecopy(vk, VK_MPTR, 0x01, vk_payload_len)` and then references each",
     "slot by `VK_MPTR + i`.",
     "",
     "  word  0  : vk_digest                    (Fq, transcript_repr of the CS)",
     "  word  1  : num_instances",
     "  word  2  : k                            (log2 of the domain size)",
     "  word  3  : n_inv                        (1/n in Fr)",
     "  word  4  : omega                        (n-th primitive root of unity)",
     "  word  5  : omega_inv",
     "  word  6  : omega_inv_to_l               (omega_inv ^ |rotation_last|)",
     "  word  7  : has_accumulator              (0 or 1)",
     "  word  8  : acc_offset                   (instance index of the accumulator)",
     "  word  9  : num_acc_limbs",
     "  word 10  : num_acc_limb_bits",
     "  word 11  : quotient_manifest_hash       (canonical quotient certificate)",
     "  word 12..15 : G1_BASE                   (4 words, EIP-2537 padded)",
     "  word 16..23 : G2_BASE                   (8 words, EIP-2537 padded)",
     "  word 24..31 : NEG_S_G2_BASE             (8 words, EIP-2537 padded)",
     "  word 32..31 + Q_PAYLOAD      : quotient VM constants + packed bytecode",
     "  word 32 + Q_PAYLOAD ..       : fixed_comms (4 words each)",
     "  word 32 + Q_PAYLOAD + 4*N_FIXED ..",
     "                               : permutation_comms (4 words each)",
     "",
     "Notes:",
     "- `extcodehash` of this contract is pinned by the linked verifier via",
     "  `EXPECTED_VK_CODEHASH`, so any byte tweak is detected at deploy time.",
     "- The quotient identity interpreter's static program is stored in this",
     "  pinned VK runtime. The verifier reads it from memory after `extcodecopy`,",
     "  avoiding verifier-side PUSH32/mstore immediates while keeping the program",
     "  covered by `EXPECTED_VK_CODEHASH`. The header also stores the canonical",
     "  quotient certificate hash so generator-side identity order, selector",
     "  folds, execution choices, VM bytecode, and constant table are bound to the",
     "  generated verifier without changing the Fiat-Shamir transcript.",
     "- The midnight-proofs migration bakes the per-lookup chunk counts, trashcan",
     "  structure, and `num_simple_selectors` into the generated verifier code."] ++
  [.header name]

/-- **The key contract** (deployed lines 1–698). `solText` gives its text. -/
def keyLines (P : KeyPlan) : List SolLine :=
  keyBanner P.name ++
  docL 4
    ["@notice Deploy the verifying-key payload as this contract's runtime bytecode.",
     "@dev The constructor writes an INVALID byte followed by generated words into memory and \
       returns that prefixed runtime.",
     "@dev The transient construction buffer starts at `0x80`, preserving Solidity's reserved \
       memory words."] ++
  fixedL ["    constructor() {"] ++
  asmBlock false (keyCode P) ++
  fixedL ["    }", "}"]

end Midfall.Gen
