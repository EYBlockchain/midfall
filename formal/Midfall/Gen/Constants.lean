import Midfall.Gen.SolText
import Midfall.Gen.MemoryMap
import Midfall.Ir.Helpers

/-!
# Midfall.Gen.Constants: the constants of the verifier contract

## Purpose
Prints the first section of the verifier contract: the pinned addresses of the contracts it is
linked to, what their code must be, and the memory map as named constants (deployed lines 37–195,
template `partials/verifier/Constants.sol`). The addresses are computed by `Midfall.Gen.LayoutPlan`.
The assembly refers to these names; its trees carry the value beside the name (`NumFmt.name`), and
`constTable (constLines p h)` gives the names and values this section declares, so that the two can
be compared. Layer 3 (`Gen`) of SPEC §5.3.

Each line is fixed text or a constant with one hole, its value (`SolLine`). The names, their order,
their alignment and the comments are the template's.

**Which lines depend on the build.** All the memory-map constants are printed in every build. Two
groups are conditional, and both concern a linked contract:
* the key (`Pins.vkCodehash`): `AUTHORIZED_VK`, `EXPECTED_VK_PAYLOAD_LENGTH`, `EXPECTED_VK_LENGTH`,
  `EXPECTED_VK_CODEHASH_WORD`, `EXPECTED_VK_CODEHASH`, absent when the key is embedded in the
  verifier;
* the quotient evaluator (`Pins.quotient`): `AUTHORIZED_QUOTIENT`, `EXPECTED_QUOTIENT_LENGTH`,
  `EXPECTED_QUOTIENT_CODEHASH_WORD`, `EXPECTED_QUOTIENT_CODEHASH`, absent when the interpreter is in
  the verifier (the deployed contract).

**Constants no code reads.** The template prints a name whether it is used or not. The deployed
verifier declares `CHALLENGE_MPTR`, `Q_COM_MPTR`, `G1_IDENTITY_MPTR`, `QUOTIENT_RETURN_MPTR` and
`TRACE_U256_MPTR` and never reads them.

## Main definitions
* `Pins`: what the contract knows of the contracts it is linked to.
* `pinLines`, `cursorLines`, `keyMapLines`, `slotLines`, `windowLines`, `commsLines`,
  `modulusLines`: the section, group by group.
* `constLines`: the section.

## Main statements
None (a program; tested by comparison with the generator's outputs).

## Proof strategy
Not applicable.

## Assumptions
None.

**Not covered.** The template branch where the evaluator is external and its code hash is not known
(`Constants.sol:36-37`, the inner `None`): `generate_verifier_from_plan` refuses such a build
(`artifacts.rs:86-90`), so `Pins.quotient` carries the length and the hash together.

## References
SPEC §9 ("Text"). `proofs/solidity-verifier/templates/partials/verifier/Constants.sol` (177 lines),
cited below by line; `src/lowering/artifacts.rs:73-260` (the values passed to the template).
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall.Ir

/-- **What the contract knows of the contracts it is linked to.** Hashes are inputs here: nothing in
    this file computes one. -/
structure Pins where
  /-- The hash of the key contract's runtime code, or `none` when the key's payload is embedded in
      the verifier (`expected_vk_codehash`, `artifacts.rs:100-103`: present exactly when the key is
      separate). -/
  vkCodehash : Option Nat
  /-- The hash of the quotient certificate, which the key's header must hold
      (`expected_quotient_certificate_hash`, `artifacts.rs:248-250`). -/
  certHash : Nat
  /-- The length in bytes and the hash of the quotient evaluator's runtime code, or `none` when the
      interpreter is in the verifier (`expected_quotient_len` and `expected_quotient_codehash`,
      `artifacts.rs:105-107`). -/
  quotient : Option (Nat × Nat) := none
  deriving Repr

/-- Comment lines of the section, `// s` four spaces in. -/
def remarks (ls : List String) : List SolLine := cmtL 4 ls
/-- A constant whose value is an address, the name right-aligned to `w`. -/
def addr (w : Nat) (name : String) (v : Nat) : SolLine := .const { width := w, name, val := v }
/-- The same for the address of a point, whose size the template recalls at the end of the line. -/
def addr4 (w : Nat) (name : String) (v : Nat) : SolLine :=
  .const { width := w, name, val := v, trail := "   // 4 words" }
/-- A constant whose value is a 256-bit word, written with all its 64 digits. -/
def word64 (name : String) (v : Nat) : SolLine :=
  .const { width := 0, name, val := v, fmt := .padded 64 }
/-- A constant whose value is a length in bytes, written in decimal. -/
def decimal (name : String) (v : Nat) : SolLine :=
  .const { width := 0, name, val := v, fmt := .dec }

/-! ### The section, group by group -/

/-- **The linked contracts** (`Constants.sol:1-34`; deployed lines 37–51): the key's address and
    what its code must be, when it is a contract of its own; the certificate hash; the same as for
    the key for an external quotient evaluator. The partial's first line, not here, is empty (see
    `includeAt`). -/
def pinLines (p : LayoutPlan) (h : Pins) : List SolLine :=
  (match h.vkCodehash with
   | some vk =>
       docL 4
         ["@notice Verifying-key contract address authorized for this verifier.",
          "@dev The runtime length and codehash are pinned by generated constants and checked at \
            construction time."] ++
       [.fixed "    address public immutable AUTHORIZED_VK;"] ++
       remarks
         ["Expected VK runtime metadata. The deployed VK runtime is",
          "INVALID || payload, hence EXPECTED_VK_LENGTH is one byte longer than",
          "EXPECTED_VK_PAYLOAD_LENGTH."] ++
       [decimal "EXPECTED_VK_PAYLOAD_LENGTH" (32 * p.payloadWords),
        decimal "EXPECTED_VK_LENGTH" (32 * p.payloadWords + 1),
        word64 "EXPECTED_VK_CODEHASH_WORD" vk,
        .fixed "    bytes32 internal constant EXPECTED_VK_CODEHASH = \
          bytes32(EXPECTED_VK_CODEHASH_WORD);"]
   | none => []) ++
  [blankLine] ++
  remarks
    ["Expected quotient certificate hash. The verifier checks this against the",
     "VK header after loading but never absorbs it into the transcript."] ++
  [word64 "EXPECTED_QUOTIENT_CERTIFICATE_HASH_WORD" h.certHash] ++
  match h.quotient with
  | some (len, hash) =>
      docL 4
        ["@notice Quotient evaluator contract authorized for split quotient reconstruction.",
         "@dev The evaluator returns the linearization expected scalar and selector buckets; its \
           runtime may be pinned by generated constants."] ++
      [.fixed "    address public immutable AUTHORIZED_QUOTIENT;"] ++
      remarks
        ["Expected split evaluator runtime metadata. It is checked at deployment",
         "and again immediately before each external quotient reconstruction."] ++
      [decimal "EXPECTED_QUOTIENT_LENGTH" len,
       word64 "EXPECTED_QUOTIENT_CODEHASH_WORD" hash,
       .fixed "    bytes32 internal constant EXPECTED_QUOTIENT_CODEHASH = \
         bytes32(EXPECTED_QUOTIENT_CODEHASH_WORD);"]
  | none => []

/-- **Where the arguments and the low scratch are** (`Constants.sol:35-46`; deployed lines 52–63).
    The two calldata positions after the proof go through the filter `hex_padded(2)`, not `hex`:
    with an odd number of digits they are written without the leading zero every other address has
    (`0x344`, not `0x0344`). -/
def cursorLines (p : LayoutPlan) : List SolLine :=
  let cptr := fun (name : String) (v : Nat) =>
    SolLine.const { width := 17, name, val := v, fmt := .padded 2 }
  [blankLine] ++
  remarks
    ["Solidity ABI calldata cursors. The generated verifier accepts exactly",
     "verifyProof(bytes proof, uint256[] instances), then parses the `proof`",
     "bytes itself in the same order as the Rust verifier transcript."] ++
  [addr 17 "PROOF_LEN_CPTR" (proofCptr - 32),
   addr 17 "PROOF_CPTR" proofCptr,
   cptr "NUM_INSTANCE_CPTR" p.numInstanceCptr,
   cptr "INSTANCE_CPTR" p.instanceCptr] ++
  remarks
    ["First general-purpose memory words reserved by the generated verifier.",
     "RETURN_MPTR is a single word set to 1 on success."] ++
  [addr 18 "TRANSCRIPT_MPTR" p.low,
   addr 18 "RETURN_MPTR" p.low]

/-- A rule across a comment. -/
def dashes : String := "----------------------------------------------------------------------"

/-- **The key's payload** (`Constants.sol:47-71`; deployed lines 64–88): the address of each field
    of the header, and of the first word after the payload. -/
def keyMapLines (p : LayoutPlan) : List SolLine :=
  [blankLine] ++
  remarks
    [dashes,
     "Verifying-key memory map. The VK header lives at VK_MPTR, followed",
     "by the quotient VM payload and commitments. After the full VK",
     "runtime comes the challenge slots (challenge_mptr..) and the",
     "per-stage scratch (theta_mptr..).",
     dashes] ++
  [addr 22 "VK_MPTR" p.vkMptr,
   addr 22 "VK_DIGEST_MPTR" (p.vkSlot .digest),
   addr 22 "NUM_INSTANCES_MPTR" (p.vkSlot .numInstances),
   addr 22 "K_MPTR" (p.vkSlot .k),
   addr 22 "N_INV_MPTR" (p.vkSlot .nInv),
   addr 22 "OMEGA_MPTR" (p.vkSlot .omega),
   addr 22 "OMEGA_INV_MPTR" (p.vkSlot .omegaInv),
   addr 22 "OMEGA_INV_TO_L_MPTR" (p.vkSlot .omegaInvToL),
   addr 22 "HAS_ACCUMULATOR_MPTR" (p.vkSlot .hasAccumulator),
   addr 22 "ACC_OFFSET_MPTR" (p.vkSlot .accOffset),
   addr 22 "NUM_ACC_LIMBS_MPTR" (p.vkSlot .numAccLimbs),
   addr 22 "NUM_ACC_LIMB_BITS_MPTR" (p.vkSlot .numAccLimbBits),
   addr 30 "QUOTIENT_CERTIFICATE_HASH_MPTR" (p.vkSlot .certHash),
   addr 23 "G1_BASE_MPTR" (p.vkSlot .g1),
   addr 23 "G2_BASE_MPTR" (p.vkSlot .g2),
   addr 23 "NEG_S_G2_BASE_MPTR" (p.vkSlot .negSG2),
   blankLine,
   addr 14 "CHALLENGE_MPTR" p.challengeMptr]

/-- **The slots counted from `THETA_MPTR`** (`Constants.sol:72-112`; deployed lines 89–129): the
    challenges in the order they are squeezed, then the points and scalars the blocks pass on. -/
def slotLines (p : LayoutPlan) : List SolLine :=
  [blankLine] ++
  remarks
    ["Challenge layout. Squeeze order in midnight-proofs:",
     "  user_phase challenges (variable count)",
     "  theta -> beta, gamma -> trash_challenge -> y -> x ->",
     "  x1, x2 -> x3 -> x4"] ++
  [addr 21 "THETA_MPTR" (p.slot .theta),
   addr 21 "BETA_MPTR" (p.slot .beta),
   addr 21 "GAMMA_MPTR" (p.slot .gamma),
   addr 20 "TRASH_CHALLENGE_MPTR" (p.slot .trash),
   addr 21 "Y_MPTR" (p.slot .y),
   addr 21 "X_MPTR" (p.slot .x),
   addr 21 "X1_MPTR" (p.slot .x1),
   addr 21 "X2_MPTR" (p.slot .x2),
   addr 21 "X3_MPTR" (p.slot .x3),
   addr 21 "X4_MPTR" (p.slot .x4),
   blankLine] ++
  remarks ["Batch-open commitments live in 4-word EIP-2537 padded slots."] ++
  [addr 22 "F_COM_MPTR" (p.slot .fCom),
   addr 22 "PI_MPTR" (p.slot .pi),
   blankLine] ++
  remarks ["Accumulator (KZG IVC)."] ++
  [addr 21 "ACC_LHS_MPTR" (p.slot .accLhs),
   addr 21 "ACC_RHS_MPTR" (p.slot .accRhs),
   blankLine] ++
  remarks ["Lagrange / linearization scratch."] ++
  [addr 21 "X_N_MPTR" (p.slot .xN),
   addr 21 "X_N_MINUS_1_INV_MPTR" (p.slot .xNMinus1Inv),
   addr 21 "L_LAST_MPTR" (p.slot .lLast),
   addr 21 "L_BLIND_MPTR" (p.slot .lBlind),
   addr 21 "L_0_MPTR" (p.slot .l0),
   addr 22 "INSTANCE_EVAL_MPTR" (p.slot .instanceEval)] ++
  remarks
    ["Legacy name: this is not h(x). It stores the expected opening",
     "scalar for the linearized commitment, i.e. the negated y-batched",
     "identity numerator reconstructed from the alleged evals at x."] ++
  [addr 22 "QUOTIENT_EVAL_MPTR" (p.slot .quotientEval),
   addr4 21 "QUOTIENT_MPTR" (p.slot .quotient),
   addr 22 "F_EVAL_MPTR" (p.slot .fEval),
   addr 22 "V_MPTR" (p.slot .v),
   addr4 22 "FINAL_COM_MPTR" (p.slot .finalCom),
   addr4 21 "PAIRING_LHS_MPTR" (p.slot .pairingLhs),
   addr4 21 "PAIRING_RHS_MPTR" (p.slot .pairingRhs)]

/-- **The opening's windows, the evaluations and the scratch after the commitments**
    (`Constants.sol:113-144`; deployed lines 130–161). -/
def windowLines (p : LayoutPlan) : List SolLine :=
  [blankLine] ++
  remarks ["Multi-prepare scratch (sized at codegen time)."] ++
  [addr 21 "ROT_POINTS_MPTR" (p.window .rotPoints),
   addr 20 "X1_POWERS_MPTR" (p.window .x1Powers)] ++
  remarks
    ["Q_COM materialization is currently fused into the final MSM scratch,",
     "so this marker intentionally aliases Q_EVAL_SET_MPTR and has zero",
     "reserved capacity until a future emitter starts writing Q_COM_MPTR."] ++
  [addr 21 "Q_COM_MPTR" (p.window .qCom),
   addr 20 "Q_EVAL_SET_MPTR" (p.window .qEvalSet),
   blankLine] ++
  remarks
    ["Q_EVAL_CPTR is set at runtime once the verifier reaches the q_evals",
     "block of the proof; we keep it as a memory slot for symmetry."] ++
  [addr 24 "Q_EVAL_CPTR_MPTR" (p.window .qEvalCptr),
   blankLine] ++
  remarks
    ["Reserved 4-word slot for the G1 identity (point at infinity) in",
     "EIP-2537 padded form. EVM memory is zero-initialised, and we",
     "never write to this region, so the four `mload`s below produce",
     "0,0,0,0 which is exactly the identity encoding the EIP-2537",
     "ec_add / ec_mul precompiles accept."] ++
  [addr 22 "G1_IDENTITY_MPTR" (p.window .g1Identity),
   blankLine] ++
  remarks
    ["Decoded polynomial-eval buffer (Optimisation H3). The off-chain",
     "Solidity proof shim rewrites proof scalars into canonical BE words,",
     "so `calldataload` gives the field element directly. The transcript-",
     "side `evaluations` loop range-checks and spills that value here so",
     "downstream eval references (gate evaluator + PCS q_eval Horner)",
     "become 3-gas `mload(...)` instead of calldata reads."] ++
  [addr 23 "REVERSED_EVALS_MPTR" p.evalsMptr,
   addr 22 "SELECTOR_ACC_MPTR" p.selectorAccMptr,
   addr 22 "QUOTIENT_RETURN_MPTR" p.low,
   addr 23 "BATCH_INV_SCRATCH_MPTR" p.selectorAccMptr,
   addr 22 "TRACE_U256_MPTR" p.traceMptr]

/-- **The commitments by kind** (`Constants.sol:145-167`; deployed lines 162–184): one base for each
    kind, in the order they are stored. -/
def commsLines (p : LayoutPlan) : List SolLine :=
  [blankLine] ++
  remarks
    [dashes,
     "Per-category bases for EIP-2537 padded G1 commitments. The proof",
     "calldata carries 128-byte uncompressed/padded G1s after the off-chain",
     "proof shim repacks midnight-proofs' native compressed stream; this",
     "region stores the 4-word slots used by PCS / quotient-fold sections.",
     "",
     "Cumulative offsets (in words from `comms_mptr_base`):",
     "  ADVICE_COMMS_MPTR_BASE          + 0",
     "  LOOKUP_M_COMMS_MPTR_BASE        + 4*total_advices",
     "  PERM_Z_COMMS_MPTR_BASE          + 4*total_advices + 4*num_lookups",
     "  LOOKUP_HELPER_COMMS_MPTR_BASE   + ... + 4*num_permutation_zs",
     "  LOOKUP_Z_COMMS_MPTR_BASE        + ... + 4*lookup_helper_chunks_total",
     "  TRASHCAN_COMMS_MPTR_BASE        + ... + 4*num_lookups",
     "  QUOTIENT_LIMB_COMMS_MPTR_BASE   + ... + 4*num_trashcans",
     dashes] ++
  [addr 30 "ADVICE_COMMS_MPTR_BASE" p.commsBase,
   addr 30 "LOOKUP_M_COMMS_MPTR_BASE" p.lookupMBase,
   addr 30 "PERM_Z_COMMS_MPTR_BASE" p.permZBase,
   addr 30 "LOOKUP_HELPER_COMMS_MPTR_BASE" p.lookupHelperBase,
   addr 30 "LOOKUP_Z_COMMS_MPTR_BASE" p.lookupZBase,
   addr 28 "TRASHCAN_COMMS_MPTR_BASE" p.trashcanBase,
   addr 29 "QUOTIENT_LIMB_COMMS_MPTR_BASE" p.quotientLimbBase]

/-- **The two field moduli** (`Constants.sol:168-177`; deployed lines 185–194). Fixed text in the
    template, the same in every contract; here the values are those of `Midfall.Ir.Helpers`, with
    which the helpers that use them are proved. -/
def modulusLines : List SolLine :=
  let modulus := fun (name : String) (after v : Nat) =>
    SolLine.const { width := 0, name, val := v, fmt := .padded 64, after }
  [blankLine] ++
  remarks
    ["BLS12-381 scalar-field modulus, used for transcript challenges and all",
     "Halo2 verifier arithmetic."] ++
  [modulus "FR_MODULUS" 8 frMod,
   blankLine] ++
  remarks
    ["BLS12-381 Fp modulus minus one, split like an EIP-2537 coordinate:",
     "high word = 16 zero bytes || top 16 coordinate bytes, low word =",
     "bottom 32 coordinate bytes."] ++
  [modulus "BLS_P_HI" 13 bPHi,
   modulus "BLS_P_MINUS_ONE_LO" 3 bPLo]

/-! ### The section -/

/-- **The section**, in the order of the template: the partial `Constants.sol` without its first
    line, which is empty because the partial starts with a tag that trims. -/
def constLines (p : LayoutPlan) (h : Pins) : List SolLine :=
  pinLines p h ++ cursorLines p ++ keyMapLines p ++ slotLines p ++ windowLines p ++ commsLines p ++
    modulusLines

end Midfall.Gen
