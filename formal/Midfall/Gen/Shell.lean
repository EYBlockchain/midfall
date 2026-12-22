import Midfall.Gen.Constants
import Midfall.Gen.ToCst
import Midfall.Ir.Blocks.Shell

/-!
# Midfall.Gen.Shell: the verifier contract around its main assembly block

## Purpose
Prints everything of the verifier contract that is not in the main assembly block: the licence and
compiler lines, the contract's documentation and header, the constants, the precompile probe, the
constructor, and `verifyProof` up to the first lines of the main block; then the three closing
braces. In the deployed contract these are lines 1–312 and 3493–3495. `shellLines` puts the main
block's tree between the two. Port of `templates/contracts/Halo2Verifier.sol` and the partials it
includes outside the assembly. Layer 3 (`Gen`) of SPEC §5.3.

**The shape of the text** (for the statement `PrintedText`, PLAN §3 decision 59). The contract is a
list of `SolLine`s: fixed lines; one line whose hole is the contract's name; the constants, each
with one hole, its value; and three assembly bodies, which are trees: the probe and the argument
guard, printed from the code of `Midfall.Ir.Blocks.Shell`, and the main block, an argument of
`shellLines`. Which lines there are depends on five choices, below, and on nothing else.

**What varies.** The contract's name, the constants (`Midfall.Gen.Constants`), three numbers of the
probe, and the choices made at generation:
* the key is a contract of its own (`Pins.vkCodehash`) or embedded;
* the quotient evaluator is a contract of its own (`Pins.quotient`) or in the verifier: with the
  previous choice, four constructors (`constructorLines`);
* the layout, `pin` or `raised`: the second has a guard before the probe (`guardPC`) and before the
  main block, and its addresses are higher;
* trace logs and gas checkpoints, which write logs: with either, `verifyProof` is not `view`
  (`verifyHead`).

## Main definitions
* `ShellPlan`: what the text depends on. `ShellPlan.ok`: the values its holes can hold.
* `bannerLines`, `probeLines`, `constructorLines`, `verifyDocLines`, `verifyHead`: the parts.
* `guardPC`: the layout guard, for the `raised` layout only.
* `mainIntro`: the comment the main assembly block starts with.
* `shellHead`, `shellTail`: the lines before and after the main block's body.
* `shellLines`: the whole contract, given the tree of the main block.

## Main statements
None (a program; tested by comparison with the generator's outputs).

## Proof strategy
Not applicable.

## Assumptions
None.

**Not covered.** An external quotient evaluator without its code hash
(`Constructors.sol:29`, `:75`): the generator refuses it (see `Midfall.Gen.Constants`). The quotient
evaluator's own contract (`templates/contracts/Halo2QuotientEvaluator.sol`) is another contract.
The generator always prints the name `Halo2Verifier`; the deployed name, `Halo2VerifierFee…B…`, was
put in afterwards, so the name is an input here.

## References
SPEC §9 ("Text"), §12. `proofs/solidity-verifier/templates/contracts/Halo2Verifier.sol` (128 lines),
`templates/partials/verifier/Constructors.sol` (92), `PrecompileSmoke.sol` (54), cited by line.
-/
set_option autoImplicit false

namespace Midfall.Gen
open Midfall.Ir

/-- **What the text around the main block depends on.** -/
structure ShellPlan where
  /-- The contract's name; the template's is `Halo2Verifier` (`Halo2Verifier.sol:36`). -/
  name : String
  /-- The circuit's sizes, which give the addresses. -/
  layout : LayoutPlan
  /-- The contracts this one is linked to. -/
  pins : Pins
  /-- Trace logs are printed (`trace`, `models.rs:422`). -/
  trace : Bool := false
  /-- Gas checkpoints are printed (`gas_checkpoints`, `models.rs:425`). -/
  gasCheckpoints : Bool := false
  /-- The constants of the direct quotient, after all others; none with the interpreter. -/
  quotientConsts : List SolConst := []
  deriving Repr

/-- **The values the holes can hold**: a name that is an identifier, and 256-bit words. With another
    value the text would not be the contract the record describes: a name with a newline adds lines,
    and a constant of more than 256 bits does not compile. The addresses are not checked: they are
    computed, and small. -/
def ShellPlan.ok (P : ShellPlan) : Bool :=
  solIdent P.name && P.pins.certHash < 2 ^ 256 && P.pins.vkCodehash.all (· < 2 ^ 256) &&
    P.pins.quotient.all fun q => q.1 < 2 ^ 256 && q.2 < 2 ^ 256

/-! ### Before the constants -/

/-- **Licence, compiler version, documentation and header** (`Halo2Verifier.sol:1-36`; deployed
    lines 1–36). Line 18, the empty one after "Differences vs …", has two slashes and not three: in
    the template too. -/
def bannerLines (name : String) : List SolLine :=
  fixedL
    ["// SPDX-License-Identifier: CC0-1.0",
     "pragma solidity ^0.8.24;",
     ""] ++
  docL 0
    ["@title Halo2 BLS12-381 KZG verifier.",
     "@notice Circuit-specialized verifier for Midfall/midnight-proofs Halo2",
     "proofs rendered by this repository's Rust generator.",
     "@dev This contract ports the verifier flow from",
     "`midfall/proofs/src/plonk/verifier.rs`, the Keccak transcript comments from",
     "`midfall/proofs/src/transcript/implementors.rs`, and the KZG multi-open",
     "comments from `midfall/proofs/src/poly/kzg/mod.rs`.",
     "@dev It is not a generic verifier. The proof layout, VK payload, quotient",
     "identity program, memory layout, and optional quotient evaluator are all",
     "generated for one `VerifyingKey<Fq, KZGCommitmentScheme<Bls12>>`.",
     "",
     "Halo2 KZG verifier for the BLS12-381 curve, midnight-proofs flavour.",
     "",
     "Differences vs the original BN254 / halo2 v0.4 template:"] ++
  fixedL ["//"] ++
  docL 0
    ["- BLS12-381 base field Fp is 381 bits and does not fit in a uint256.",
     "  Each Fp coord is encoded EIP-2537 padded (16 zero bytes + 48 bytes).",
     "  A G1 point is 128 bytes (4 words); a G2 point is 256 bytes (8).",
     "- Calldata carries G1 commitments in uncompressed EIP-2537 padded",
     "  form (4 words = 128 bytes per point: x_hi, x_lo, y_hi, y_lo). The",
     "  proof bytes produced by midnight-proofs prover are repacked off",
     "  chain (compressed -> uncompressed) before being passed to",
     "  `verifyProof`. The verifier hashes the uncompressed 128-byte form into",
     "  the transcript verbatim, matching `Hashable<Keccak256> for G1Projective::to_input`;",
     "  see `common_uncompressed_g1`.",
     "- Transcript `common` absorbs raw inputs in order. `squeeze` computes one",
     "  Keccak digest, resets the transcript buffer to that digest, then samples",
     "  by interpreting the digest as a big-endian integer modulo r.",
     "- Scalar inversion uses modexp(scalar, r-2, r).",
     "- Constructors run deployment-time smoke tests for MCOPY and the EIP-2537",
     "  precompiles using identity inputs. Compile with Solidity >=0.8.24 and",
     "  deploy only on chains/forks that support MCOPY and EIP-2537."] ++
  [.header name]

/-! ### The probe and the constructor -/

/-- **The layout guard of a layout** (`Midfall.Ir.layoutGuardPC`): none for `pin`. -/
def guardPC : Spec.LayoutMode → List PCode
  | .pin => []
  | .raised => layoutGuardPC (Spec.lowBase .raised)

/-- The probe's numbers for a memory map. -/
def LayoutPlan.probe (p : LayoutPlan) : ProbePlan where
  scratch := p.low
  msmScratch := p.selectorAccMptr
  msmTerms := p.smokeBytes / msmPairBytes

/-- **The function `require_eip2537_precompiles`** (the partial `PrecompileSmoke.sol`; deployed
    lines 197–249): its body is the probe, after the layout guard if the layout has one. Without the
    partial's first line, `probeFirst`. -/
def probeLines (p : LayoutPlan) : List SolLine :=
  docL 4
    ["@dev Exercises MCOPY and identity EIP-2537 inputs to catch incompatible chain/fork \
       configurations at deployment."] ++
  fixedL ["    function require_eip2537_precompiles() private view {"] ++
  asmBlock true (toCstL (guardPC p.mode ++ probePC p.probe 0)) ++
  fixedL ["    }"]

/-- The first line of the partial `PrecompileSmoke.sol`, already indented in the partial itself. -/
def probeFirst : String :=
  "    /// @notice Smoke-check the Cancun/EIP-2537 runtime features required by the verifier."

/-- `require(arg.code.length == … && arg.codehash == …, "msg");`: the contract at the address `arg`
    must have the code whose length and hash are the constants `EXPECTED_kind_LENGTH` and
    `EXPECTED_kind_CODEHASH` (`Constructors.sol:15-19`, `:24-28`, `:49-53`, `:70-74`). -/
def requirePinned (arg kind msg : String) : List SolLine :=
  fixedL
   ["        require(",
    "            " ++ arg ++ ".code.length == EXPECTED_" ++ kind ++ "_LENGTH",
    "                && " ++ arg ++ ".codehash == EXPECTED_" ++ kind ++ "_CODEHASH,",
    "            \"" ++ msg ++ "\"",
    "        );"]

/-- The call of the probe, the first thing every constructor does. -/
def callProbe : SolLine := .fixed "        require_eip2537_precompiles();"

/-- **The constructor** (the partial `Constructors.sol`; deployed lines 251–266): it runs the probe,
    checks the code of each contract the verifier is linked to, and stores its address. One text for
    each of the four combinations of a separate key and a separate quotient evaluator, all of them
    fixed; the deployed contract has the second. Without the partial's first line, which is empty
    because the partial starts with a tag that trims (see `includeAt`). -/
def constructorLines (separateKey separateQuotient : Bool) : List SolLine :=
  match separateKey, separateQuotient with
  | true, true =>      -- `Constructors.sol:5-39`
      docL 4
        ["@notice Create a verifier pinned to a verifying key and quotient evaluator.",
         "@dev Checks MCOPY/EIP-2537 availability and verifies both dependency runtimes before \
           storing their addresses.",
         "@param authorizedVk Address of the generated `Halo2VerifyingKey` runtime.",
         "@param authorizedQuotient Address of the generated `Halo2QuotientEvaluator` runtime."] ++
      fixedL ["    constructor(address authorizedVk, address authorizedQuotient) {"] ++
      cmtL 8
        ["Verifier correctness depends on chain support for MCOPY and the",
         "BLS12-381 precompiles; fail deployment before pinning dependencies."] ++
      [callProbe] ++
      cmtL 8
        ["Pin the generated VK runtime exactly. The verifier later repeats the",
         "codehash/length check before copying the VK payload for a proof."] ++
      requirePinned "authorizedVk" "VK" "invalid vk" ++
      cmtL 8
        ["The split evaluator contains generated verifier logic, not a generic",
         "library. Pin it with the same strictness as the verifying key."] ++
      requirePinned "authorizedQuotient" "QUOTIENT" "invalid quotient" ++
      cmtL 8
        ["Store the already-validated dependency addresses for proof-time",
         "memory loading and quotient reconstruction."] ++
      fixedL
        ["        AUTHORIZED_VK = authorizedVk;",
         "        AUTHORIZED_QUOTIENT = authorizedQuotient;",
         "    }"]
  | true, false =>     -- `Constructors.sol:41-55`, the deployed one
      docL 4
        ["@notice Create a verifier pinned to a generated verifying key.",
         "@dev Checks MCOPY/EIP-2537 availability and verifies the VK runtime before storing its \
           address.",
         "@param authorizedVk Address of the generated `Halo2VerifyingKey` runtime."] ++
      fixedL ["    constructor(address authorizedVk) {"] ++
      cmtL 8
        ["Embedded quotient path: only the external VK runtime needs to be",
         "pinned, but the runtime opcode/precompile prerequisites are still",
         "mandatory."] ++
      [callProbe] ++
      requirePinned "authorizedVk" "VK" "invalid vk" ++
      fixedL
        ["        AUTHORIZED_VK = authorizedVk;",
         "    }"]
  | false, true =>     -- `Constructors.sol:60-82`
      docL 4
        ["@notice Create a verifier pinned to a quotient evaluator.",
         "@dev Used when the VK is embedded in the verifier but quotient reconstruction is split \
           out.",
         "@param authorizedQuotient Address of the generated `Halo2QuotientEvaluator` runtime."] ++
      fixedL ["    constructor(address authorizedQuotient) {"] ++
      cmtL 8
        ["Embedded VK path: the verifier bytecode carries the VK payload, but",
         "the runtime prerequisites and external quotient evaluator still",
         "need to be checked before storing the dependency address."] ++
      [callProbe] ++
      requirePinned "authorizedQuotient" "QUOTIENT" "invalid quotient" ++
      fixedL
        ["        AUTHORIZED_QUOTIENT = authorizedQuotient;",
         "    }"]
  | false, false =>    -- `Constructors.sol:84-90`
      docL 4
        ["@notice Create a verifier with embedded verifier data.",
         "@dev Checks MCOPY/EIP-2537 availability at deployment."] ++
      fixedL ["    constructor() {"] ++
      cmtL 8
        ["Fully embedded verifier: no external generated dependency exists,",
         "so deployment only checks runtime opcode/precompile availability."] ++
      [callProbe,
       .fixed "    }"]

/-! ### `verifyProof` -/

/-- The documentation of `verifyProof` (`Halo2Verifier.sol:43-62`; deployed lines 268–287). It names
    the address where generated scratch starts, `low`. -/
def verifyDocLines (low : Nat) : List SolLine :=
  docL 4
    ["@notice Verify a Halo2/Midfall proof for the generated verifying key.",
     "@dev This checks only that `proof` verifies for the supplied public",
     "`instances` under this pinned VK/protocol. Application contracts must",
     "bind the meaning of those instances separately: state roots, program",
     "identifiers, expected IVC outputs, chain/domain separation, and any",
     "protocol-specific authorization are outside this raw verifier ABI.",
     "@dev Production renders are success-or-revert: accepted proofs return",
     "`true`, while malformed calldata, invalid proof material, failed",
     "precompiles, or mismatched pinned dependency code revert. Trace and gas",
     "renders keep the same failure policy.",
     "@dev The generated verifier uses absolute Yul memory addresses instead",
     "of Solidity's free-memory pointer, but generated scratch starts at",
     "`" ++ NumFmt.show low .hexEven ++
       "` so Solidity's reserved memory prefix is preserved. The main",
     "assembly block remains terminal: accepted proofs return from assembly",
     "and all rejected inputs revert. Do not inline this body into Solidity",
     "code that continues executing after verification without reviewing the",
     "memory strategy; see `docs/MEMORY_LAYOUT.md`.",
     "@param proof Solidity-facing proof bytes, with G1 elements repacked into EIP-2537 padded \
       uncompressed form.",
     "@param instances Public instance scalars encoded as canonical BLS12-381 scalar-field words.",
     "@return Always `true` for accepted proofs; invalid proofs revert instead of returning \
       `false`."]

/-- **The head of `verifyProof`** (`Halo2Verifier.sol:63-94`; deployed lines 288–307): the
    signature, not `view` when the code writes logs; the argument guard; and the addresses of the
    linked contracts, copied to variables because assembly cannot read an immutable by its name. The
    guard's closing brace is followed by no blank line although the template has one: the next tag
    trims it. -/
def verifyHead (P : ShellPlan) : List SolLine :=
  fixedL
    ["    function verifyProof(",
     "        bytes calldata proof,",
     "        uint256[] calldata instances",
     if P.trace || P.gasCheckpoints then "    ) external returns (bool) {"
     else "    ) external view returns (bool) {"] ++
  cmtL 8
    ["Cheap ABI-shape guard before any generated memory work:",
     "  - proof head must point at the bytes payload;",
     "  - instances head must point at the generated instance array.",
     "",
     "The verifier below is a hand-rolled calldata parser. Failing here",
     "keeps malformed dynamic-argument layouts from being interpreted as a",
     "valid Midfall proof stream."] ++
  asmBlock true (toCstL (abiGuardPC P.layout.numInstanceCptr)) ++
  whenL P.pins.vkCodehash.isSome
    (cmtL 8
      ["Non-embedded renders pin the VK by address and codehash. The Yul",
       "loader rechecks the runtime before every proof and copies the",
       "INVALID-prefixed payload into VK_MPTR."] ++
     fixedL ["        address vk = AUTHORIZED_VK;"]) ++
  whenL P.pins.quotient.isSome
    (cmtL 8
      ["Split quotient renders delegate the scalar-side identity numerator",
       "reconstruction to a separately deployed generated evaluator."] ++
     fixedL ["        address quotientEvaluator = AUTHORIZED_QUOTIENT;"])

/-- The comment the main assembly block starts with (`Halo2Verifier.sol:96-99`; deployed lines
    309–312). It is inside the block, so it is part of the block's tree. It names the address where
    generated scratch starts, `low`. -/
def mainIntro (low : Nat) : List Cst :=
  ["This block owns the call-frame memory and remains terminal.",
   "Generated scratch starts at TRANSCRIPT_MPTR (" ++ NumFmt.show low .hexEven ++ "), preserving",
   "Solidity's reserved scratch, free-memory-pointer, and zero-slot",
   "words. See docs/MEMORY_LAYOUT.md."].map fun s => .trivia (.comment s)

/-! ### The contract -/

/-- **The constants of the direct quotient**, after three comment lines; nothing if there are none
    (Rust `solidity_constants`, `quotient_numerator/direct/emit.rs`). -/
def quotientConstLines (cs : List SolConst) : List SolLine :=
  whenL (!cs.isEmpty) (cmtL 4
    ["----------------------------------------------------------------------",
     "Direct quotient section layout (QuotientLowering::Direct).",
     "----------------------------------------------------------------------"] ++ cs.map .const)

/-- **The lines before the main assembly block** (deployed lines 1–307). -/
def shellHead (P : ShellPlan) : List SolLine :=
  bannerLines P.name ++
  includeAt 4 "" (constLines P.layout P.pins) ++ quotientConstLines P.quotientConsts ++
  [blankLine] ++
  includeAt 4 probeFirst (probeLines P.layout) ++ [blankLine] ++
  includeAt 4 "" (constructorLines P.pins.vkCodehash.isSome P.pins.quotient.isSome) ++
  [blankLine] ++
  verifyDocLines P.layout.low ++
  verifyHead P

/-- **The lines after the main assembly block** (`Halo2Verifier.sol:127-128`; deployed lines
    3494–3495): the closing braces of `verifyProof` and of the contract. -/
def shellTail : List SolLine := fixedL ["    }", "}"]

/-- **The whole verifier contract**, given the tree of its main assembly block from the banner of
    the helpers on (deployed lines 313–3492). `solText` gives its text, and `constTable` what its
    names stand for. -/
def shellLines (P : ShellPlan) (main : List Cst) : List SolLine :=
  shellHead P ++ asmBlock true (mainIntro P.layout.low ++ main) ++ shellTail

end Midfall.Gen
