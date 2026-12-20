import Midfall.Generator.Contracts

/-! The production evaluator interpolates its stream guard at a single
fixed site. No substitution traverses generated Yul or template fields. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Evaluator.Template
open Midfall Midfall.Generator

def beginFile : String :=
  "// SPDX-License-Identifier: CC0-1.0\n// Pinned to match the verifier, so both halves of a deployment are provably\n// built by one toolchain. (This contract's runtime is pure returned data, so\n// its codehash is compiler-independent -- the pin is for the pair, not for it.)\npragma solidity 0.8.30;\n\n/// @title Split Halo2 quotient numerator evaluator.\n/// @notice Reconstructs the scalar side of the linearization query for a generated verifier.\n/// @dev This is the split-out implementation of the expensive\n/// `partially_evaluate_identities` / `compute_linearization_commitment` side\n/// from the Midfall Rust verifier:\n/// - `midfall/proofs/src/plonk/mod.rs::partially_evaluate_identities`\n/// - `midfall/proofs/src/plonk/linearization/verifier.rs::compute_linearization_commitment`\n/// - `midfall/proofs/src/plonk/{permutation,logup,trash}.rs`\n/// @dev The main verifier has already parsed calldata, checked proof scalar\n/// ranges, sampled Fiat-Shamir challenges, loaded the VK payload, and computed\n/// local Lagrange/public-input values before making the staticcall.\n///\n/// Instead of receiving structured Solidity arguments, the evaluator receives\n/// the verifier's memory frame as raw calldata:\n///\n///   calldata[0..QUOTIENT_FRAME_LEN)\n///      == memory[QUOTIENT_FRAME_BASE..QUOTIENT_FRAME_BASE+QUOTIENT_FRAME_LEN)\n///\n/// The fallback copies that frame back into the same generated memory\n/// addresses. All constants below are therefore memory addresses inside that\n/// copied frame, not ABI offsets.\n///\n/// Output is a compact fixed frame consumed by Halo2Verifier:\n///\n///   word 0: QUOTIENT_MAGIC, a generated version/magic guard\n///   word 1: linearization_expected_eval\n///   word 2..: simple-selector accumulator scalars\n///\n/// This contract reconstructs the Rust verifier's y-batched identity numerator\n/// nu_y(x) and returns the linearization expected scalar -nu_y(x). It does not\n/// evaluate or trust a quotient scalar h(x).\n///\n/// The quotient limb commitments are handled by Halo2Verifier on the commitment\n/// side as (1 - x^n) * sum_i x_split^i * Q_i. That is why this scalar side is\n/// -nu_y(x), not h(x) = nu_y(x) / (x^n - 1).\n///\n/// See docs/QUOTIENT_NUMERATOR_EVALUATOR.md for the full Rust/Solidity mapping.\ncontract Halo2QuotientEvaluator {\n"

def modulus : String :=
  "    // BLS12-381 scalar field modulus. All arithmetic in this contract is over\n    // Fr and uses addmod/mulmod with this modulus.\n    uint256 internal constant FR_MODULUS =\n        0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001;\n\n"

def columns (ctx : EvaluatorCtx) : String :=
  "    // Start of the copied verifier-key payload in memory. The VK payload also\n    // carries the compact quotient VM constant/program tables used by the\n    // included numerator block.\n    uint256 internal constant                VK_MPTR = " ++
  printPtr ctx.vkMptr.value ++
  ";\n\n    // Fiat-Shamir challenge slots. Halo2Verifier sampled these in transcript\n    // order before the external call. The evaluator only reads them.\n    uint256 internal constant        CHALLENGE_MPTR = " ++
  printPtr ctx.challengeMptr.value ++
  ";\n    uint256 internal constant            THETA_MPTR = " ++
  printPtr ctx.thetaMptr.value ++
  ";\n    uint256 internal constant             BETA_MPTR = " ++
  printPtr ctx.betaMptr.value ++
  ";\n    uint256 internal constant            GAMMA_MPTR = " ++
  printPtr ctx.gammaMptr.value ++
  ";\n    uint256 internal constant TRASH_CHALLENGE_MPTR = " ++
  printPtr ctx.trashChallengeMptr.value ++
  ";\n    uint256 internal constant                Y_MPTR = " ++
  printPtr ctx.yMptr.value ++
  ";\n    uint256 internal constant                X_MPTR = " ++
  printPtr ctx.xMptr.value ++
  ";\n    uint256 internal constant               X1_MPTR = " ++
  printPtr ctx.x1Mptr.value ++
  ";\n    uint256 internal constant               X2_MPTR = " ++
  printPtr ctx.x2Mptr.value ++
  ";\n    uint256 internal constant               X3_MPTR = " ++
  printPtr ctx.x3Mptr.value ++
  ";\n    uint256 internal constant               X4_MPTR = " ++
  printPtr ctx.x4Mptr.value ++
  ";\n\n    // Common polynomial values at x. Halo2Verifier computes these once after\n    // sampling x and places them in the frame so the numerator block can share\n    // the exact Rust verifier inputs.\n    uint256 internal constant              X_N_MPTR = " ++
  printPtr ctx.xNMptr.value ++
  ";\n    uint256 internal constant  X_N_MINUS_1_INV_MPTR = " ++
  printPtr ctx.xNMinus1InvMptr.value ++
  ";\n    uint256 internal constant           L_LAST_MPTR = " ++
  printPtr ctx.lLastMptr.value ++
  ";\n    uint256 internal constant          L_BLIND_MPTR = " ++
  printPtr ctx.lBlindMptr.value ++
  ";\n    uint256 internal constant              L_0_MPTR = " ++
  printPtr ctx.l0Mptr.value ++
  ";\n    uint256 internal constant     INSTANCE_EVAL_MPTR = " ++
  printPtr ctx.instanceEvalMptr.value ++
  ";\n    uint256 internal constant     QUOTIENT_EVAL_MPTR = " ++
  printPtr ctx.quotientEvalMptr.value ++
  ";\n\n    // Proof evaluation table. Values are already decoded as canonical Fr words\n    // by Halo2Verifier. The generated numerator code indexes this table by the\n    // same query order as the Rust verifier.\n    uint256 internal constant     REVERSED_EVALS_MPTR = " ++
  printPtr ctx.reversedEvalsMptr.value ++
  ";\n\n    // Scratch/output region for simple-selector linearization accumulators.\n    // The numerator block writes one bucket per simple selector, then the\n    // fallback copies those buckets into the compact return frame.\n    uint256 internal constant      SELECTOR_ACC_MPTR = " ++
  hexFilter ctx.selectorAccMptr ++
  ";\n    // Callee-local scratch for trace hooks. Trace-enabled verifier builds call\n    // this evaluator with CALL so quotient identity logs can be compared with\n    // the native Rust trace. Production verifier builds keep using STATICCALL\n    // and render this evaluator without trace hooks.\n    uint256 internal constant        TRACE_U256_MPTR = " ++
  hexFilter ctx.quotientReturnMptr ++
  ";\n    uint256 internal constant    QUOTIENT_OUTPUT_MPTR = " ++
  hexFilter ctx.quotientReturnMptr ++
  ";\n\n    // External-call frame metadata. The main verifier calls this contract with\n    // exactly QUOTIENT_FRAME_LEN bytes starting at\n    // QUOTIENT_FRAME_BASE, then checks the return length and QUOTIENT_MAGIC.\n    uint256 internal constant QUOTIENT_FRAME_BASE = " ++
  hexFilter ctx.quotientExternal.frameBase ++
  ";\n    uint256 internal constant QUOTIENT_FRAME_LEN = " ++
  hexFilter ctx.quotientExternal.frameLen ++
  ";\n    uint256 internal constant QUOTIENT_OUTPUT_LEN = " ++
  hexFilter ctx.quotientExternal.outputLen ++
  ";\n    uint256 internal constant QUOTIENT_MAGIC = " ++
  hexPaddedFilter 64 ctx.quotientExternal.magic ++
  ";\n\n"

def intro : String :=
  "    /// @notice Evaluate the generated quotient numerator block for one verifier memory frame.\n    /// @dev Calldata is exactly the raw frame, not ABI-encoded arguments. Returns `QUOTIENT_MAGIC`, the linearization expected eval, and selector buckets.\n    /// @dev This fallback also uses generated absolute memory addresses and\n    /// returns directly from assembly. Its compact return frame starts at\n    /// `QUOTIENT_OUTPUT_MPTR`, checked against the entry free memory pointer.\n    fallback() external {\n        assembly (\"memory-safe\") {\n"

def load : String :=
  "            // Reject malformed calls. This contract is not a general-purpose\n            // ABI endpoint; accepting partial or shifted frames would make the\n            // generated memory addresses point at the wrong data.\n            if gt(mload(0x40), QUOTIENT_OUTPUT_MPTR) { revert(0, 0) }\n            if iszero(eq(calldatasize(), QUOTIENT_FRAME_LEN)) { revert(0, 0) }\n\n            // Rehydrate the verifier memory image. From this point onward the\n            // generated Yul can use the same MPTR constants as the monolithic\n            // verifier path.\n            calldatacopy(QUOTIENT_FRAME_BASE, 0, QUOTIENT_FRAME_LEN)"

def notice : String :=
  "\n\n            // Check the entire instruction stream before the first dispatch."

def bindField : String :=
  "\n\n            let r := FR_MODULUS"

def tracing (ctx : EvaluatorCtx) : String :=
  (if ctx.trace then "\n            // Trace-only side channel used by fixture comparison. Production\n            // split evaluators are called via STATICCALL and render without\n            // this LOG helper.\n            function trace_u256(id, value) {\n                mstore(TRACE_U256_MPTR, value)\n                log1(TRACE_U256_MPTR, 0x20, id)\n            }" else "" )

def notes : String :=
  "\n\n            // This included block is the main body of the evaluator. It:\n            //   1. evaluates gate/permutation/lookup/trash identities in the\n            //      same order as Rust `partially_evaluate_identities`;\n            //   2. y-batches fully evaluated identities into\n            //      quotient_eval_numer;\n            //   3. y-batches simple-selector identities into\n            //      SELECTOR_ACC_MPTR buckets;\n            //   4. writes -quotient_eval_numer to QUOTIENT_EVAL_MPTR.\n            //\n            // Depending on codegen settings, some identities are native Yul\n            // callbacks and the rest are executed by the compact q_program VM\n            // stored in the copied VK payload.\n            //\n            // The upstream Rust comments call out that simple multiplicative\n            // selectors do not appear as normal proof eval scalars. The Yul\n            // block mirrors that rule by accumulating those identities into\n            // SELECTOR_ACC_MPTR buckets for later multiplication by fixed\n            // selector commitments, while fully evaluated identities contribute\n            // to the negated expected scalar."

def store : String :=
  "\n\n            // Return the compact output frame. Halo2Verifier checks the magic,\n            // stores word 1 as the linearization expected eval, then expands\n            // selector buckets into the fused final PCS MSM.\n            mstore(QUOTIENT_OUTPUT_MPTR, QUOTIENT_MAGIC)\n            mstore(add(QUOTIENT_OUTPUT_MPTR, 0x20), mload(QUOTIENT_EVAL_MPTR))"

def pack (n : Nat) : String :=
  "\n            // Copy selector buckets from the generated absolute memory region\n            // into the compact external-call return frame.\n            for { let q_i := 0 } lt(q_i, " ++
  toString n ++
  ") { q_i := add(q_i, 1) } {\n                mstore(add(QUOTIENT_OUTPUT_MPTR, add(0x40, shl(5, q_i))), mload(add(SELECTOR_ACC_MPTR, shl(5, q_i))))\n            }"

def returnFrame : String :=
  "\n            return(QUOTIENT_OUTPUT_MPTR, QUOTIENT_OUTPUT_LEN)"

def close : String :=
  "\n        }\n    }\n}"

def render (ctx : EvaluatorCtx) (guards helpers numerator : String) : String :=
  beginFile ++ modulus ++ columns ctx ++ intro ++ load ++ notice ++ guards ++
    bindField ++ tracing ctx ++ notes ++ helpers ++ numerator ++ store ++
    (if 0 < ctx.simpleSelectorCols.length then pack ctx.numSimpleSelectors else "") ++
    returnFrame ++ close

end Midfall.CheckedGenerator.Evaluator.Template
