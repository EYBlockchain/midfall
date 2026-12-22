// SPDX-License-Identifier: CC0-1.0
pragma solidity ^0.8.24;

/// @title Halo2 BLS12-381 KZG verifier.
/// @notice Circuit-specialized verifier for Midfall/midnight-proofs Halo2
/// proofs rendered by this repository's Rust generator.
/// @dev This contract ports the verifier flow from
/// `midfall/proofs/src/plonk/verifier.rs`, the Keccak transcript comments from
/// `midfall/proofs/src/transcript/implementors.rs`, and the KZG multi-open
/// comments from `midfall/proofs/src/poly/kzg/mod.rs`.
/// @dev It is not a generic verifier. The proof layout, VK payload, quotient
/// identity program, memory layout, and optional quotient evaluator are all
/// generated for one `VerifyingKey<Fq, KZGCommitmentScheme<Bls12>>`.
///
/// Halo2 KZG verifier for the BLS12-381 curve, midnight-proofs flavour.
///
/// Differences vs the original BN254 / halo2 v0.4 template:
//
/// - BLS12-381 base field Fp is 381 bits and does not fit in a uint256.
///   Each Fp coord is encoded EIP-2537 padded (16 zero bytes + 48 bytes).
///   A G1 point is 128 bytes (4 words); a G2 point is 256 bytes (8).
/// - Calldata carries G1 commitments in uncompressed EIP-2537 padded
///   form (4 words = 128 bytes per point: x_hi, x_lo, y_hi, y_lo). The
///   proof bytes produced by midnight-proofs prover are repacked off
///   chain (compressed -> uncompressed) before being passed to
///   `verifyProof`. The verifier hashes the uncompressed 128-byte form into
///   the transcript verbatim, matching `Hashable<Keccak256> for G1Projective::to_input`;
///   see `common_uncompressed_g1`.
/// - Transcript `common` absorbs raw inputs in order. `squeeze` computes one
///   Keccak digest, resets the transcript buffer to that digest, then samples
///   by interpreting the digest as a big-endian integer modulo r.
/// - Scalar inversion uses modexp(scalar, r-2, r).
/// - Constructors run deployment-time smoke tests for MCOPY and the EIP-2537
///   precompiles using identity inputs. Compile with Solidity >=0.8.24 and
///   deploy only on chains/forks that support MCOPY and EIP-2537.
contract Halo2Verifier {
    
    /// @notice Verifying-key contract address authorized for this verifier.
    /// @dev The runtime length and codehash are pinned by generated constants and checked at construction time.
    address public immutable AUTHORIZED_VK;
    // Expected VK runtime metadata. The deployed VK runtime is
    // INVALID || payload, hence EXPECTED_VK_LENGTH is one byte longer than
    // EXPECTED_VK_PAYLOAD_LENGTH.
    uint256 internal constant EXPECTED_VK_PAYLOAD_LENGTH = 10112;
    uint256 internal constant EXPECTED_VK_LENGTH = 10113;
    uint256 internal constant EXPECTED_VK_CODEHASH_WORD = 0x74328417a08fe122bc9e1e304eefd8de0ab36536242742cc1e28eb732037e555;
    bytes32 internal constant EXPECTED_VK_CODEHASH = bytes32(EXPECTED_VK_CODEHASH_WORD);

    // Expected quotient certificate hash. The verifier checks this against the
    // VK header after loading but never absorbs it into the transcript.
    uint256 internal constant EXPECTED_QUOTIENT_CERTIFICATE_HASH_WORD = 0x0000000000000000000000000000000000000000000000000000000000000000;

    // Solidity ABI calldata cursors. The generated verifier accepts exactly
    // verifyProof(bytes proof, uint256[] instances), then parses the `proof`
    // bytes itself in the same order as the Rust verifier transcript.
    uint256 internal constant    PROOF_LEN_CPTR = 0x44;
    uint256 internal constant        PROOF_CPTR = 0x64;
    uint256 internal constant NUM_INSTANCE_CPTR = 0x1ec4;
    uint256 internal constant     INSTANCE_CPTR = 0x1ee4;
    // First general-purpose memory words reserved by the generated verifier.
    // RETURN_MPTR is a single word set to 1 on success.
    uint256 internal constant    TRANSCRIPT_MPTR = 0x80;
    uint256 internal constant        RETURN_MPTR = 0x80;

    // ----------------------------------------------------------------------
    // Verifying-key memory map. The VK header lives at VK_MPTR, followed
    // by the quotient VM payload and commitments. After the full VK
    // runtime comes the challenge slots (challenge_mptr..) and the
    // per-stage scratch (theta_mptr..).
    // ----------------------------------------------------------------------
    uint256 internal constant                VK_MPTR = 0x2700;
    uint256 internal constant         VK_DIGEST_MPTR = 0x2700;
    uint256 internal constant     NUM_INSTANCES_MPTR = 0x2720;
    uint256 internal constant                 K_MPTR = 0x2740;
    uint256 internal constant             N_INV_MPTR = 0x2760;
    uint256 internal constant             OMEGA_MPTR = 0x2780;
    uint256 internal constant         OMEGA_INV_MPTR = 0x27a0;
    uint256 internal constant    OMEGA_INV_TO_L_MPTR = 0x27c0;
    uint256 internal constant   HAS_ACCUMULATOR_MPTR = 0x27e0;
    uint256 internal constant        ACC_OFFSET_MPTR = 0x2800;
    uint256 internal constant     NUM_ACC_LIMBS_MPTR = 0x2820;
    uint256 internal constant NUM_ACC_LIMB_BITS_MPTR = 0x2840;
    uint256 internal constant QUOTIENT_CERTIFICATE_HASH_MPTR = 0x2860;
    uint256 internal constant            G1_BASE_MPTR = 0x2880;
    uint256 internal constant            G2_BASE_MPTR = 0x2900;
    uint256 internal constant      NEG_S_G2_BASE_MPTR = 0x2a00;

    uint256 internal constant CHALLENGE_MPTR = 0x4e80;

    // Challenge layout. Squeeze order in midnight-proofs:
    //   user_phase challenges (variable count)
    //   theta -> beta, gamma -> trash_challenge -> y -> x ->
    //   x1, x2 -> x3 -> x4
    uint256 internal constant            THETA_MPTR = 0x4e80;
    uint256 internal constant             BETA_MPTR = 0x4ea0;
    uint256 internal constant            GAMMA_MPTR = 0x4ec0;
    uint256 internal constant TRASH_CHALLENGE_MPTR = 0x4ee0;
    uint256 internal constant                Y_MPTR = 0x4f00;
    uint256 internal constant                X_MPTR = 0x4f20;
    uint256 internal constant               X1_MPTR = 0x4f40;
    uint256 internal constant               X2_MPTR = 0x4f60;
    uint256 internal constant               X3_MPTR = 0x4f80;
    uint256 internal constant               X4_MPTR = 0x4fa0;

    // Batch-open commitments live in 4-word EIP-2537 padded slots.
    uint256 internal constant             F_COM_MPTR = 0x4fc0;
    uint256 internal constant                PI_MPTR = 0x5040;

    // Accumulator (KZG IVC).
    uint256 internal constant          ACC_LHS_MPTR = 0x50c0;
    uint256 internal constant          ACC_RHS_MPTR = 0x5140;

    // Lagrange / linearization scratch.
    uint256 internal constant              X_N_MPTR = 0x51c0;
    uint256 internal constant  X_N_MINUS_1_INV_MPTR = 0x51e0;
    uint256 internal constant           L_LAST_MPTR = 0x5200;
    uint256 internal constant          L_BLIND_MPTR = 0x5220;
    uint256 internal constant              L_0_MPTR = 0x5240;
    uint256 internal constant     INSTANCE_EVAL_MPTR = 0x5260;
    // Legacy name: this is not h(x). It stores the expected opening
    // scalar for the linearized commitment, i.e. the negated y-batched
    // identity numerator reconstructed from the alleged evals at x.
    uint256 internal constant     QUOTIENT_EVAL_MPTR = 0x5280;
    uint256 internal constant         QUOTIENT_MPTR = 0x52a0;   // 4 words
    uint256 internal constant            F_EVAL_MPTR = 0x5340;
    uint256 internal constant                 V_MPTR = 0x5360;
    uint256 internal constant         FINAL_COM_MPTR = 0x5380;   // 4 words
    uint256 internal constant      PAIRING_LHS_MPTR = 0x5400;   // 4 words
    uint256 internal constant      PAIRING_RHS_MPTR = 0x5480;   // 4 words

    // Multi-prepare scratch (sized at codegen time).
    uint256 internal constant       ROT_POINTS_MPTR = 0x5500;
    uint256 internal constant       X1_POWERS_MPTR = 0x5880;
    // Q_COM materialization is currently fused into the final MSM scratch,
    // so this marker intentionally aliases Q_EVAL_SET_MPTR and has zero
    // reserved capacity until a future emitter starts writing Q_COM_MPTR.
    uint256 internal constant            Q_COM_MPTR = 0x60a0;
    uint256 internal constant      Q_EVAL_SET_MPTR = 0x60a0;

    // Q_EVAL_CPTR is set at runtime once the verifier reaches the q_evals
    // block of the proof; we keep it as a memory slot for symmetry.
    uint256 internal constant         Q_EVAL_CPTR_MPTR = 0x67a0;

    // Reserved 4-word slot for the G1 identity (point at infinity) in
    // EIP-2537 padded form. EVM memory is zero-initialised, and we
    // never write to this region, so the four `mload`s below produce
    // 0,0,0,0 which is exactly the identity encoding the EIP-2537
    // ec_add / ec_mul precompiles accept.
    uint256 internal constant       G1_IDENTITY_MPTR = 0x68a0;

    // Decoded polynomial-eval buffer (Optimisation H3). The off-chain
    // Solidity proof shim rewrites proof scalars into canonical BE words,
    // so `calldataload` gives the field element directly. The transcript-
    // side `evaluations` loop range-checks and spills that value here so
    // downstream eval references (gate evaluator + PCS q_eval Horner)
    // become 3-gas `mload(...)` instead of calldata reads.
    uint256 internal constant     REVERSED_EVALS_MPTR = 0x6a00;
    uint256 internal constant      SELECTOR_ACC_MPTR = 0x86c0;
    uint256 internal constant   QUOTIENT_RETURN_MPTR = 0x80;
    uint256 internal constant  BATCH_INV_SCRATCH_MPTR = 0x86c0;
    uint256 internal constant        TRACE_U256_MPTR = 0xb8c0;

    // ----------------------------------------------------------------------
    // Per-category bases for EIP-2537 padded G1 commitments. The proof
    // calldata carries 128-byte uncompressed/padded G1s after the off-chain
    // proof shim repacks midnight-proofs' native compressed stream; this
    // region stores the 4-word slots used by PCS / quotient-fold sections.
    //
    // Cumulative offsets (in words from `comms_mptr_base`):
    //   ADVICE_COMMS_MPTR_BASE          + 0
    //   LOOKUP_M_COMMS_MPTR_BASE        + 4*total_advices
    //   PERM_Z_COMMS_MPTR_BASE          + 4*total_advices + 4*num_lookups
    //   LOOKUP_HELPER_COMMS_MPTR_BASE   + ... + 4*num_permutation_zs
    //   LOOKUP_Z_COMMS_MPTR_BASE        + ... + 4*lookup_helper_chunks_total
    //   TRASHCAN_COMMS_MPTR_BASE        + ... + 4*num_lookups
    //   QUOTIENT_LIMB_COMMS_MPTR_BASE   + ... + 4*num_trashcans
    // ----------------------------------------------------------------------
    uint256 internal constant         ADVICE_COMMS_MPTR_BASE = 0x76c0;
    uint256 internal constant       LOOKUP_M_COMMS_MPTR_BASE = 0x7e40;
    uint256 internal constant         PERM_Z_COMMS_MPTR_BASE = 0x7f40;
    uint256 internal constant  LOOKUP_HELPER_COMMS_MPTR_BASE = 0x8240;
    uint256 internal constant       LOOKUP_Z_COMMS_MPTR_BASE = 0x8340;
    uint256 internal constant     TRASHCAN_COMMS_MPTR_BASE = 0x8440;
    uint256 internal constant QUOTIENT_LIMB_COMMS_MPTR_BASE = 0x84c0;

    // BLS12-381 scalar-field modulus, used for transcript challenges and all
    // Halo2 verifier arithmetic.
    uint256 internal constant FR_MODULUS        = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001;

    // BLS12-381 Fp modulus minus one, split like an EIP-2537 coordinate:
    // high word = 16 zero bytes || top 16 coordinate bytes, low word =
    // bottom 32 coordinate bytes.
    uint256 internal constant BLS_P_HI             = 0x000000000000000000000000000000001a0111ea397fe69a4b1ba7b6434bacd7;
    uint256 internal constant BLS_P_MINUS_ONE_LO   = 0x64774b84f38512bf6730d2a0f6b0f6241eabfffeb153ffffb9feffffffffaaaa;
    // ----------------------------------------------------------------------
    // Direct quotient section layout (QuotientLowering::Direct).
    // ----------------------------------------------------------------------
    uint256 internal constant Q_BUCKET_0                    = 0x86c0; // simple selector, fixed column 14 (SELECTOR_ACC_MPTR + 0x0)
    uint256 internal constant Q_BUCKET_1                    = 0x86e0; // simple selector, fixed column 15 (SELECTOR_ACC_MPTR + 0x20)
    uint256 internal constant Q_BUCKET_2                    = 0x8700; // simple selector, fixed column 16 (SELECTOR_ACC_MPTR + 0x40)
    uint256 internal constant Q_BUCKET_3                    = 0x8720; // simple selector, fixed column 18 (SELECTOR_ACC_MPTR + 0x60)
    uint256 internal constant Q_BUCKET_4                    = 0x8740; // simple selector, fixed column 20 (SELECTOR_ACC_MPTR + 0x80)
    uint256 internal constant Q_BUCKET_5                    = 0x8760; // simple selector, fixed column 21 (SELECTOR_ACC_MPTR + 0xa0)
    uint256 internal constant Q_BUCKET_6                    = 0x8780; // simple selector, fixed column 22 (SELECTOR_ACC_MPTR + 0xc0)
    uint256 internal constant Q_BUCKET_7                    = 0x87a0; // simple selector, fixed column 23 (SELECTOR_ACC_MPTR + 0xe0)
    uint256 internal constant Q_BUCKET_8                    = 0x87c0; // simple selector, fixed column 24 (SELECTOR_ACC_MPTR + 0x100)
    uint256 internal constant Q_BUCKET_9                    = 0x87e0; // simple selector, fixed column 25 (SELECTOR_ACC_MPTR + 0x120)
    uint256 internal constant Q_MAIN_ACC                    = 0x8800; // fully evaluated identities (None bucket)
    uint256 internal constant Q_R_MPTR                      = 0x8820; // r (FR_MODULUS), stored once by the quotient section
    uint256 internal constant Y_POW_MPTR                    = 0x8840; // Y_POW[k] = y^k at Y_POW_MPTR + 0x20*k
    uint256 internal constant YP_0                          = 0x8840; // y^0
    uint256 internal constant YP_1                          = 0x8860; // y^1
    uint256 internal constant YP_2                          = 0x8880; // y^2
    uint256 internal constant YP_3                          = 0x88a0; // y^3
    uint256 internal constant YP_4                          = 0x88c0; // y^4
    uint256 internal constant YP_5                          = 0x88e0; // y^5
    uint256 internal constant YP_6                          = 0x8900; // y^6
    uint256 internal constant YP_7                          = 0x8920; // y^7
    uint256 internal constant YP_8                          = 0x8940; // y^8
    uint256 internal constant YP_9                          = 0x8960; // y^9
    uint256 internal constant YP_10                         = 0x8980; // y^10
    uint256 internal constant YP_11                         = 0x89a0; // y^11
    uint256 internal constant YP_12                         = 0x89c0; // y^12
    uint256 internal constant YP_13                         = 0x89e0; // y^13
    uint256 internal constant YP_14                         = 0x8a00; // y^14
    uint256 internal constant YP_15                         = 0x8a20; // y^15
    uint256 internal constant YP_16                         = 0x8a40; // y^16
    uint256 internal constant YP_17                         = 0x8a60; // y^17
    uint256 internal constant YP_18                         = 0x8a80; // y^18
    uint256 internal constant YP_19                         = 0x8aa0; // y^19
    uint256 internal constant YP_20                         = 0x8ac0; // y^20
    uint256 internal constant YP_21                         = 0x8ae0; // y^21
    uint256 internal constant YP_22                         = 0x8b00; // y^22
    uint256 internal constant YP_23                         = 0x8b20; // y^23
    uint256 internal constant YP_24                         = 0x8b40; // y^24
    uint256 internal constant YP_25                         = 0x8b60; // y^25
    uint256 internal constant YP_26                         = 0x8b80; // y^26
    uint256 internal constant YP_27                         = 0x8ba0; // y^27
    uint256 internal constant YP_28                         = 0x8bc0; // y^28
    uint256 internal constant YP_29                         = 0x8be0; // y^29
    uint256 internal constant YP_30                         = 0x8c00; // y^30
    uint256 internal constant YP_31                         = 0x8c20; // y^31
    uint256 internal constant YP_32                         = 0x8c40; // y^32
    uint256 internal constant YP_33                         = 0x8c60; // y^33
    uint256 internal constant YP_34                         = 0x8c80; // y^34
    uint256 internal constant YP_35                         = 0x8ca0; // y^35
    uint256 internal constant YP_36                         = 0x8cc0; // y^36
    uint256 internal constant YP_37                         = 0x8ce0; // y^37
    uint256 internal constant YP_38                         = 0x8d00; // y^38
    uint256 internal constant YP_39                         = 0x8d20; // y^39
    uint256 internal constant YP_40                         = 0x8d40; // y^40
    uint256 internal constant YP_41                         = 0x8d60; // y^41
    uint256 internal constant YP_42                         = 0x8d80; // y^42
    uint256 internal constant YP_43                         = 0x8da0; // y^43
    uint256 internal constant YP_44                         = 0x8dc0; // y^44
    uint256 internal constant YP_45                         = 0x8de0; // y^45
    uint256 internal constant YP_46                         = 0x8e00; // y^46
    uint256 internal constant YP_47                         = 0x8e20; // y^47
    uint256 internal constant YP_48                         = 0x8e40; // y^48
    uint256 internal constant EV_A0_PREV                    = 0x6d40; // advice column 0 @ rotation -1
    uint256 internal constant EV_A0                         = 0x6a20; // advice column 0 @ rotation 0
    uint256 internal constant EV_A0_NEXT                    = 0x6ac0; // advice column 0 @ rotation 1
    uint256 internal constant EV_A1_PREV                    = 0x6d60; // advice column 1 @ rotation -1
    uint256 internal constant EV_A1                         = 0x6a40; // advice column 1 @ rotation 0
    uint256 internal constant EV_A1_NEXT                    = 0x6ae0; // advice column 1 @ rotation 1
    uint256 internal constant EV_A2_PREV                    = 0x6d80; // advice column 2 @ rotation -1
    uint256 internal constant EV_A2                         = 0x6a60; // advice column 2 @ rotation 0
    uint256 internal constant EV_A2_NEXT                    = 0x6b00; // advice column 2 @ rotation 1
    uint256 internal constant EV_A3_PREV                    = 0x6da0; // advice column 3 @ rotation -1
    uint256 internal constant EV_A3                         = 0x6a80; // advice column 3 @ rotation 0
    uint256 internal constant EV_A3_NEXT                    = 0x6c40; // advice column 3 @ rotation 1
    uint256 internal constant EV_A4_PREV                    = 0x6dc0; // advice column 4 @ rotation -1
    uint256 internal constant EV_A4                         = 0x6aa0; // advice column 4 @ rotation 0
    uint256 internal constant EV_A4_NEXT                    = 0x6c60; // advice column 4 @ rotation 1
    uint256 internal constant EV_A5_PREV                    = 0x6de0; // advice column 5 @ rotation -1
    uint256 internal constant EV_A5                         = 0x6b20; // advice column 5 @ rotation 0
    uint256 internal constant EV_A5_NEXT                    = 0x6c80; // advice column 5 @ rotation 1
    uint256 internal constant EV_A6_PREV                    = 0x6e00; // advice column 6 @ rotation -1
    uint256 internal constant EV_A6                         = 0x6b40; // advice column 6 @ rotation 0
    uint256 internal constant EV_A6_NEXT                    = 0x6ca0; // advice column 6 @ rotation 1
    uint256 internal constant EV_A7_PREV                    = 0x6e20; // advice column 7 @ rotation -1
    uint256 internal constant EV_A7                         = 0x6b60; // advice column 7 @ rotation 0
    uint256 internal constant EV_A7_NEXT                    = 0x6cc0; // advice column 7 @ rotation 1
    uint256 internal constant EV_A8_PREV                    = 0x6e40; // advice column 8 @ rotation -1
    uint256 internal constant EV_A8                         = 0x6b80; // advice column 8 @ rotation 0
    uint256 internal constant EV_A8_NEXT                    = 0x6ce0; // advice column 8 @ rotation 1
    uint256 internal constant EV_A9_PREV                    = 0x6e60; // advice column 9 @ rotation -1
    uint256 internal constant EV_A9                         = 0x6ba0; // advice column 9 @ rotation 0
    uint256 internal constant EV_A9_NEXT                    = 0x6d00; // advice column 9 @ rotation 1
    uint256 internal constant EV_A10_PREV                   = 0x6e80; // advice column 10 @ rotation -1
    uint256 internal constant EV_A10                        = 0x6bc0; // advice column 10 @ rotation 0
    uint256 internal constant EV_A10_NEXT                   = 0x6d20; // advice column 10 @ rotation 1
    uint256 internal constant EV_A11_PREV                   = 0x6ea0; // advice column 11 @ rotation -1
    uint256 internal constant EV_A11                        = 0x6be0; // advice column 11 @ rotation 0
    uint256 internal constant EV_A12_PREV                   = 0x6ec0; // advice column 12 @ rotation -1
    uint256 internal constant EV_A12                        = 0x6c00; // advice column 12 @ rotation 0
    uint256 internal constant EV_A13_PREV                   = 0x6ee0; // advice column 13 @ rotation -1
    uint256 internal constant EV_A13                        = 0x6c20; // advice column 13 @ rotation 0
    uint256 internal constant EV_F0                         = 0x6fe0; // fixed column 0 @ rotation 0
    uint256 internal constant EV_F1                         = 0x7000; // fixed column 1 @ rotation 0
    uint256 internal constant EV_F2                         = 0x7020; // fixed column 2 @ rotation 0
    uint256 internal constant EV_F3                         = 0x7040; // fixed column 3 @ rotation 0
    uint256 internal constant EV_F4                         = 0x6f40; // fixed column 4 @ rotation 0
    uint256 internal constant EV_F5                         = 0x6f60; // fixed column 5 @ rotation 0
    uint256 internal constant EV_F6                         = 0x6f80; // fixed column 6 @ rotation 0
    uint256 internal constant EV_F7                         = 0x6fa0; // fixed column 7 @ rotation 0
    uint256 internal constant EV_F8                         = 0x6fc0; // fixed column 8 @ rotation 0
    uint256 internal constant LIMBS_A0_A6_PREV              = 0x6d40; // a0..a6 @ rotation -1: adjacent in the evaluation table (= EV_A0_PREV)
    uint256 internal constant LIMBS_A7_A13_PREV             = 0x6e20; // a7..a13 @ rotation -1: adjacent in the evaluation table (= EV_A7_PREV)
    uint256 internal constant LIMBS_A0_A6                   = 0x8e60; // a0..a6 @ rotation 0: view copied once (limbs are not adjacent in the evaluation table)
    uint256 internal constant LIMBS_A7_A13                  = 0x6b60; // a7..a13 @ rotation 0: adjacent in the evaluation table (= EV_A7)
    uint256 internal constant LIMBS_A0_A6_NEXT              = 0x8f40; // a0..a6 @ rotation 1: view copied once (limbs are not adjacent in the evaluation table)
    uint256 internal constant SHIFTED_LIMBS_A0_A6           = 0x9020; // (a0..a6 @ rotation 0) + 2^112: view computed once by its first gate
    uint256 internal constant T_G5_A0_A6_X_A0_A6_NEXT       = 0x9100; // 13 words: T[t] = sum_{i+j=t} LIMBS_A0_A6[i]*LIMBS_A0_A6_NEXT[j] (gate 5)
    uint256 internal constant T_G7_A0_A6_NEXT_X_A0_A6_NEXT  = 0x92a0; // 13 words: T[t] = sum_{i+j=t} LIMBS_A0_A6_NEXT[i]*LIMBS_A0_A6_NEXT[j] (gate 7)
    uint256 internal constant T_G7_A0_A6_X_A7_A13           = 0x9440; // 13 words: T[t] = sum_{i+j=t} LIMBS_A0_A6[i]*LIMBS_A7_A13[j] (gate 7)
    uint256 internal constant T_G8_A0_A6_NEXT_X_A7_A13_PREV = 0x95e0; // 13 words: T[t] = sum_{i+j=t} LIMBS_A0_A6_NEXT[i]*LIMBS_A7_A13_PREV[j] (gate 8)
    uint256 internal constant T_G8_A0_A6_NEXT_X_A0_A6_PREV  = 0x9780; // 13 words: T[t] = sum_{i+j=t} LIMBS_A0_A6_NEXT[i]*LIMBS_A0_A6_PREV[j] (gate 8)
    uint256 internal constant T_G9_A0_A6_X_A0_A6            = 0x9920; // 13 words: T[t] = sum_{i+j=t} LIMBS_A0_A6[i]*LIMBS_A0_A6[j] (gate 9)
    uint256 internal constant T_G9_A0_A6_NEXT_X_A7_A13      = 0x9ac0; // 13 words: T[t] = sum_{i+j=t} LIMBS_A0_A6_NEXT[i]*LIMBS_A7_A13[j] (gate 9)
    uint256 internal constant T_G10_A0_A6_NEXT_X_A0_A6_NEXT = 0x9c60; // 13 words: T[t] = sum_{i+j=t} LIMBS_A0_A6_NEXT[i]*LIMBS_A0_A6_NEXT[j] (gate 10)
    uint256 internal constant COEFF_RUN_BY_DEGREE_0         = 0x2b00; // VK table, 13 words: pair_wise_prod coefficients by degree
    uint256 internal constant COEFF_RUN_0                   = 0x2ca0; // VK table, 7 words: sum_exprs coefficients
    uint256 internal constant COEFF_RUN_BY_DEGREE_1         = 0x2d80; // VK table, 13 words: pair_wise_prod coefficients by degree
    uint256 internal constant COEFF_RUN_1                   = 0x2f20; // VK table, 7 words: sum_exprs coefficients
    uint256 internal constant COEFF_RUN_BY_DEGREE_2         = 0x3000; // VK table, 13 words: pair_wise_prod coefficients by degree
    uint256 internal constant COEFF_RUN_2                   = 0x31a0; // VK table, 7 words: sum_exprs coefficients
    uint256 internal constant QC_0                          = 0x3280; // VK table: 0x1b8114c381b922fd5d6d241210e2d8a68ad5744053ba9e776118de4107b51ace
    uint256 internal constant QC_1                          = 0x32a0; // VK table: 0x3df32e4cc4cb2ed20e5d21899cf5331775990ccaec4c09b4e3717213fcc0d763
    uint256 internal constant QC_2                          = 0x32c0; // VK table: 0x3f05c4df7a6664dabe258779bf548eb4007f33601591080b3ecd34aea0e1edc1
    uint256 internal constant QC_3                          = 0x32e0; // VK table: 0x404d21073985d14e432a4ad76d3fae06ca74314b950fe7b1d7f501cd31a8b374
    uint256 internal constant QC_4                          = 0x3300; // VK table: 0xb2cc8704264c6bd81bc620e9e524d4b73e9b2317679422ff7fa1603955649f1
    uint256 internal constant QC_5                          = 0x3320; // VK table: 0xfdf664da55059fa5a9388c641035d496d0bb519834348b4e2a8fc8c637f1a1f
    uint256 internal constant QC_6                          = 0x3340; // VK table: 0x5e1d3dbecda6214343e24a47f45c5d033197ad01b65a730af95dc57e90c49140
    uint256 internal constant QC_7                          = 0x3360; // VK table: 0x6bd72f9cfc53af9d931896e77ea5c61244cb6d5fae8954f37dc7b9002f5aa78a
    uint256 internal constant QC_8                          = 0x3380; // VK table: 0x4997c5aa3a5fa07bcaf880a9054bef831effbd9cd58e46d9bb4fb88ef99de0db
    uint256 internal constant QC_9                          = 0x33a0; // VK table: 0x241eabfffeb153ffffb9feffffffffaaab
    uint256 internal constant QC_10                         = 0x33c0; // VK table: 0x3212e00cde6d2002b119d800000347fcb8
    uint256 internal constant QC_11                         = 0x33e0; // VK table: (-0x483d57fffd62a7ffff743e0000000)
    uint256 internal constant QC_12                         = 0x3400; // VK table: 2^134
    uint256 internal constant QC_13                         = 0x3420; // VK table: 0x177c3f7d3de3c5ac4921407504ff3ea33e
    uint256 internal constant QC_14                         = 0x3440; // VK table: 0x10ef0726c5de281020ad8016cf6f691213
    uint256 internal constant QC_15                         = 0x3460; // VK table: (-0x2ef87efa7bc78b589242c0ea0afe8)
    uint256 internal constant QC_16                         = 0x3480; // VK table: 0x3fffffffffffffffffffffffffffffffff
    uint256 internal constant QC_17                         = 0x34a0; // VK table: (-0x9d8)
    uint256 internal constant QC_18                         = 0x34c0; // VK table: (-0xd201000000010000)
    uint256 internal constant QC_19                         = 0x34e0; // VK table: 2^112
    uint256 internal constant QC_20                         = 0x3500; // VK table: 0xd9d44a30b019261257667fde3844a8cd6
    uint256 internal constant QC_21                         = 0x3520; // VK table: (-0x907aaffffec54fffff)
    uint256 internal constant QC_22                         = 0x3540; // VK table: 0x10010000040000100000400400001000
    uint256 internal constant QC_23                         = 0x3560; // VK table: 0xe4214d51cb5674864a2186404505d28ef
    uint256 internal constant QC_24                         = 0x3580; // VK table: (-0x5df0fdf4fb8f16c124)
    uint256 internal constant QC_25                         = 0x35a0; // VK table: 0x7e1ea1a0ddf1b22dcc123fb286e7ff5286f332462dee25f28bd15862773f5df
    uint256 internal constant QC_26                         = 0x35c0; // VK table: (-0x9d835d2f3cc9e597e)
    uint256 internal constant QC_27                         = 0x35e0; // VK table: 0x1f53095bc816b88409087d2053790d3087
    uint256 internal constant QC_28                         = 0x3600; // VK table: (-0x15de5fe9c18215bc855953fc4401c0)
    uint256 internal constant QC_29                         = 0x3620; // VK table: 0x41148c6213eb9ec19e71ca82a6505638f
    uint256 internal constant QC_30                         = 0x3640; // VK table: (-0x114eb80a97c8a363e55ad7aad3f24b)
    uint256 internal constant QC_31                         = 0x3660; // VK table: (-0x5d3794d6068559a12a24903436e6b)
    uint256 internal constant QC_32                         = 0x3680; // VK table: 0x1165e968a683d886ba225520537c552d3f
    uint256 internal constant QC_33                         = 0x36a0; // VK table: (-0x15de5fe9c18215bc855957fc4401c0)
    uint256 internal constant QC_34                         = 0x36c0; // VK table: 0x15004fece71ce1fc3a949cbef9d46e75a2
    uint256 internal constant QC_35                         = 0x36e0; // VK table: (-0x114eb80a97c8a363e55adbaad4024b)
    uint256 internal constant QC_36                         = 0x3700; // VK table: (-0x5d3794d6068559a12a24903437843)
    uint256 internal constant QC_37                         = 0x3720; // VK table: 0x3ea612b7902d71081210fa40a6f21a610e
    uint256 internal constant QC_38                         = 0x3740; // VK table: (-0x2bbcbfd383042b790ab2a7f8880381)
    uint256 internal constant QC_39                         = 0x3760; // VK table: 0x822918c427d73d833ce395054ca0ac71e
    uint256 internal constant QC_40                         = 0x3780; // VK table: (-0x229d70152f9146c7cab5af55a7e496)
    uint256 internal constant QC_41                         = 0x37a0; // VK table: (-0xba6f29ac0d0ab342544920686dcd6)
    uint256 internal constant QC_42                         = 0x37c0; // VK table: (-0x115a8a69c1abeb3c8562141c4401c0)
    uint256 internal constant QC_43                         = 0x37e0; // VK table: (-0xe5f301af00c2aae5c36af9c335263)
    uint256 internal constant QK_0x2                        = 0x2; // identity constant (literal)
    uint256 internal constant QK_0x4                        = 0x4; // identity constant (literal)
    uint256 internal constant QK_0x1                        = 0x1; // identity constant (literal)
    uint256 internal constant QK_0x3                        = 0x3; // identity constant (literal)

        /// @notice Smoke-check the Cancun/EIP-2537 runtime features required by the verifier.
    /// @dev Exercises MCOPY and identity EIP-2537 inputs to catch incompatible chain/fork configurations at deployment.
    function require_eip2537_precompiles() private view {
        assembly ("memory-safe") {
            // Scratch is reused for every runtime-prerequisite probe.
            let scratch := 0x80

            // MCOPY must be available because the verifier uses it for
            // proof-time point/scratch staging. Execute the opcode here so a
            // non-Cancun fork fails during deployment instead of later proofs.
            mstore(scratch, 0x1234)
            mcopy(add(scratch, 0x20), scratch, 0x20)
            if iszero(eq(mload(add(scratch, 0x20)), 0x1234)) { revert(0, 0) }

            // Start the EIP-2537 probes with the identity encoding for G1/G2:
            // all-zero padded words.
            for { let off := 0 } lt(off, 0x0300) { off := add(off, 0x20) } {
                mstore(add(scratch, off), 0)
            }

            // G1ADD(identity, identity) -> identity, 128-byte return.
            // This catches chains where the precompile is missing or returns a
            // non-standard success shape.
            if iszero(staticcall(gas(), 0x0b, scratch, 0x0100, scratch, 0x80)) { revert(0, 0) }
            if iszero(eq(returndatasize(), 0x80)) { revert(0, 0) }
            if or(or(mload(scratch), mload(add(scratch, 0x20))), or(mload(add(scratch, 0x40)), mload(add(scratch, 0x60)))) {
                revert(0, 0)
            }

            // Worst-case generated G1MSM with all identity/zero terms ->
            // identity, 128-byte return. This exercises the largest MSM input
            // length rendered by this verifier instead of only a one-pair
            // smoke call.
            let msm_scratch := 0x86c0
            for { let off := 0 } lt(off, 0x30c0) { off := add(off, 0x20) } {
                mstore(add(msm_scratch, off), 0)
            }
            // The production verifier uses G1MSM both for commitments and as
            // the subgroup validator for absorbed proof points.
            if iszero(staticcall(gas(), 0x0c, msm_scratch, 0x30c0, scratch, 0x80)) { revert(0, 0) }
            if iszero(eq(returndatasize(), 0x80)) { revert(0, 0) }
            if or(or(mload(scratch), mload(add(scratch, 0x20))), or(mload(add(scratch, 0x40)), mload(add(scratch, 0x60)))) {
                revert(0, 0)
            }

            // PAIRING_CHECK([(identity_g1, identity_g2), (identity_g1, identity_g2)])
            // -> true, 32-byte return. This matches the runtime two-pair KZG
            // pairing input size and catches absent pairing precompiles,
            // short return data, and obviously incompatible semantics.
            if iszero(staticcall(gas(), 0x0f, scratch, 0x0300, scratch, 0x20)) { revert(0, 0) }
            if iszero(eq(returndatasize(), 0x20)) { revert(0, 0) }
            if iszero(eq(mload(scratch), 1)) { revert(0, 0) }
        }
    }

    
    /// @notice Create a verifier pinned to a generated verifying key.
    /// @dev Checks MCOPY/EIP-2537 availability and verifies the VK runtime before storing its address.
    /// @param authorizedVk Address of the generated `Halo2VerifyingKey` runtime.
    constructor(address authorizedVk) {
        // Embedded quotient path: only the external VK runtime needs to be
        // pinned, but the runtime opcode/precompile prerequisites are still
        // mandatory.
        require_eip2537_precompiles();
        require(
            authorizedVk.code.length == EXPECTED_VK_LENGTH
                && authorizedVk.codehash == EXPECTED_VK_CODEHASH,
            "invalid vk"
        );
        AUTHORIZED_VK = authorizedVk;
    }

    /// @notice Verify a Halo2/Midfall proof for the generated verifying key.
    /// @dev This checks only that `proof` verifies for the supplied public
    /// `instances` under this pinned VK/protocol. Application contracts must
    /// bind the meaning of those instances separately: state roots, program
    /// identifiers, expected IVC outputs, chain/domain separation, and any
    /// protocol-specific authorization are outside this raw verifier ABI.
    /// @dev Production renders are success-or-revert: accepted proofs return
    /// `true`, while malformed calldata, invalid proof material, failed
    /// precompiles, or mismatched pinned dependency code revert. Trace and gas
    /// renders keep the same failure policy.
    /// @dev The generated verifier uses absolute Yul memory addresses instead
    /// of Solidity's free-memory pointer, but generated scratch starts at
    /// `0x80` so Solidity's reserved memory prefix is preserved. The main
    /// assembly block remains terminal: accepted proofs return from assembly
    /// and all rejected inputs revert. Do not inline this body into Solidity
    /// code that continues executing after verification without reviewing the
    /// memory strategy; see `docs/MEMORY_LAYOUT.md`.
    /// @param proof Solidity-facing proof bytes, with G1 elements repacked into EIP-2537 padded uncompressed form.
    /// @param instances Public instance scalars encoded as canonical BLS12-381 scalar-field words.
    /// @return Always `true` for accepted proofs; invalid proofs revert instead of returning `false`.
    function verifyProof(
        bytes calldata proof,
        uint256[] calldata instances
    ) external view returns (bool) {
        // Cheap ABI-shape guard before any generated memory work:
        //   - proof head must point at the bytes payload;
        //   - instances head must point at the generated instance array.
        //
        // The verifier below is a hand-rolled calldata parser. Failing here
        // keeps malformed dynamic-argument layouts from being interpreted as a
        // valid Midfall proof stream.
        assembly ("memory-safe") {
            if iszero(and(eq(calldataload(0x04), 0x40), eq(calldataload(0x24), sub(NUM_INSTANCE_CPTR, 0x04)))) {
                revert(0, 0)
            }
        }
        // Non-embedded renders pin the VK by address and codehash. The Yul
        // loader rechecks the runtime before every proof and copies the
        // INVALID-prefixed payload into VK_MPTR.
        address vk = AUTHORIZED_VK;
        assembly ("memory-safe") {
            // This block owns the call-frame memory and remains terminal.
            // Generated scratch starts at TRANSCRIPT_MPTR (0x80), preserving
            // Solidity's reserved scratch, free-memory-pointer, and zero-slot
            // words. See docs/MEMORY_LAYOUT.md.
            // ===============================================================
            // Helpers: modexp, transcript, EIP-2537 calls
            // ===============================================================

                // Inverse of a Fr scalar via modexp(x, r-2, r). The verifier
            // calls this only after transcript absorption is complete, so it
            // reuses the dead transcript buffer just below VK_MPTR instead of
            // a fixed post-VK address that can collide with live PCS scratch
            // when the VK payload becomes smaller.
            function scalar_inv(x) -> inv {
                // Zero has no multiplicative inverse in Fr; callers rely on a
                // revert here rather than a bogus modexp result.
                if iszero(x) { revert(0, 0) }
                let p := 0x2600
                // EIP-198 modexp frame:
                //   [base_len, exp_len, mod_len, base, exponent, modulus]
                mstore(add(p, 0x00), 0x20)        // base len
                mstore(add(p, 0x20), 0x20)        // exp len
                mstore(add(p, 0x40), 0x20)        // mod len
                mstore(add(p, 0x60), x)
                mstore(add(p, 0x80), sub(FR_MODULUS, 2))
                mstore(add(p, 0xa0), FR_MODULUS)
                if iszero(staticcall(gas(), 0x05, p, 0xc0, p, 0x20)) { revert(0, 0) }
                if iszero(eq(returndatasize(), 0x20)) { revert(0, 0) }
                inv := mload(p)
            }

            // ---------- Streaming Keccak256 transcript helpers ----------
            //
            // The transcript buffer lives at
            // memory[TRANSCRIPT_MPTR..buf_len). On verifier entry it starts
            // empty. Each common(input) appends raw bytes. squeeze_*(buf_len)
            // computes one Keccak digest, reseeds the buffer with that
            // 32-byte digest, and samples a Fq element as
            // uint256(digest_be) mod r.

            function transcript_init() -> buf_len {
                // Empty transcript buffer starts exactly at TRANSCRIPT_MPTR.
                buf_len := TRANSCRIPT_MPTR
            }

            // Append one 32-byte big-endian field/transcript word at the
            // current end of the transcript buffer.
            function common_word(buf_len, word) -> ret {
                mstore(buf_len, word)
                ret := add(buf_len, 32)
            }

            // Absorb a BLS12-381 G1 point in EIP-2537 padded
            // uncompressed form (4 calldata words = 128 bytes:
            // x_hi || x_lo || y_hi || y_lo, each coord = 16 zero
            // pad bytes + 48 big-endian field bytes) into the
            // transcript buffer at `buf_len`.
            //
            // Matches the patched `Hashable<Keccak256> for
            // midnight_curves::G1Projective::to_input` in
            // midnight-proofs, which now emits the same 128-byte form
            // (`midfall/proofs/src/transcript/implementors.rs`). The
            // previous emitter hashed the 48-byte ZCash compressed
            // encoding instead and ran a 384-bit `lex(y) > lex(p − y)`
            // ladder + identity flag fixup to derive the sign bit on
            // the fly; switching to the uncompressed form drops that
            // ladder entirely.
            //
            // Canonicality: reject non-zero bytes in the top 16 bytes
            // of each `_hi` calldata word and reject coordinates
            // outside Fp. Normalizing those bytes before hashing would
            // make multiple calldata encodings share one transcript.
            //
            // This helper does not run an independent curve/subgroup
            // check. Instead, ProtocolPlan::validate rejects generated
            // plans where an absorbed proof commitment would not later be
            // consumed by an EIP-2537 G1MSM or pairing path, and those
            // precompiles perform the curve/subgroup validation.
            //
            // The point's uncompressed form remains in calldata; the
            // call site is responsible for `calldatacopy`-ing it into
            // memory afterwards if it needs the on-curve coordinates.
            function common_uncompressed_g1(buf_len, cptr) -> ret {
                let x_hi_word := calldataload(cptr)
                let x_lo := calldataload(add(cptr, 0x20))
                let y_hi_word := calldataload(add(cptr, 0x40))
                let y_lo := calldataload(add(cptr, 0x60))
                if shr(128, x_hi_word) { revert(0, 0) }
                if shr(128, y_hi_word) { revert(0, 0) }

                let x_hi := and(x_hi_word, 0xffffffffffffffffffffffffffffffff)
                let y_hi := and(y_hi_word, 0xffffffffffffffffffffffffffffffff)
                if iszero(or(lt(x_hi, BLS_P_HI), and(eq(x_hi, BLS_P_HI), iszero(gt(x_lo, BLS_P_MINUS_ONE_LO))))) {
                    revert(0, 0)
                }
                if iszero(or(lt(y_hi, BLS_P_HI), and(eq(y_hi, BLS_P_HI), iszero(gt(y_lo, BLS_P_MINUS_ONE_LO))))) {
                    revert(0, 0)
                }

                // Memcpy the 4 calldata words (128 bytes) verbatim
                // into the keccak buffer.
                calldatacopy(buf_len, cptr, 0x80)
                ret := add(buf_len, 0x80)
            }

            // One Keccak finalization + reseed. Returns the new buffer
            // cursor (= TRANSCRIPT_MPTR + 32) and stores the squeezed Fq at
            // `mptr`.
            function squeeze_to(buf_len, mptr) -> ret {
                let h0 := keccak256(TRANSCRIPT_MPTR, sub(buf_len, TRANSCRIPT_MPTR))
                // Reseed: write the 32-byte digest at start of buffer.
                mstore(TRANSCRIPT_MPTR, h0)
                let r := FR_MODULUS
                // Sample Fq as uint256(keccak_digest_be) mod r.
                mstore(mptr, mod(h0, r))
                ret := add(TRANSCRIPT_MPTR, 32)
            }

            // ---------- EC primitives (EIP-2537 wrappers) ----------
            //
            // These mirror the BN254 helpers but operate on 4-word G1
            // points. They use planned memory windows above Solidity's
            // reserved prefix; the streaming transcript buffer is no longer
            // needed once all challenges are squeezed.

            // Invert a contiguous run of Fr words in-place using Montgomery's
            // batch inversion trick:
            //   1. write prefix products to scratch;
            //   2. invert the total product once with modexp;
            //   3. walk backward to recover each individual inverse.
            //
            // The function returns a boolean instead of reverting so callers
            // can combine it with other `success` plumbing until a section
            // boundary decides whether to fail closed.
            function batch_invert(success, mptr_start, mptr_end, scratch_mptr, r) -> ret {
                ret := success
                if iszero(ret) { leave }
                // Memory ranges must be forward and word-aligned by
                // construction; a reversed range is always a codegen error.
                if lt(mptr_end, mptr_start) {
                    ret := 0
                    leave
                }

                let count_bytes := sub(mptr_end, mptr_start)
                // Empty batch is valid and leaves memory untouched.
                if iszero(count_bytes) { leave }

                // Fast path for a single denominator: avoid prefix scratch and
                // just run one modexp inverse in place.
                if eq(count_bytes, 0x20) {
                    let x := mload(mptr_start)
                    if iszero(x) {
                        ret := 0
                        leave
                    }

                    let single_scratch := scratch_mptr
                    mstore(add(single_scratch, 0x00), 0x20)
                    mstore(add(single_scratch, 0x20), 0x20)
                    mstore(add(single_scratch, 0x40), 0x20)
                    mstore(add(single_scratch, 0x60), x)
                    mstore(add(single_scratch, 0x80), sub(r, 2))
                    mstore(add(single_scratch, 0xa0), r)
                    ret := staticcall(gas(), 0x05, single_scratch, 0xc0, single_scratch, 0x20)
                    ret := and(ret, eq(returndatasize(), 0x20))
                    if ret { mstore(mptr_start, mload(single_scratch)) }
                    leave
                }

                // Forward pass: scratch stores prefix products up to, but not
                // including, the final element. `gp` becomes the total product.
                let gp_mptr := scratch_mptr
                let gp := mload(mptr_start)
                let mptr := add(mptr_start, 0x20)
                for {} lt(mptr, sub(mptr_end, 0x20)) {} {
                    gp := mulmod(gp, mload(mptr), r)
                    mstore(gp_mptr, gp)
                    mptr := add(mptr, 0x20)
                    gp_mptr := add(gp_mptr, 0x20)
                }
                gp := mulmod(gp, mload(mptr), r)
                // A zero total product means at least one denominator was
                // zero, so no batch inverse exists.
                if iszero(gp) {
                    ret := 0
                    leave
                }

                // Invert the total product once.
                mstore(add(gp_mptr, 0x00), 0x20)
                mstore(add(gp_mptr, 0x20), 0x20)
                mstore(add(gp_mptr, 0x40), 0x20)
                mstore(add(gp_mptr, 0x60), gp)
                mstore(add(gp_mptr, 0x80), sub(r, 2))
                mstore(add(gp_mptr, 0xa0), r)
                ret := staticcall(gas(), 0x05, gp_mptr, 0xc0, gp_mptr, 0x20)
                ret := and(ret, eq(returndatasize(), 0x20))
                let all_inv := mload(gp_mptr)

                // Backward pass: derive each inverse from the inverted total
                // product and the saved prefix products.
                let first_mptr := mptr_start
                let second_mptr := add(first_mptr, 0x20)
                gp_mptr := sub(gp_mptr, 0x20)
                for {} lt(second_mptr, mptr) {} {
                    let inv := mulmod(all_inv, mload(gp_mptr), r)
                    all_inv := mulmod(all_inv, mload(mptr), r)
                    mstore(mptr, inv)
                    mptr := sub(mptr, 0x20)
                    gp_mptr := sub(gp_mptr, 0x20)
                }
                let inv_first := mulmod(all_inv, mload(second_mptr), r)
                let inv_second := mulmod(all_inv, mload(first_mptr), r)
                mstore(first_mptr, inv_first)
                mstore(second_mptr, inv_second)
            }

            // Final EIP-2537 pairing wrapper. `lhs_mptr` and `rhs_mptr` are
            // 4-word G1 slots; G2 bases are loaded from the pinned VK payload.
            function ec_pairing(success, lhs_mptr, rhs_mptr) -> ret {
                ret := success
                if iszero(ret) { leave }
                // Lay out two (G1, G2) pairs at scratch..scratch+0x300:
                //   [lhs_g1 (0x80) | G2_BASE (0x100) | rhs_g1 (0x80) | NEG_S_G2_BASE (0x100)]
                // Cancun MCOPY (3 + 3·words gas) replaces what used to
                // be a 4-step mstore chain for each G1 (~60 gas) and an
                // 8-iter mstore loop for each G2 (~240 gas). Net saving
                // here is ~500 gas per ec_pairing call.
                let scratch := 0x0300
                mcopy(scratch,              lhs_mptr,                 0x80)
                mcopy(add(scratch, 0x80),   G2_BASE_MPTR,             0x100)
                mcopy(add(scratch, 0x180),  rhs_mptr,                 0x80)
                mcopy(add(scratch, 0x200),  NEG_S_G2_BASE_MPTR,       0x100)
                ret := staticcall(gas(), 0x0f, scratch, 0x0300, scratch, 0x20)
                ret := and(ret, eq(returndatasize(), 0x20))
                ret := and(ret, mload(scratch))
                if iszero(ret) { revert(0, 0) }
                ret := 1
            }

                // ---------- IVC accumulator public-input decoding ----------
            //
            // `AssignedForeignPoint<BLS12-381>` exposes each base-field coordinate
            // through `AssignedField::as_public_input`: seven radix-2^56 limbs of
            // (coord - 1) are packed four-at-a-time into native field elements.
            // The point's identity flag follows the y coordinate as its own
            // public-input word. Rebuild EIP-2537 padded
            // (x_hi, x_lo, y_hi, y_lo) words from that encoding.
            //
            // Public-input layout for one coordinate:
            //   word 0: limb_0 | limb_1 << bits | ... up to limbs_per_word
            //   word 1: next limbs, if any
            //
            // Public-input layout for one point:
            //   x coordinate words, y coordinate words, identity flag word
            //
            // The limbs are little-endian in the represented integer even
            // though calldata words are loaded as big 256-bit values. The loop
            // below extracts each limb by shifting inside the packed word and
            // reconstructs the full coordinate into the two-word EIP-2537
            // representation expected by the BLS12-381 precompiles.
            function load_acc_coord_shifted(src, bits, n, base, limbs_per_word) -> hi, lo {
                // Mask for one radix limb, e.g. 2^56 - 1 for the current
                // BLS12-381 self-emulation parameters.
                let mask := sub(base, 1)
                for { let i := 0 } lt(i, n) { i := add(i, 1) } {
                    // Limb words are little-endian packed inside each Fr
                    // public input.
                    let packed := calldataload(add(src, mul(div(i, limbs_per_word), 0x20)))
                    // Select limb i from its packed field word. The mod/div
                    // pair maps a limb index to an intra-word limb slot and
                    // the calldata word containing it.
                    let limb := and(shr(mul(mod(i, limbs_per_word), bits), packed), mask)

                    let shift := mul(i, bits)
                    // Split the reconstructed 384-bit coordinate into the
                    // EIP-2537 high/low words expected by the precompiles.
                    if lt(shift, 256) {
                        lo := add(lo, shl(shift, limb))
                        if gt(add(shift, bits), 256) {
                            // A limb can straddle the 256-bit low/high split.
                            // Move the overflow bits into hi.
                            hi := add(hi, shr(sub(256, shift), limb))
                        }
                    }
                    if iszero(lt(shift, 256)) {
                        // Once shift >= 256 the whole limb belongs to hi.
                        hi := add(hi, shl(sub(shift, 256), limb))
                    }
                }
            }

            // The shifted coordinate codec represents zero as p-1 before the
            // final +1 below, so keep this sentinel explicit.
            function is_bls_p_minus_one(hi, lo) -> yes {
                yes := and(eq(hi, BLS_P_HI), eq(lo, BLS_P_MINUS_ONE_LO))
            }

            // Reject unused high bits in the packed public-input words. This
            // makes each accumulator point encoding canonical before it reaches
            // the precompile-based curve/subgroup validation.
            function check_acc_coord_packing(src, bits, n, limbs_per_word) -> ok {
                ok := 1
                // Number of packed native-field public-input words occupied by
                // one coordinate.
                let coord_words := div(add(n, sub(limbs_per_word, 1)), limbs_per_word)
                for { let word_idx := 0 } lt(word_idx, coord_words) { word_idx := add(word_idx, 1) } {
                    // The final word may contain fewer than limbs_per_word
                    // limbs. Any unused high bits must be zero, otherwise the
                    // same coordinate would have multiple calldata encodings.
                    let remaining := sub(n, mul(word_idx, limbs_per_word))
                    let limbs_in_word := limbs_per_word
                    if lt(remaining, limbs_per_word) {
                        limbs_in_word := remaining
                    }
                    let used_bits := mul(limbs_in_word, bits)
                    if lt(used_bits, 256) {
                        // shl(used_bits, 1) == 2^used_bits. The packed word
                        // must be strictly less than that bound.
                        ok := and(ok, lt(calldataload(add(src, mul(word_idx, 0x20))), shl(used_bits, 1)))
                    }
                }
            }

            // Decode one shifted coordinate of a non-identity point.
            function load_acc_coord(src, bits, n, base, limbs_per_word) -> ok, hi, lo {
                ok := check_acc_coord_packing(src, bits, n, limbs_per_word)
                hi, lo := load_acc_coord_shifted(src, bits, n, base, limbs_per_word)
                ok := and(
                    ok,
                    // Coordinate must be in the BLS12-381 base field, i.e.
                    // <= p - 1 in split hi/lo form.
                    or(lt(hi, BLS_P_HI), and(eq(hi, BLS_P_HI), iszero(gt(lo, BLS_P_MINUS_ONE_LO))))
                )

                let was_p_minus_one := is_bls_p_minus_one(hi, lo)
                if was_p_minus_one {
                    // Shifted encoding maps p-1 back to zero.
                    hi := 0
                    lo := 0
                }
                if iszero(was_p_minus_one) {
                    // All other coordinates are encoded as coord - 1, so add
                    // one back with carry into the high word.
                    let next_lo := add(lo, 1)
                    hi := add(hi, lt(next_lo, lo))
                    lo := next_lo
                }

                // EIP-2537 pads each 48-byte Fp coordinate to 64 bytes,
                // so the high word must fit in its low 128 bits.
                // This also catches impossible reconstructions above 384 bits.
                ok := and(ok, lt(hi, shl(128, 1)))
            }

            // Decode a public accumulator point into an EIP-2537 4-word G1
            // slot. Non-identity points are curve/subgroup checked later by
            // routing them through G1MSM.
            function load_acc_point(dst, src, bits, n, base) -> ok, is_id {
                // x and y occupy coord_words packed public-input words each;
                // the identity flag word immediately follows y.
                let limbs_per_word := 4
                let coord_words := div(add(n, sub(limbs_per_word, 1)), limbs_per_word)
                let flag := calldataload(add(src, mul(mul(2, coord_words), 0x20)))
                // The circuit constrains the flag as a bit. Anything else is a
                // malformed public input rather than a non-identity point.
                ok := lt(flag, 2)
                is_id := eq(flag, 1)

                if is_id {
                    // When the flag is set the circuit leaves x and y
                    // unconstrained ("can be anything"), so they carry no
                    // meaning and must not be decoded or range-checked here.
                    // The proof itself still binds whatever words were
                    // supplied. EIP-2537 encodes G1 identity as four zero
                    // words: x_hi = x_lo = y_hi = y_lo = 0.
                    mstore(dst, 0)
                    mstore(add(dst, 0x20), 0)
                    mstore(add(dst, 0x40), 0)
                    mstore(add(dst, 0x60), 0)
                }
                if iszero(is_id) {
                    let x_ok, x_hi, x_lo := load_acc_coord(src, bits, n, base, limbs_per_word)
                    let y_ok, y_hi, y_lo := load_acc_coord(
                        add(src, mul(coord_words, 0x20)),
                        bits,
                        n,
                        base,
                        limbs_per_word
                    )
                    ok := and(ok, and(x_ok, y_ok))
                    // The coordinate codec maps encoded p-1 to decoded
                    // zero. EIP-2537 reserves affine (0,0) for the point at
                    // infinity, so a decoded infinity is only valid when the
                    // identity flag word is set.
                    let decoded_zero := iszero(or(or(x_hi, x_lo), or(y_hi, y_lo)))
                    ok := and(ok, iszero(decoded_zero))
                    // Store the affine point in the exact precompile input
                    // layout: x_hi, x_lo, y_hi, y_lo.
                    mstore(dst, x_hi)
                    mstore(add(dst, 0x20), x_lo)
                    mstore(add(dst, 0x40), y_hi)
                    mstore(add(dst, 0x60), y_lo)
                }
            }
            // Validate and prepare the public accumulator equation before the
            // main transcript starts. This fails malformed public inputs early
            // and writes ACC_LHS_MPTR / ACC_RHS_MPTR for final pairing batching.
            //
            // The accumulator public input represents an equality of two G1
            // commitments used by the recursive KZG accumulator. This helper:
            //   1. decodes carried public G1 points from shifted limbs;
            //   2. forces every decoded point through EIP-2537 G1MSM so the
            //      precompile validates curve/subgroup membership;
            //   3. folds the RHS carried point and fixed-base scalar tail into
            //      ACC_RHS_MPTR, leaving ACC_LHS_MPTR / ACC_RHS_MPTR ready for
            //      randomized batching in FinalPairing.yul.
            function validate_public_accumulator(success, r) -> out {
                out := success
                let bits := 56
                let n := 7
                // The BLS12-381 self-emulation currently exposes Fp
                // coordinates as 7 radix-2^56 limbs.
                let limb_base := shl(bits, 1)
                let limbs_per_word := 4
                let coord_words := div(add(n, sub(limbs_per_word, 1)), limbs_per_word)
                // One public point is its x and y coordinate words followed
                // by the identity flag word.
                let point_words := add(mul(2, coord_words), 1)
                // acc_offset is generated from the VK/protocol shape and
                // points into the ABI `instances` array.
                let acc_instance_ptr := add(INSTANCE_CPTR, 0x80)

                // LHS layout: point limbs (x,y), identity flag, then the
                // explicit LHS scalar word.
                // The scalar pointer is computed unconditionally; the rendered
                // branch below decides whether to read it or use scalar 1.
                let lhs_scalar_ptr := add(acc_instance_ptr, mul(point_words, 0x20))
                let lhs_ok, lhs_is_id := load_acc_point(ACC_LHS_MPTR, acc_instance_ptr, bits, n, limb_base)
                out := and(out, lhs_ok)
                // Shared scratch for one-pair LHS validation and the later
                // variable-length RHS MSM.
                let acc_scratch := 0x86c0
                {
                    // Carried-scalar layout: the circuit exposes the scalar
                    // that multiplies the carried LHS point.
                    let lhs_scalar := calldataload(lhs_scalar_ptr)
                    // Identity status is useful for decoding checks above, but
                    // validation still goes through G1MSM for all points.
                    pop(lhs_is_id)
                    // Always route the decoded carried point through G1MSM,
                    // even for identity points and zero/one scalars. The
                    // precompile is the on-curve/subgroup validator for this
                    // public-input point; skipping it would let a malformed
                    // non-identity point hide behind scalar 0.
                    mcopy(acc_scratch, ACC_LHS_MPTR, 0x80)
                    mstore(add(acc_scratch, 0x80), lhs_scalar)
                    if out {
                        // Single-pair MSM output overwrites ACC_LHS_MPTR with
                        // lhs_scalar * decoded_lhs. If lhs_scalar is one, this
                        // is also a curve/subgroup validation round-trip.
                        out := staticcall(gas(), 0x0c, acc_scratch, 0xa0, ACC_LHS_MPTR, 0x80)
                        out := and(out, eq(returndatasize(), 0x80))
                    }
                }
                // RHS layout for this generated verifier is fully collapsed:
                // point limbs (x,y), identity flag, scalar. There is no
                // fixed-base scalar tail; fixed-base contributions were
                // already folded into ACC_RHS by the circuit/native
                // accumulator construction.
                let rhs_instance_ptr := add(lhs_scalar_ptr, 0x20)
                // RHS scalar, when present, immediately follows the RHS point
                // limbs and identity flag. The fixed-base scalar tail starts
                // after it.
                let rhs_scalar_ptr := add(rhs_instance_ptr, mul(point_words, 0x20))
                let rhs_ok, rhs_is_id := load_acc_point(ACC_RHS_MPTR, rhs_instance_ptr, bits, n, limb_base)
                out := and(out, rhs_ok)
                // acc_pair_ptr appends (G1, scalar) pairs into acc_scratch for
                // one final RHS MSM.
                let acc_pair_ptr := acc_scratch
                {
                    // Explicit carried RHS scalar.
                    let rhs_scalar := calldataload(rhs_scalar_ptr)
                    pop(rhs_is_id)
                    // Keep the carried RHS point in the MSM input even when
                    // it is encoded as identity or has scalar 0/1, so EIP-2537
                    // validates every decoded public accumulator point before
                    // it can affect, or be erased from, the pairing batch.
                    mcopy(acc_pair_ptr, ACC_RHS_MPTR, 0x80)
                    mstore(add(acc_pair_ptr, 0x80), rhs_scalar)
                    // Move to the next (G1, scalar) pair slot.
                    acc_pair_ptr := add(acc_pair_ptr, 0xa0)
                }
                // Total byte length of the appended RHS MSM input pairs. This
                // is at least one pair because the carried RHS point is always
                // appended; keep the guard for synthetic render configurations.
                let acc_msm_len := sub(acc_pair_ptr, acc_scratch)
                if acc_msm_len {
                    // Fold the carried RHS point and any generated fixed-base
                    // tail into ACC_RHS_MPTR. The later final pairing block
                    // randomizes this equation together with the KZG pairing.
                    if out {
                        // Output overwrites ACC_RHS_MPTR with:
                        //   rhs_scalar * carried_rhs
                        // + sum_i fixed_scalar_i * fixed_base_i
                        //
                        // The precompile also validates every nonzero fixed
                        // base embedded by codegen and the carried RHS point.
                        out := staticcall(
                            gas(),
                            0x0c,
                            acc_scratch,
                            acc_msm_len,
                            ACC_RHS_MPTR,
                            0x80
                        )
                        out := and(out, eq(returndatasize(), 0x80))
                    }
                }
                // The caller checks `out` and reverts before transcript work if
                // any decode, canonicality, or precompile validation failed.
            }

    
            // ===============================================================
            // Direct quotient lowering: identity functions, helpers and argument families.
            // Called by the batched identity numerator section below (see its header).
            // ===============================================================
            // ---------------------------------------------------------------------------------
            // identity j = 0  (of m = 49)
            //   source : cs.gates()[0] "arith_gate" polynomial[0]
            //   bucket : Some(14) = simple selector, fixed column 14  ->  Q_BUCKET_0
            //   weight : y_pow = y^48 = Y_POW[m-1-j]  ->  YP_48
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_0(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mload(EV_F3), mulmod(mload(EV_F4), mload(EV_A0), r), r)                          // e = f3 + f4 * a0
                e := addmod(e, mulmod(mload(EV_F5), mload(EV_A1), r), r)                                         // + f5 * a1
                e := addmod(e, mulmod(mload(EV_F6), mload(EV_A2), r), r)                                         // + f6 * a2
                e := addmod(e, mulmod(mload(EV_F7), mload(EV_A3), r), r)                                         // + f7 * a3
                e := addmod(e, mulmod(mload(EV_F8), mload(EV_A4), r), r)                                         // + f8 * a4
                e := addmod(e, mulmod(mload(EV_F0), mload(EV_A0_NEXT), r), r)                                    // + f0 * a0_next
                e := addmod(e, mulmod(mulmod(mload(EV_F1), mload(EV_A0), r), mload(EV_A1), r), r)                // + (f1 * a0) * a1
                e := addmod(e, mulmod(mulmod(mload(EV_F2), mload(EV_A0), r), mload(EV_A2), r), r)                // + (f2 * a0) * a2
                mstore(Q_BUCKET_0, addmod(mload(Q_BUCKET_0), mulmod(mload(YP_48), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 1  (of m = 49)
            //   source : cs.gates()[1] "12_minus_34" polynomial[0]
            //   bucket : Some(15) = simple selector, fixed column 15  ->  Q_BUCKET_1
            //   weight : y_pow = y^47 = Y_POW[m-1-j]  ->  YP_47
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_1(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(addmod(mload(EV_A1), mload(EV_A2), r), sub(r, mload(EV_A3)), r)                  // e = a1 + a2 - a3
                e := addmod(e, sub(r, mload(EV_A4)), r)                                                          // - a4
                mstore(Q_BUCKET_1, addmod(mload(Q_BUCKET_1), mulmod(mload(YP_47), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 2  (of m = 49)
            //   source : cs.gates()[2] "parallel_add_gate" polynomial[0]
            //   bucket : Some(16) = simple selector, fixed column 16  ->  Q_BUCKET_2
            //   weight : y_pow = y^46 = Y_POW[m-1-j]  ->  YP_46
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_2(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(addmod(mload(EV_A0), mload(EV_F4), r), sub(r, mload(EV_A0_NEXT)), r)             // e = a0 + f4 - a0_next
                mstore(Q_BUCKET_2, addmod(mload(Q_BUCKET_2), mulmod(mload(YP_46), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 3  (of m = 49)
            //   source : cs.gates()[2] "parallel_add_gate" polynomial[1]
            //   bucket : Some(16) = simple selector, fixed column 16  ->  Q_BUCKET_2
            //   weight : y_pow = y^45 = Y_POW[m-1-j]  ->  YP_45
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_3(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(addmod(mload(EV_A1), mload(EV_F5), r), sub(r, mload(EV_A1_NEXT)), r)             // e = a1 + f5 - a1_next
                mstore(Q_BUCKET_2, addmod(mload(Q_BUCKET_2), mulmod(mload(YP_45), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 4  (of m = 49)
            //   source : cs.gates()[2] "parallel_add_gate" polynomial[2]
            //   bucket : Some(16) = simple selector, fixed column 16  ->  Q_BUCKET_2
            //   weight : y_pow = y^44 = Y_POW[m-1-j]  ->  YP_44
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_4(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(addmod(mload(EV_A2), mload(EV_F6), r), sub(r, mload(EV_A2_NEXT)), r)             // e = a2 + f6 - a2_next
                mstore(Q_BUCKET_2, addmod(mload(Q_BUCKET_2), mulmod(mload(YP_44), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 5  (of m = 49)
            //   source : cs.gates()[3] "full_round_gate" polynomial[0]
            //   bucket : Some(18) = simple selector, fixed column 18  ->  Q_BUCKET_3
            //   weight : y_pow = y^43 = Y_POW[m-1-j]  ->  YP_43
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_5(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := mulmod(mload(EV_A0), mulmod(mload(EV_A0), mload(EV_A0), r), r)                          // e = a0 * (a0 * a0)
                e := addmod(e, sub(r, mload(EV_A3)), r)                                                          // - a3
                mstore(Q_BUCKET_3, addmod(mload(Q_BUCKET_3), mulmod(mload(YP_43), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 6  (of m = 49)
            //   source : cs.gates()[3] "full_round_gate" polynomial[1]
            //   bucket : Some(18) = simple selector, fixed column 18  ->  Q_BUCKET_3
            //   weight : y_pow = y^42 = Y_POW[m-1-j]  ->  YP_42
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_6(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := mulmod(mload(EV_A1), mulmod(mload(EV_A1), mload(EV_A1), r), r)                          // e = a1 * (a1 * a1)
                e := addmod(e, sub(r, mload(EV_A4)), r)                                                          // - a4
                mstore(Q_BUCKET_3, addmod(mload(Q_BUCKET_3), mulmod(mload(YP_42), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 7  (of m = 49)
            //   source : cs.gates()[3] "full_round_gate" polynomial[2]
            //   bucket : Some(18) = simple selector, fixed column 18  ->  Q_BUCKET_3
            //   weight : y_pow = y^41 = Y_POW[m-1-j]  ->  YP_41
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_7(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := mulmod(mload(EV_A2), mulmod(mload(EV_A2), mload(EV_A2), r), r)                          // e = a2 * (a2 * a2)
                e := addmod(e, sub(r, mload(EV_A5)), r)                                                          // - a5
                mstore(Q_BUCKET_3, addmod(mload(Q_BUCKET_3), mulmod(mload(YP_41), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 8  (of m = 49)
            //   source : cs.gates()[3] "full_round_gate" polynomial[3]
            //   bucket : Some(18) = simple selector, fixed column 18  ->  Q_BUCKET_3
            //   weight : y_pow = y^40 = Y_POW[m-1-j]  ->  YP_40
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_8(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mload(EV_F0), sub(r, mload(EV_A0_NEXT)), r)                                      // e = f0 - a0_next
                e := addmod(e, mulmod(mload(QC_0), mulmod(mulmod(mload(EV_A0), mload(EV_A0), r), mload(EV_A3), r), r), r) // + 0x1b8114c381b922fd5d6d241210e2d8a68ad5744053ba9e776118de4107b51ace * ((a0 * a0) * a3)
                e := addmod(e, mulmod(mload(QC_1), mulmod(mulmod(mload(EV_A1), mload(EV_A1), r), mload(EV_A4), r), r), r) // + 0x3df32e4cc4cb2ed20e5d21899cf5331775990ccaec4c09b4e3717213fcc0d763 * ((a1 * a1) * a4)
                e := addmod(e, mulmod(mload(QC_2), mulmod(mulmod(mload(EV_A2), mload(EV_A2), r), mload(EV_A5), r), r), r) // + 0x3f05c4df7a6664dabe258779bf548eb4007f33601591080b3ecd34aea0e1edc1 * ((a2 * a2) * a5)
                mstore(Q_BUCKET_3, addmod(mload(Q_BUCKET_3), mulmod(mload(YP_40), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 9  (of m = 49)
            //   source : cs.gates()[3] "full_round_gate" polynomial[4]
            //   bucket : Some(18) = simple selector, fixed column 18  ->  Q_BUCKET_3
            //   weight : y_pow = y^39 = Y_POW[m-1-j]  ->  YP_39
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_9(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mload(EV_F1), sub(r, mload(EV_A1_NEXT)), r)                                      // e = f1 - a1_next
                e := addmod(e, mulmod(mload(QC_3), mulmod(mulmod(mload(EV_A0), mload(EV_A0), r), mload(EV_A3), r), r), r) // + 0x404d21073985d14e432a4ad76d3fae06ca74314b950fe7b1d7f501cd31a8b374 * ((a0 * a0) * a3)
                e := addmod(e, mulmod(mload(QC_4), mulmod(mulmod(mload(EV_A1), mload(EV_A1), r), mload(EV_A4), r), r), r) // + 0xb2cc8704264c6bd81bc620e9e524d4b73e9b2317679422ff7fa1603955649f1 * ((a1 * a1) * a4)
                e := addmod(e, mulmod(mload(QC_5), mulmod(mulmod(mload(EV_A2), mload(EV_A2), r), mload(EV_A5), r), r), r) // + 0xfdf664da55059fa5a9388c641035d496d0bb519834348b4e2a8fc8c637f1a1f * ((a2 * a2) * a5)
                mstore(Q_BUCKET_3, addmod(mload(Q_BUCKET_3), mulmod(mload(YP_39), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 10  (of m = 49)
            //   source : cs.gates()[3] "full_round_gate" polynomial[5]
            //   bucket : Some(18) = simple selector, fixed column 18  ->  Q_BUCKET_3
            //   weight : y_pow = y^38 = Y_POW[m-1-j]  ->  YP_38
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_10(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mload(EV_F2), sub(r, mload(EV_A2_NEXT)), r)                                      // e = f2 - a2_next
                e := addmod(e, mulmod(mload(QC_6), mulmod(mulmod(mload(EV_A0), mload(EV_A0), r), mload(EV_A3), r), r), r) // + 0x5e1d3dbecda6214343e24a47f45c5d033197ad01b65a730af95dc57e90c49140 * ((a0 * a0) * a3)
                e := addmod(e, mulmod(mload(QC_7), mulmod(mulmod(mload(EV_A1), mload(EV_A1), r), mload(EV_A4), r), r), r) // + 0x6bd72f9cfc53af9d931896e77ea5c61244cb6d5fae8954f37dc7b9002f5aa78a * ((a1 * a1) * a4)
                e := addmod(e, mulmod(mload(QC_8), mulmod(mulmod(mload(EV_A2), mload(EV_A2), r), mload(EV_A5), r), r), r) // + 0x4997c5aa3a5fa07bcaf880a9054bef831effbd9cd58e46d9bb4fb88ef99de0db * ((a2 * a2) * a5)
                mstore(Q_BUCKET_3, addmod(mload(Q_BUCKET_3), mulmod(mload(YP_38), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 11  (of m = 49)
            //   source : cs.gates()[5] "Foreign-field multiplication" polynomial[0]
            //   bucket : Some(20) = simple selector, fixed column 20  ->  Q_BUCKET_4
            //   weight : y_pow = y^37 = Y_POW[m-1-j]  ->  YP_37
            //   form   : Expression tree, node by node; 3 sum_exprs + 1 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_11(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G5_A0_A6_X_A0_A6_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_0[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 0*T[3] + 0*T[4] + 0*T[5] + 0*T[6] + 0x3212e00cde6d2002b119d800000347fcb8*T[7] + 0x297784894e27525bc342b7fde37dba9366*T[8] + 0x340f2ebe380a0f5eff4360543988a61dc2*T[9] + 0x13af65741744bd7bb2c6872df2b800320*T[10] + 0x2cb9b546d20373eaf85e8f53db883cb548*T[11] + 0xc8557e86f90d0d89eed6eb5349a0f8820*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6 = a0..a6 @ rotation 0,  ys = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                let e := sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G5_A0_A6_X_A0_A6_NEXT)                     // e = sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G5_A0_A6_X_A0_A6_NEXT)
                // sum_exprs(COEFF_RUN_0, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 0*a3 + 0*a4 + 0*a5 + 0*a6
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_0, LIMBS_A0_A6), r)                                           // + sum_exprs(COEFF_RUN_0, LIMBS_A0_A6)
                // sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_NEXT) = 1*a0_next + 2^56*a1_next + 2^112*a2_next + 0*a3_next + 0*a4_next + 0*a5_next + 0*a6_next
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                e := addmod(e, sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_NEXT), r)                                      // + sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_NEXT)
                // sum_exprs(COEFF_RUN_0, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 0*a10 + 0*a11 + 0*a12 + 0*a13
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_0, LIMBS_A7_A13)), r)                                  // - (sum_exprs(COEFF_RUN_0, LIMBS_A7_A13))
                e := addmod(e, sub(r, mulmod(mload(EV_A7_NEXT), mload(QC_9), r)), r)                             // - (a7_next * 0x241eabfffeb153ffffb9feffffffffaaab)
                e := addmod(e, sub(r, mload(QC_10)), r)                                                          // - 0x3212e00cde6d2002b119d800000347fcb8
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A8_NEXT), mload(QC_11), r), mload(QC_12), r)), r)   // - ((a8_next + (-0x483d57fffd62a7ffff743e0000000)) * 2^134)
                mstore(Q_BUCKET_4, addmod(mload(Q_BUCKET_4), mulmod(mload(YP_37), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 12  (of m = 49)
            //   source : cs.gates()[5] "Foreign-field multiplication" polynomial[1]
            //   bucket : Some(20) = simple selector, fixed column 20  ->  Q_BUCKET_4
            //   weight : y_pow = y^36 = Y_POW[m-1-j]  ->  YP_36
            //   form   : Expression tree, node by node; 3 sum_exprs + 1 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_12(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G5_A0_A6_X_A0_A6_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_1[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^34*T[3] + 2^90*T[4] + 2^12*T[5] + 2^68*T[6] + 0x10ff0726c5de281020ad8016cf6f691213*T[7] + 0x2c64068790f917282347187665718b04c8*T[8] + 0x27241bb5338dce8a77499428839473bf3a*T[9] + 0x2b7c4a26a1c7ae6fc4b499d04e4a463c4b*T[10] + 0x274bc40fcf526be95333a8c22c79465298*T[11] + 0x2a5ee6db49930276e2939d1c43ac82f744*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6 = a0..a6 @ rotation 0,  ys = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                let e := sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G5_A0_A6_X_A0_A6_NEXT)                     // e = sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G5_A0_A6_X_A0_A6_NEXT)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 2^34*a3 + 2^90*a4 + 2^12*a5 + 2^68*a6
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_1, LIMBS_A0_A6), r)                                           // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A6)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_NEXT) = 1*a0_next + 2^56*a1_next + 2^112*a2_next + 2^34*a3_next + 2^90*a4_next + 2^12*a5_next + 2^68*a6_next
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                e := addmod(e, sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_NEXT), r)                                      // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_NEXT)
                // sum_exprs(COEFF_RUN_1, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 2^34*a10 + 2^90*a11 + 2^12*a12 + 2^68*a13
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_1, LIMBS_A7_A13)), r)                                  // - (sum_exprs(COEFF_RUN_1, LIMBS_A7_A13))
                e := addmod(e, sub(r, mulmod(mload(EV_A7_NEXT), mload(QC_13), r)), r)                            // - (a7_next * 0x177c3f7d3de3c5ac4921407504ff3ea33e)
                e := addmod(e, sub(r, mload(QC_14)), r)                                                          // - 0x10ef0726c5de281020ad8016cf6f691213
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A9_NEXT), mload(QC_15), r), mload(QC_16), r)), r)   // - ((a9_next + (-0x2ef87efa7bc78b589242c0ea0afe8)) * 0x3fffffffffffffffffffffffffffffffff)
                mstore(Q_BUCKET_4, addmod(mload(Q_BUCKET_4), mulmod(mload(YP_36), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 13  (of m = 49)
            //   source : cs.gates()[5] "Foreign-field multiplication" polynomial[2]
            //   bucket : Some(20) = simple selector, fixed column 20  ->  Q_BUCKET_4
            //   weight : y_pow = y^35 = Y_POW[m-1-j]  ->  YP_35
            //   form   : Expression tree, node by node; 3 sum_exprs + 1 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_13(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G5_A0_A6_X_A0_A6_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_2[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^168*T[3] + 2^224*T[4] + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*T[5] + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*T[6] + 0x1ec1c0519185dfe86132d479c76d0786e1e037d0b05ca47648a1c5d29492c9b*T[7] + 0x1e179025ca2470882b34e63940ccbd7ad9090bf414d43b696e093b5a8782528f*T[8] + 0x4298bfee9a84c8ef8e83702075cb1abeb576f146636342e3db9ea6b0a4adf29d*T[9] + 0x3c83b078e9abed278d042acc8f3bd21e228716f04be96af8025da860e2d1bba9*T[10] + 0x427868260f487d1ef07edaadf37f5dbe705bd1318290f2577ae756b009c24f11*T[11] + 0x3020e6a35e595abd22838beeadc45cfcb0545d85ca0ab2c59d44c203fac84a7*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6 = a0..a6 @ rotation 0,  ys = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                let e := sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G5_A0_A6_X_A0_A6_NEXT)                     // e = sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G5_A0_A6_X_A0_A6_NEXT)
                // sum_exprs(COEFF_RUN_2, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 2^168*a3 + 2^224*a4 + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a5 + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a6
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_2, LIMBS_A0_A6), r)                                           // + sum_exprs(COEFF_RUN_2, LIMBS_A0_A6)
                // sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_NEXT) = 1*a0_next + 2^56*a1_next + 2^112*a2_next + 2^168*a3_next + 2^224*a4_next + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a5_next + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a6_next
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                e := addmod(e, sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_NEXT), r)                                      // + sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_NEXT)
                // sum_exprs(COEFF_RUN_2, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 2^168*a10 + 2^224*a11 + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a12 + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a13
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_2, LIMBS_A7_A13)), r)                                  // - (sum_exprs(COEFF_RUN_2, LIMBS_A7_A13))
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A7_NEXT), mload(QC_17), r), mload(QC_18), r)), r)   // - ((a7_next + (-0x9d8)) * (-0xd201000000010000))
                mstore(Q_BUCKET_4, addmod(mload(Q_BUCKET_4), mulmod(mload(YP_35), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 14  (of m = 49)
            //   source : cs.gates()[6] "Foreign-field normalization" polynomial[0]
            //   bucket : Some(21) = simple selector, fixed column 21  ->  Q_BUCKET_5
            //   weight : y_pow = y^34 = Y_POW[m-1-j]  ->  YP_34
            //   form   : Expression tree, node by node; 2 sum_exprs + 0 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_14(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_0, SHIFTED_LIMBS_A0_A6) = 1*(a0 + s) + 2^56*(a1 + s) + 2^112*(a2 + s) + 0*(a3 + s) + 0*(a4 + s) + 0*(a5 + s) + 0*(a6 + s)
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = SHIFTED_LIMBS_A0_A6 = (a0..a6 @ rotation 0) + 2^112
                //     s = 2^112
                let e := sum_exprs(COEFF_RUN_0, SHIFTED_LIMBS_A0_A6)                                             // e = sum_exprs(COEFF_RUN_0, SHIFTED_LIMBS_A0_A6)
                // sum_exprs(COEFF_RUN_0, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 0*a10 + 0*a11 + 0*a12 + 0*a13
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_0, LIMBS_A7_A13)), r)                                  // - (sum_exprs(COEFF_RUN_0, LIMBS_A7_A13))
                e := addmod(e, sub(r, mload(QC_19)), r)                                                          // - 2^112
                e := addmod(e, sub(r, mulmod(mload(EV_A7_NEXT), mload(QC_9), r)), r)                             // - (a7_next * 0x241eabfffeb153ffffb9feffffffffaaab)
                e := addmod(e, sub(r, mload(QC_20)), r)                                                          // - 0xd9d44a30b019261257667fde3844a8cd6
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A8_NEXT), mload(QC_21), r), mload(QC_12), r)), r)   // - ((a8_next + (-0x907aaffffec54fffff)) * 2^134)
                mstore(Q_BUCKET_5, addmod(mload(Q_BUCKET_5), mulmod(mload(YP_34), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 15  (of m = 49)
            //   source : cs.gates()[6] "Foreign-field normalization" polynomial[1]
            //   bucket : Some(21) = simple selector, fixed column 21  ->  Q_BUCKET_5
            //   weight : y_pow = y^33 = Y_POW[m-1-j]  ->  YP_33
            //   form   : Expression tree, node by node; 2 sum_exprs + 0 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_15(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_1, SHIFTED_LIMBS_A0_A6) = 1*(a0 + s) + 2^56*(a1 + s) + 2^112*(a2 + s) + 2^34*(a3 + s) + 2^90*(a4 + s) + 2^12*(a5 + s) + 2^68*(a6 + s)
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = SHIFTED_LIMBS_A0_A6 = (a0..a6 @ rotation 0) + 2^112
                //     s = 2^112
                let e := sum_exprs(COEFF_RUN_1, SHIFTED_LIMBS_A0_A6)                                             // e = sum_exprs(COEFF_RUN_1, SHIFTED_LIMBS_A0_A6)
                // sum_exprs(COEFF_RUN_1, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 2^34*a10 + 2^90*a11 + 2^12*a12 + 2^68*a13
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_1, LIMBS_A7_A13)), r)                                  // - (sum_exprs(COEFF_RUN_1, LIMBS_A7_A13))
                e := addmod(e, sub(r, mload(QC_22)), r)                                                          // - 0x10010000040000100000400400001000
                e := addmod(e, sub(r, mulmod(mload(EV_A7_NEXT), mload(QC_13), r)), r)                            // - (a7_next * 0x177c3f7d3de3c5ac4921407504ff3ea33e)
                e := addmod(e, sub(r, mload(QC_23)), r)                                                          // - 0xe4214d51cb5674864a2186404505d28ef
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A9_NEXT), mload(QC_24), r), mload(QC_16), r)), r)   // - ((a9_next + (-0x5df0fdf4fb8f16c124)) * 0x3fffffffffffffffffffffffffffffffff)
                mstore(Q_BUCKET_5, addmod(mload(Q_BUCKET_5), mulmod(mload(YP_33), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 16  (of m = 49)
            //   source : cs.gates()[6] "Foreign-field normalization" polynomial[2]
            //   bucket : Some(21) = simple selector, fixed column 21  ->  Q_BUCKET_5
            //   weight : y_pow = y^32 = Y_POW[m-1-j]  ->  YP_32
            //   form   : Expression tree, node by node; 2 sum_exprs + 0 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_16(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_2, SHIFTED_LIMBS_A0_A6) = 1*(a0 + s) + 2^56*(a1 + s) + 2^112*(a2 + s) + 2^168*(a3 + s) + 2^224*(a4 + s) + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*(a5 + s) + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*(a6 + s)
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = SHIFTED_LIMBS_A0_A6 = (a0..a6 @ rotation 0) + 2^112
                //     s = 2^112
                let e := sum_exprs(COEFF_RUN_2, SHIFTED_LIMBS_A0_A6)                                             // e = sum_exprs(COEFF_RUN_2, SHIFTED_LIMBS_A0_A6)
                // sum_exprs(COEFF_RUN_2, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 2^168*a10 + 2^224*a11 + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a12 + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a13
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_2, LIMBS_A7_A13)), r)                                  // - (sum_exprs(COEFF_RUN_2, LIMBS_A7_A13))
                e := addmod(e, sub(r, mload(QC_25)), r)                                                          // - 0x7e1ea1a0ddf1b22dcc123fb286e7ff5286f332462dee25f28bd15862773f5df
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A7_NEXT), mload(QC_26), r), mload(QC_18), r)), r)   // - ((a7_next + (-0x9d835d2f3cc9e597e)) * (-0xd201000000010000))
                mstore(Q_BUCKET_5, addmod(mload(Q_BUCKET_5), mulmod(mload(YP_32), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 17  (of m = 49)
            //   source : cs.gates()[7] "Foreign-field EC is_on_curve" polynomial[0]
            //   bucket : Some(22) = simple selector, fixed column 22  ->  Q_BUCKET_6
            //   weight : y_pow = y^31 = Y_POW[m-1-j]  ->  YP_31
            //   form   : Expression tree, node by node; 3 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_17(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_NEXT) = 1*a0_next + 2^56*a1_next + 2^112*a2_next + 0*a3_next + 0*a4_next + 0*a5_next + 0*a6_next
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                let e := mulmod(QK_0x2, sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_NEXT), r)                             // e = 2 * (sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_NEXT))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G7_A0_A6_NEXT_X_A0_A6_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_0[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 0*T[3] + 0*T[4] + 0*T[5] + 0*T[6] + 0x3212e00cde6d2002b119d800000347fcb8*T[7] + 0x297784894e27525bc342b7fde37dba9366*T[8] + 0x340f2ebe380a0f5eff4360543988a61dc2*T[9] + 0x13af65741744bd7bb2c6872df2b800320*T[10] + 0x2cb9b546d20373eaf85e8f53db883cb548*T[11] + 0xc8557e86f90d0d89eed6eb5349a0f8820*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G7_A0_A6_NEXT_X_A0_A6_NEXT), r)      // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G7_A0_A6_NEXT_X_A0_A6_NEXT)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G7_A0_A6_X_A7_A13) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_0[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 0*T[3] + 0*T[4] + 0*T[5] + 0*T[6] + 0x3212e00cde6d2002b119d800000347fcb8*T[7] + 0x297784894e27525bc342b7fde37dba9366*T[8] + 0x340f2ebe380a0f5eff4360543988a61dc2*T[9] + 0x13af65741744bd7bb2c6872df2b800320*T[10] + 0x2cb9b546d20373eaf85e8f53db883cb548*T[11] + 0xc8557e86f90d0d89eed6eb5349a0f8820*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6 = a0..a6 @ rotation 0,  ys = LIMBS_A7_A13 = a7..a13 @ rotation 0
                let t1 := sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G7_A0_A6_X_A7_A13)                        // t1 = sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G7_A0_A6_X_A7_A13)
                // sum_exprs(COEFF_RUN_0, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 0*a10 + 0*a11 + 0*a12 + 0*a13
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                t1 := addmod(t1, sum_exprs(COEFF_RUN_0, LIMBS_A7_A13), r)                                        // + sum_exprs(COEFF_RUN_0, LIMBS_A7_A13)
                // sum_exprs(COEFF_RUN_0, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 0*a3 + 0*a4 + 0*a5 + 0*a6
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                t1 := addmod(t1, sum_exprs(COEFF_RUN_0, LIMBS_A0_A6), r)                                         // + sum_exprs(COEFF_RUN_0, LIMBS_A0_A6)
                t1 := addmod(t1, QK_0x4, r)                                                                      // + 4
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                e := addmod(e, sub(r, mulmod(mload(EV_A7_NEXT), mload(QC_9), r)), r)                             // - (a7_next * 0x241eabfffeb153ffffb9feffffffffaaab)
                e := addmod(e, sub(r, mload(QC_27)), r)                                                          // - 0x1f53095bc816b88409087d2053790d3087
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A8_NEXT), mload(QC_28), r), mload(QC_12), r)), r)   // - ((a8_next + (-0x15de5fe9c18215bc855953fc4401c0)) * 2^134)
                e := mulmod(mload(EV_A10_NEXT), e, r)                                                            // e = a10_next * e
                mstore(Q_BUCKET_6, addmod(mload(Q_BUCKET_6), mulmod(mload(YP_31), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 18  (of m = 49)
            //   source : cs.gates()[7] "Foreign-field EC is_on_curve" polynomial[1]
            //   bucket : Some(22) = simple selector, fixed column 22  ->  Q_BUCKET_6
            //   weight : y_pow = y^30 = Y_POW[m-1-j]  ->  YP_30
            //   form   : Expression tree, node by node; 3 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_18(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_NEXT) = 1*a0_next + 2^56*a1_next + 2^112*a2_next + 2^34*a3_next + 2^90*a4_next + 2^12*a5_next + 2^68*a6_next
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                let e := mulmod(QK_0x2, sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_NEXT), r)                             // e = 2 * (sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_NEXT))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G7_A0_A6_NEXT_X_A0_A6_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_1[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^34*T[3] + 2^90*T[4] + 2^12*T[5] + 2^68*T[6] + 0x10ff0726c5de281020ad8016cf6f691213*T[7] + 0x2c64068790f917282347187665718b04c8*T[8] + 0x27241bb5338dce8a77499428839473bf3a*T[9] + 0x2b7c4a26a1c7ae6fc4b499d04e4a463c4b*T[10] + 0x274bc40fcf526be95333a8c22c79465298*T[11] + 0x2a5ee6db49930276e2939d1c43ac82f744*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G7_A0_A6_NEXT_X_A0_A6_NEXT), r)      // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G7_A0_A6_NEXT_X_A0_A6_NEXT)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G7_A0_A6_X_A7_A13) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_1[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^34*T[3] + 2^90*T[4] + 2^12*T[5] + 2^68*T[6] + 0x10ff0726c5de281020ad8016cf6f691213*T[7] + 0x2c64068790f917282347187665718b04c8*T[8] + 0x27241bb5338dce8a77499428839473bf3a*T[9] + 0x2b7c4a26a1c7ae6fc4b499d04e4a463c4b*T[10] + 0x274bc40fcf526be95333a8c22c79465298*T[11] + 0x2a5ee6db49930276e2939d1c43ac82f744*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6 = a0..a6 @ rotation 0,  ys = LIMBS_A7_A13 = a7..a13 @ rotation 0
                let t1 := sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G7_A0_A6_X_A7_A13)                        // t1 = sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G7_A0_A6_X_A7_A13)
                // sum_exprs(COEFF_RUN_1, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 2^34*a10 + 2^90*a11 + 2^12*a12 + 2^68*a13
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                t1 := addmod(t1, sum_exprs(COEFF_RUN_1, LIMBS_A7_A13), r)                                        // + sum_exprs(COEFF_RUN_1, LIMBS_A7_A13)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 2^34*a3 + 2^90*a4 + 2^12*a5 + 2^68*a6
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                t1 := addmod(t1, sum_exprs(COEFF_RUN_1, LIMBS_A0_A6), r)                                         // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A6)
                t1 := addmod(t1, QK_0x4, r)                                                                      // + 4
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                e := addmod(e, sub(r, mulmod(mload(EV_A7_NEXT), mload(QC_13), r)), r)                            // - (a7_next * 0x177c3f7d3de3c5ac4921407504ff3ea33e)
                e := addmod(e, sub(r, mload(QC_29)), r)                                                          // - 0x41148c6213eb9ec19e71ca82a6505638f
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A9_NEXT), mload(QC_30), r), mload(QC_16), r)), r)   // - ((a9_next + (-0x114eb80a97c8a363e55ad7aad3f24b)) * 0x3fffffffffffffffffffffffffffffffff)
                e := mulmod(mload(EV_A10_NEXT), e, r)                                                            // e = a10_next * e
                mstore(Q_BUCKET_6, addmod(mload(Q_BUCKET_6), mulmod(mload(YP_30), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 19  (of m = 49)
            //   source : cs.gates()[7] "Foreign-field EC is_on_curve" polynomial[2]
            //   bucket : Some(22) = simple selector, fixed column 22  ->  Q_BUCKET_6
            //   weight : y_pow = y^29 = Y_POW[m-1-j]  ->  YP_29
            //   form   : Expression tree, node by node; 3 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_19(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_NEXT) = 1*a0_next + 2^56*a1_next + 2^112*a2_next + 2^168*a3_next + 2^224*a4_next + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a5_next + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a6_next
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                let e := mulmod(QK_0x2, sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_NEXT), r)                             // e = 2 * (sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_NEXT))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G7_A0_A6_NEXT_X_A0_A6_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_2[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^168*T[3] + 2^224*T[4] + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*T[5] + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*T[6] + 0x1ec1c0519185dfe86132d479c76d0786e1e037d0b05ca47648a1c5d29492c9b*T[7] + 0x1e179025ca2470882b34e63940ccbd7ad9090bf414d43b696e093b5a8782528f*T[8] + 0x4298bfee9a84c8ef8e83702075cb1abeb576f146636342e3db9ea6b0a4adf29d*T[9] + 0x3c83b078e9abed278d042acc8f3bd21e228716f04be96af8025da860e2d1bba9*T[10] + 0x427868260f487d1ef07edaadf37f5dbe705bd1318290f2577ae756b009c24f11*T[11] + 0x3020e6a35e595abd22838beeadc45cfcb0545d85ca0ab2c59d44c203fac84a7*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G7_A0_A6_NEXT_X_A0_A6_NEXT), r)      // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G7_A0_A6_NEXT_X_A0_A6_NEXT)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G7_A0_A6_X_A7_A13) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_2[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^168*T[3] + 2^224*T[4] + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*T[5] + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*T[6] + 0x1ec1c0519185dfe86132d479c76d0786e1e037d0b05ca47648a1c5d29492c9b*T[7] + 0x1e179025ca2470882b34e63940ccbd7ad9090bf414d43b696e093b5a8782528f*T[8] + 0x4298bfee9a84c8ef8e83702075cb1abeb576f146636342e3db9ea6b0a4adf29d*T[9] + 0x3c83b078e9abed278d042acc8f3bd21e228716f04be96af8025da860e2d1bba9*T[10] + 0x427868260f487d1ef07edaadf37f5dbe705bd1318290f2577ae756b009c24f11*T[11] + 0x3020e6a35e595abd22838beeadc45cfcb0545d85ca0ab2c59d44c203fac84a7*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6 = a0..a6 @ rotation 0,  ys = LIMBS_A7_A13 = a7..a13 @ rotation 0
                let t1 := sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G7_A0_A6_X_A7_A13)                        // t1 = sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G7_A0_A6_X_A7_A13)
                // sum_exprs(COEFF_RUN_2, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 2^168*a10 + 2^224*a11 + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a12 + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a13
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                t1 := addmod(t1, sum_exprs(COEFF_RUN_2, LIMBS_A7_A13), r)                                        // + sum_exprs(COEFF_RUN_2, LIMBS_A7_A13)
                // sum_exprs(COEFF_RUN_2, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 2^168*a3 + 2^224*a4 + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a5 + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a6
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                t1 := addmod(t1, sum_exprs(COEFF_RUN_2, LIMBS_A0_A6), r)                                         // + sum_exprs(COEFF_RUN_2, LIMBS_A0_A6)
                t1 := addmod(t1, QK_0x4, r)                                                                      // + 4
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A7_NEXT), mload(QC_31), r), mload(QC_18), r)), r)   // - ((a7_next + (-0x5d3794d6068559a12a24903436e6b)) * (-0xd201000000010000))
                e := mulmod(mload(EV_A10_NEXT), e, r)                                                            // e = a10_next * e
                mstore(Q_BUCKET_6, addmod(mload(Q_BUCKET_6), mulmod(mload(YP_29), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 20  (of m = 49)
            //   source : cs.gates()[8] "Foreign-field EC lambda slope" polynomial[0]
            //   bucket : Some(23) = simple selector, fixed column 23  ->  Q_BUCKET_7
            //   weight : y_pow = y^28 = Y_POW[m-1-j]  ->  YP_28
            //   form   : Expression tree, node by node; 4 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_20(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mload(EV_A10_NEXT), sub(r, QK_0x1), r)                                           // e = a10_next - 1
                // sum_exprs(COEFF_RUN_0, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 0*a10 + 0*a11 + 0*a12 + 0*a13
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                e := addmod(e, mulmod(mload(EV_A10_NEXT), sum_exprs(COEFF_RUN_0, LIMBS_A7_A13), r), r)           // + a10_next * (sum_exprs(COEFF_RUN_0, LIMBS_A7_A13))
                // sum_exprs(COEFF_RUN_0, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 0*a3 + 0*a4 + 0*a5 + 0*a6
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_0, LIMBS_A0_A6)), r)                                   // - (sum_exprs(COEFF_RUN_0, LIMBS_A0_A6))
                // sum_exprs(COEFF_RUN_0, LIMBS_A7_A13_PREV) = 1*a7_prev + 2^56*a8_prev + 2^112*a9_prev + 0*a10_prev + 0*a11_prev + 0*a12_prev + 0*a13_prev
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13_PREV = a7..a13 @ rotation -1
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_0, LIMBS_A7_A13_PREV)), r)                             // - (sum_exprs(COEFF_RUN_0, LIMBS_A7_A13_PREV))
                // sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_PREV) = 1*a0_prev + 2^56*a1_prev + 2^112*a2_prev + 0*a3_prev + 0*a4_prev + 0*a5_prev + 0*a6_prev
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_PREV = a0..a6 @ rotation -1
                e := addmod(e, sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_PREV), r)                                      // + sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_PREV)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G8_A0_A6_NEXT_X_A7_A13_PREV) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_0[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 0*T[3] + 0*T[4] + 0*T[5] + 0*T[6] + 0x3212e00cde6d2002b119d800000347fcb8*T[7] + 0x297784894e27525bc342b7fde37dba9366*T[8] + 0x340f2ebe380a0f5eff4360543988a61dc2*T[9] + 0x13af65741744bd7bb2c6872df2b800320*T[10] + 0x2cb9b546d20373eaf85e8f53db883cb548*T[11] + 0xc8557e86f90d0d89eed6eb5349a0f8820*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A7_A13_PREV = a7..a13 @ rotation -1
                e := addmod(e, sub(r, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G8_A0_A6_NEXT_X_A7_A13_PREV)), r) // - (sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G8_A0_A6_NEXT_X_A7_A13_PREV))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G8_A0_A6_NEXT_X_A0_A6_PREV) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_0[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 0*T[3] + 0*T[4] + 0*T[5] + 0*T[6] + 0x3212e00cde6d2002b119d800000347fcb8*T[7] + 0x297784894e27525bc342b7fde37dba9366*T[8] + 0x340f2ebe380a0f5eff4360543988a61dc2*T[9] + 0x13af65741744bd7bb2c6872df2b800320*T[10] + 0x2cb9b546d20373eaf85e8f53db883cb548*T[11] + 0xc8557e86f90d0d89eed6eb5349a0f8820*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A0_A6_PREV = a0..a6 @ rotation -1
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G8_A0_A6_NEXT_X_A0_A6_PREV), r)      // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G8_A0_A6_NEXT_X_A0_A6_PREV)
                e := addmod(e, sub(r, mulmod(mload(EV_A7_NEXT), mload(QC_9), r)), r)                             // - (a7_next * 0x241eabfffeb153ffffb9feffffffffaaab)
                e := addmod(e, sub(r, mload(QC_32)), r)                                                          // - 0x1165e968a683d886ba225520537c552d3f
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A8_NEXT), mload(QC_33), r), mload(QC_12), r)), r)   // - ((a8_next + (-0x15de5fe9c18215bc855957fc4401c0)) * 2^134)
                e := mulmod(mload(EV_A10_NEXT), e, r)                                                            // e = a10_next * e
                mstore(Q_BUCKET_7, addmod(mload(Q_BUCKET_7), mulmod(mload(YP_28), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 21  (of m = 49)
            //   source : cs.gates()[8] "Foreign-field EC lambda slope" polynomial[1]
            //   bucket : Some(23) = simple selector, fixed column 23  ->  Q_BUCKET_7
            //   weight : y_pow = y^27 = Y_POW[m-1-j]  ->  YP_27
            //   form   : Expression tree, node by node; 4 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_21(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mload(EV_A10_NEXT), sub(r, QK_0x1), r)                                           // e = a10_next - 1
                // sum_exprs(COEFF_RUN_1, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 2^34*a10 + 2^90*a11 + 2^12*a12 + 2^68*a13
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                e := addmod(e, mulmod(mload(EV_A10_NEXT), sum_exprs(COEFF_RUN_1, LIMBS_A7_A13), r), r)           // + a10_next * (sum_exprs(COEFF_RUN_1, LIMBS_A7_A13))
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 2^34*a3 + 2^90*a4 + 2^12*a5 + 2^68*a6
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_1, LIMBS_A0_A6)), r)                                   // - (sum_exprs(COEFF_RUN_1, LIMBS_A0_A6))
                // sum_exprs(COEFF_RUN_1, LIMBS_A7_A13_PREV) = 1*a7_prev + 2^56*a8_prev + 2^112*a9_prev + 2^34*a10_prev + 2^90*a11_prev + 2^12*a12_prev + 2^68*a13_prev
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13_PREV = a7..a13 @ rotation -1
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_1, LIMBS_A7_A13_PREV)), r)                             // - (sum_exprs(COEFF_RUN_1, LIMBS_A7_A13_PREV))
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_PREV) = 1*a0_prev + 2^56*a1_prev + 2^112*a2_prev + 2^34*a3_prev + 2^90*a4_prev + 2^12*a5_prev + 2^68*a6_prev
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_PREV = a0..a6 @ rotation -1
                e := addmod(e, sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_PREV), r)                                      // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_PREV)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G8_A0_A6_NEXT_X_A7_A13_PREV) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_1[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^34*T[3] + 2^90*T[4] + 2^12*T[5] + 2^68*T[6] + 0x10ff0726c5de281020ad8016cf6f691213*T[7] + 0x2c64068790f917282347187665718b04c8*T[8] + 0x27241bb5338dce8a77499428839473bf3a*T[9] + 0x2b7c4a26a1c7ae6fc4b499d04e4a463c4b*T[10] + 0x274bc40fcf526be95333a8c22c79465298*T[11] + 0x2a5ee6db49930276e2939d1c43ac82f744*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A7_A13_PREV = a7..a13 @ rotation -1
                e := addmod(e, sub(r, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G8_A0_A6_NEXT_X_A7_A13_PREV)), r) // - (sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G8_A0_A6_NEXT_X_A7_A13_PREV))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G8_A0_A6_NEXT_X_A0_A6_PREV) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_1[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^34*T[3] + 2^90*T[4] + 2^12*T[5] + 2^68*T[6] + 0x10ff0726c5de281020ad8016cf6f691213*T[7] + 0x2c64068790f917282347187665718b04c8*T[8] + 0x27241bb5338dce8a77499428839473bf3a*T[9] + 0x2b7c4a26a1c7ae6fc4b499d04e4a463c4b*T[10] + 0x274bc40fcf526be95333a8c22c79465298*T[11] + 0x2a5ee6db49930276e2939d1c43ac82f744*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A0_A6_PREV = a0..a6 @ rotation -1
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G8_A0_A6_NEXT_X_A0_A6_PREV), r)      // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G8_A0_A6_NEXT_X_A0_A6_PREV)
                e := addmod(e, sub(r, mulmod(mload(EV_A7_NEXT), mload(QC_13), r)), r)                            // - (a7_next * 0x177c3f7d3de3c5ac4921407504ff3ea33e)
                e := addmod(e, sub(r, mload(QC_34)), r)                                                          // - 0x15004fece71ce1fc3a949cbef9d46e75a2
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A9_NEXT), mload(QC_35), r), mload(QC_16), r)), r)   // - ((a9_next + (-0x114eb80a97c8a363e55adbaad4024b)) * 0x3fffffffffffffffffffffffffffffffff)
                e := mulmod(mload(EV_A10_NEXT), e, r)                                                            // e = a10_next * e
                mstore(Q_BUCKET_7, addmod(mload(Q_BUCKET_7), mulmod(mload(YP_27), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 22  (of m = 49)
            //   source : cs.gates()[8] "Foreign-field EC lambda slope" polynomial[2]
            //   bucket : Some(23) = simple selector, fixed column 23  ->  Q_BUCKET_7
            //   weight : y_pow = y^26 = Y_POW[m-1-j]  ->  YP_26
            //   form   : Expression tree, node by node; 4 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_22(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mload(EV_A10_NEXT), sub(r, QK_0x1), r)                                           // e = a10_next - 1
                // sum_exprs(COEFF_RUN_2, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 2^168*a10 + 2^224*a11 + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a12 + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a13
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                e := addmod(e, mulmod(mload(EV_A10_NEXT), sum_exprs(COEFF_RUN_2, LIMBS_A7_A13), r), r)           // + a10_next * (sum_exprs(COEFF_RUN_2, LIMBS_A7_A13))
                // sum_exprs(COEFF_RUN_2, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 2^168*a3 + 2^224*a4 + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a5 + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a6
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_2, LIMBS_A0_A6)), r)                                   // - (sum_exprs(COEFF_RUN_2, LIMBS_A0_A6))
                // sum_exprs(COEFF_RUN_2, LIMBS_A7_A13_PREV) = 1*a7_prev + 2^56*a8_prev + 2^112*a9_prev + 2^168*a10_prev + 2^224*a11_prev + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a12_prev + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a13_prev
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13_PREV = a7..a13 @ rotation -1
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_2, LIMBS_A7_A13_PREV)), r)                             // - (sum_exprs(COEFF_RUN_2, LIMBS_A7_A13_PREV))
                // sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_PREV) = 1*a0_prev + 2^56*a1_prev + 2^112*a2_prev + 2^168*a3_prev + 2^224*a4_prev + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a5_prev + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a6_prev
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_PREV = a0..a6 @ rotation -1
                e := addmod(e, sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_PREV), r)                                      // + sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_PREV)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G8_A0_A6_NEXT_X_A7_A13_PREV) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_2[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^168*T[3] + 2^224*T[4] + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*T[5] + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*T[6] + 0x1ec1c0519185dfe86132d479c76d0786e1e037d0b05ca47648a1c5d29492c9b*T[7] + 0x1e179025ca2470882b34e63940ccbd7ad9090bf414d43b696e093b5a8782528f*T[8] + 0x4298bfee9a84c8ef8e83702075cb1abeb576f146636342e3db9ea6b0a4adf29d*T[9] + 0x3c83b078e9abed278d042acc8f3bd21e228716f04be96af8025da860e2d1bba9*T[10] + 0x427868260f487d1ef07edaadf37f5dbe705bd1318290f2577ae756b009c24f11*T[11] + 0x3020e6a35e595abd22838beeadc45cfcb0545d85ca0ab2c59d44c203fac84a7*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A7_A13_PREV = a7..a13 @ rotation -1
                e := addmod(e, sub(r, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G8_A0_A6_NEXT_X_A7_A13_PREV)), r) // - (sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G8_A0_A6_NEXT_X_A7_A13_PREV))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G8_A0_A6_NEXT_X_A0_A6_PREV) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_2[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^168*T[3] + 2^224*T[4] + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*T[5] + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*T[6] + 0x1ec1c0519185dfe86132d479c76d0786e1e037d0b05ca47648a1c5d29492c9b*T[7] + 0x1e179025ca2470882b34e63940ccbd7ad9090bf414d43b696e093b5a8782528f*T[8] + 0x4298bfee9a84c8ef8e83702075cb1abeb576f146636342e3db9ea6b0a4adf29d*T[9] + 0x3c83b078e9abed278d042acc8f3bd21e228716f04be96af8025da860e2d1bba9*T[10] + 0x427868260f487d1ef07edaadf37f5dbe705bd1318290f2577ae756b009c24f11*T[11] + 0x3020e6a35e595abd22838beeadc45cfcb0545d85ca0ab2c59d44c203fac84a7*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A0_A6_PREV = a0..a6 @ rotation -1
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G8_A0_A6_NEXT_X_A0_A6_PREV), r)      // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G8_A0_A6_NEXT_X_A0_A6_PREV)
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A7_NEXT), mload(QC_36), r), mload(QC_18), r)), r)   // - ((a7_next + (-0x5d3794d6068559a12a24903437843)) * (-0xd201000000010000))
                e := mulmod(mload(EV_A10_NEXT), e, r)                                                            // e = a10_next * e
                mstore(Q_BUCKET_7, addmod(mload(Q_BUCKET_7), mulmod(mload(YP_26), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 23  (of m = 49)
            //   source : cs.gates()[9] "Foreign-field EC assert_tangent" polynomial[0]
            //   bucket : Some(24) = simple selector, fixed column 24  ->  Q_BUCKET_8
            //   weight : y_pow = y^25 = Y_POW[m-1-j]  ->  YP_25
            //   form   : Expression tree, node by node; 3 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_23(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_0, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 0*a3 + 0*a4 + 0*a5 + 0*a6
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                let e := mulmod(QK_0x2, sum_exprs(COEFF_RUN_0, LIMBS_A0_A6), r)                                  // e = 2 * (sum_exprs(COEFF_RUN_0, LIMBS_A0_A6))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G9_A0_A6_X_A0_A6) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_0[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 0*T[3] + 0*T[4] + 0*T[5] + 0*T[6] + 0x3212e00cde6d2002b119d800000347fcb8*T[7] + 0x297784894e27525bc342b7fde37dba9366*T[8] + 0x340f2ebe380a0f5eff4360543988a61dc2*T[9] + 0x13af65741744bd7bb2c6872df2b800320*T[10] + 0x2cb9b546d20373eaf85e8f53db883cb548*T[11] + 0xc8557e86f90d0d89eed6eb5349a0f8820*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6 = a0..a6 @ rotation 0,  ys = LIMBS_A0_A6 = a0..a6 @ rotation 0
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G9_A0_A6_X_A0_A6), r)                // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G9_A0_A6_X_A0_A6)
                e := mulmod(QK_0x3, e, r)                                                                        // e = 3 * e
                e := addmod(e, QK_0x1, r)                                                                        // + 1
                // sum_exprs(COEFF_RUN_0, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 0*a10 + 0*a11 + 0*a12 + 0*a13
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                let t1 := sum_exprs(COEFF_RUN_0, LIMBS_A7_A13)                                                   // t1 = sum_exprs(COEFF_RUN_0, LIMBS_A7_A13)
                // sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_NEXT) = 1*a0_next + 2^56*a1_next + 2^112*a2_next + 0*a3_next + 0*a4_next + 0*a5_next + 0*a6_next
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                t1 := addmod(t1, sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_NEXT), r)                                    // + sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_NEXT)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G9_A0_A6_NEXT_X_A7_A13) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_0[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 0*T[3] + 0*T[4] + 0*T[5] + 0*T[6] + 0x3212e00cde6d2002b119d800000347fcb8*T[7] + 0x297784894e27525bc342b7fde37dba9366*T[8] + 0x340f2ebe380a0f5eff4360543988a61dc2*T[9] + 0x13af65741744bd7bb2c6872df2b800320*T[10] + 0x2cb9b546d20373eaf85e8f53db883cb548*T[11] + 0xc8557e86f90d0d89eed6eb5349a0f8820*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A7_A13 = a7..a13 @ rotation 0
                t1 := addmod(t1, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G9_A0_A6_NEXT_X_A7_A13), r)        // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G9_A0_A6_NEXT_X_A7_A13)
                t1 := mulmod(QK_0x2, t1, r)                                                                      // t1 = 2 * t1
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                e := addmod(e, sub(r, mulmod(mload(EV_A7_NEXT), mload(QC_9), r)), r)                             // - (a7_next * 0x241eabfffeb153ffffb9feffffffffaaab)
                e := addmod(e, sub(r, mload(QC_37)), r)                                                          // - 0x3ea612b7902d71081210fa40a6f21a610e
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A8_NEXT), mload(QC_38), r), mload(QC_12), r)), r)   // - ((a8_next + (-0x2bbcbfd383042b790ab2a7f8880381)) * 2^134)
                e := mulmod(mload(EV_A10_NEXT), e, r)                                                            // e = a10_next * e
                mstore(Q_BUCKET_8, addmod(mload(Q_BUCKET_8), mulmod(mload(YP_25), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 24  (of m = 49)
            //   source : cs.gates()[9] "Foreign-field EC assert_tangent" polynomial[1]
            //   bucket : Some(24) = simple selector, fixed column 24  ->  Q_BUCKET_8
            //   weight : y_pow = y^24 = Y_POW[m-1-j]  ->  YP_24
            //   form   : Expression tree, node by node; 3 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_24(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 2^34*a3 + 2^90*a4 + 2^12*a5 + 2^68*a6
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                let e := mulmod(QK_0x2, sum_exprs(COEFF_RUN_1, LIMBS_A0_A6), r)                                  // e = 2 * (sum_exprs(COEFF_RUN_1, LIMBS_A0_A6))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G9_A0_A6_X_A0_A6) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_1[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^34*T[3] + 2^90*T[4] + 2^12*T[5] + 2^68*T[6] + 0x10ff0726c5de281020ad8016cf6f691213*T[7] + 0x2c64068790f917282347187665718b04c8*T[8] + 0x27241bb5338dce8a77499428839473bf3a*T[9] + 0x2b7c4a26a1c7ae6fc4b499d04e4a463c4b*T[10] + 0x274bc40fcf526be95333a8c22c79465298*T[11] + 0x2a5ee6db49930276e2939d1c43ac82f744*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6 = a0..a6 @ rotation 0,  ys = LIMBS_A0_A6 = a0..a6 @ rotation 0
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G9_A0_A6_X_A0_A6), r)                // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G9_A0_A6_X_A0_A6)
                e := mulmod(QK_0x3, e, r)                                                                        // e = 3 * e
                e := addmod(e, QK_0x1, r)                                                                        // + 1
                // sum_exprs(COEFF_RUN_1, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 2^34*a10 + 2^90*a11 + 2^12*a12 + 2^68*a13
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                let t1 := sum_exprs(COEFF_RUN_1, LIMBS_A7_A13)                                                   // t1 = sum_exprs(COEFF_RUN_1, LIMBS_A7_A13)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_NEXT) = 1*a0_next + 2^56*a1_next + 2^112*a2_next + 2^34*a3_next + 2^90*a4_next + 2^12*a5_next + 2^68*a6_next
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                t1 := addmod(t1, sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_NEXT), r)                                    // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_NEXT)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G9_A0_A6_NEXT_X_A7_A13) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_1[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^34*T[3] + 2^90*T[4] + 2^12*T[5] + 2^68*T[6] + 0x10ff0726c5de281020ad8016cf6f691213*T[7] + 0x2c64068790f917282347187665718b04c8*T[8] + 0x27241bb5338dce8a77499428839473bf3a*T[9] + 0x2b7c4a26a1c7ae6fc4b499d04e4a463c4b*T[10] + 0x274bc40fcf526be95333a8c22c79465298*T[11] + 0x2a5ee6db49930276e2939d1c43ac82f744*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A7_A13 = a7..a13 @ rotation 0
                t1 := addmod(t1, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G9_A0_A6_NEXT_X_A7_A13), r)        // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G9_A0_A6_NEXT_X_A7_A13)
                t1 := mulmod(QK_0x2, t1, r)                                                                      // t1 = 2 * t1
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                e := addmod(e, sub(r, mulmod(mload(EV_A7_NEXT), mload(QC_13), r)), r)                            // - (a7_next * 0x177c3f7d3de3c5ac4921407504ff3ea33e)
                e := addmod(e, sub(r, mload(QC_39)), r)                                                          // - 0x822918c427d73d833ce395054ca0ac71e
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A9_NEXT), mload(QC_40), r), mload(QC_16), r)), r)   // - ((a9_next + (-0x229d70152f9146c7cab5af55a7e496)) * 0x3fffffffffffffffffffffffffffffffff)
                e := mulmod(mload(EV_A10_NEXT), e, r)                                                            // e = a10_next * e
                mstore(Q_BUCKET_8, addmod(mload(Q_BUCKET_8), mulmod(mload(YP_24), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 25  (of m = 49)
            //   source : cs.gates()[9] "Foreign-field EC assert_tangent" polynomial[2]
            //   bucket : Some(24) = simple selector, fixed column 24  ->  Q_BUCKET_8
            //   weight : y_pow = y^23 = Y_POW[m-1-j]  ->  YP_23
            //   form   : Expression tree, node by node; 3 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_25(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_2, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 2^168*a3 + 2^224*a4 + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a5 + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a6
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                let e := mulmod(QK_0x2, sum_exprs(COEFF_RUN_2, LIMBS_A0_A6), r)                                  // e = 2 * (sum_exprs(COEFF_RUN_2, LIMBS_A0_A6))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G9_A0_A6_X_A0_A6) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_2[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^168*T[3] + 2^224*T[4] + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*T[5] + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*T[6] + 0x1ec1c0519185dfe86132d479c76d0786e1e037d0b05ca47648a1c5d29492c9b*T[7] + 0x1e179025ca2470882b34e63940ccbd7ad9090bf414d43b696e093b5a8782528f*T[8] + 0x4298bfee9a84c8ef8e83702075cb1abeb576f146636342e3db9ea6b0a4adf29d*T[9] + 0x3c83b078e9abed278d042acc8f3bd21e228716f04be96af8025da860e2d1bba9*T[10] + 0x427868260f487d1ef07edaadf37f5dbe705bd1318290f2577ae756b009c24f11*T[11] + 0x3020e6a35e595abd22838beeadc45cfcb0545d85ca0ab2c59d44c203fac84a7*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6 = a0..a6 @ rotation 0,  ys = LIMBS_A0_A6 = a0..a6 @ rotation 0
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G9_A0_A6_X_A0_A6), r)                // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G9_A0_A6_X_A0_A6)
                e := mulmod(QK_0x3, e, r)                                                                        // e = 3 * e
                e := addmod(e, QK_0x1, r)                                                                        // + 1
                // sum_exprs(COEFF_RUN_2, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 2^168*a10 + 2^224*a11 + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a12 + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a13
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                let t1 := sum_exprs(COEFF_RUN_2, LIMBS_A7_A13)                                                   // t1 = sum_exprs(COEFF_RUN_2, LIMBS_A7_A13)
                // sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_NEXT) = 1*a0_next + 2^56*a1_next + 2^112*a2_next + 2^168*a3_next + 2^224*a4_next + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a5_next + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a6_next
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                t1 := addmod(t1, sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_NEXT), r)                                    // + sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_NEXT)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G9_A0_A6_NEXT_X_A7_A13) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_2[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^168*T[3] + 2^224*T[4] + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*T[5] + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*T[6] + 0x1ec1c0519185dfe86132d479c76d0786e1e037d0b05ca47648a1c5d29492c9b*T[7] + 0x1e179025ca2470882b34e63940ccbd7ad9090bf414d43b696e093b5a8782528f*T[8] + 0x4298bfee9a84c8ef8e83702075cb1abeb576f146636342e3db9ea6b0a4adf29d*T[9] + 0x3c83b078e9abed278d042acc8f3bd21e228716f04be96af8025da860e2d1bba9*T[10] + 0x427868260f487d1ef07edaadf37f5dbe705bd1318290f2577ae756b009c24f11*T[11] + 0x3020e6a35e595abd22838beeadc45cfcb0545d85ca0ab2c59d44c203fac84a7*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A7_A13 = a7..a13 @ rotation 0
                t1 := addmod(t1, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G9_A0_A6_NEXT_X_A7_A13), r)        // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G9_A0_A6_NEXT_X_A7_A13)
                t1 := mulmod(QK_0x2, t1, r)                                                                      // t1 = 2 * t1
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A7_NEXT), mload(QC_41), r), mload(QC_18), r)), r)   // - ((a7_next + (-0xba6f29ac0d0ab342544920686dcd6)) * (-0xd201000000010000))
                e := mulmod(mload(EV_A10_NEXT), e, r)                                                            // e = a10_next * e
                mstore(Q_BUCKET_8, addmod(mload(Q_BUCKET_8), mulmod(mload(YP_23), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 26  (of m = 49)
            //   source : cs.gates()[10] "Foreign-field EC assert_lambda_squared" polynomial[0]
            //   bucket : Some(25) = simple selector, fixed column 25  ->  Q_BUCKET_9
            //   weight : y_pow = y^22 = Y_POW[m-1-j]  ->  YP_22
            //   form   : Expression tree, node by node; 4 sum_exprs + 1 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_26(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_PREV) = 1*a0_prev + 2^56*a1_prev + 2^112*a2_prev + 0*a3_prev + 0*a4_prev + 0*a5_prev + 0*a6_prev
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_PREV = a0..a6 @ rotation -1
                let e := addmod(QK_0x2, sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_PREV), r)                             // e = 2 + sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_PREV)
                // sum_exprs(COEFF_RUN_0, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 0*a3 + 0*a4 + 0*a5 + 0*a6
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_0, LIMBS_A0_A6), r)                                           // + sum_exprs(COEFF_RUN_0, LIMBS_A0_A6)
                // sum_exprs(COEFF_RUN_0, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 0*a10 + 0*a11 + 0*a12 + 0*a13
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_0, LIMBS_A7_A13), r)                                          // + sum_exprs(COEFF_RUN_0, LIMBS_A7_A13)
                // sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_NEXT) = 1*a0_next + 2^56*a1_next + 2^112*a2_next + 0*a3_next + 0*a4_next + 0*a5_next + 0*a6_next
                //     coeffs = COEFF_RUN_0 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                e := addmod(e, sub(r, mulmod(QK_0x2, sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_NEXT), r)), r)           // - (2 * (sum_exprs(COEFF_RUN_0, LIMBS_A0_A6_NEXT)))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G10_A0_A6_NEXT_X_A0_A6_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_0[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 0*T[3] + 0*T[4] + 0*T[5] + 0*T[6] + 0x3212e00cde6d2002b119d800000347fcb8*T[7] + 0x297784894e27525bc342b7fde37dba9366*T[8] + 0x340f2ebe380a0f5eff4360543988a61dc2*T[9] + 0x13af65741744bd7bb2c6872df2b800320*T[10] + 0x2cb9b546d20373eaf85e8f53db883cb548*T[11] + 0xc8557e86f90d0d89eed6eb5349a0f8820*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                e := addmod(e, sub(r, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G10_A0_A6_NEXT_X_A0_A6_NEXT)), r) // - (sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G10_A0_A6_NEXT_X_A0_A6_NEXT))
                e := addmod(e, sub(r, mulmod(mload(EV_A7_NEXT), mload(QC_9), r)), r)                             // - (a7_next * 0x241eabfffeb153ffffb9feffffffffaaab)
                e := addmod(e, sub(r, mload(QC_27)), r)                                                          // - 0x1f53095bc816b88409087d2053790d3087
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A8_NEXT), mload(QC_42), r), mload(QC_12), r)), r)   // - ((a8_next + (-0x115a8a69c1abeb3c8562141c4401c0)) * 2^134)
                e := mulmod(mload(EV_A10_NEXT), e, r)                                                            // e = a10_next * e
                mstore(Q_BUCKET_9, addmod(mload(Q_BUCKET_9), mulmod(mload(YP_22), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 27  (of m = 49)
            //   source : cs.gates()[10] "Foreign-field EC assert_lambda_squared" polynomial[1]
            //   bucket : Some(25) = simple selector, fixed column 25  ->  Q_BUCKET_9
            //   weight : y_pow = y^21 = Y_POW[m-1-j]  ->  YP_21
            //   form   : Expression tree, node by node; 4 sum_exprs + 1 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_27(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_PREV) = 1*a0_prev + 2^56*a1_prev + 2^112*a2_prev + 2^34*a3_prev + 2^90*a4_prev + 2^12*a5_prev + 2^68*a6_prev
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_PREV = a0..a6 @ rotation -1
                let e := addmod(QK_0x2, sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_PREV), r)                             // e = 2 + sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_PREV)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 2^34*a3 + 2^90*a4 + 2^12*a5 + 2^68*a6
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_1, LIMBS_A0_A6), r)                                           // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A6)
                // sum_exprs(COEFF_RUN_1, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 2^34*a10 + 2^90*a11 + 2^12*a12 + 2^68*a13
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_1, LIMBS_A7_A13), r)                                          // + sum_exprs(COEFF_RUN_1, LIMBS_A7_A13)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_NEXT) = 1*a0_next + 2^56*a1_next + 2^112*a2_next + 2^34*a3_next + 2^90*a4_next + 2^12*a5_next + 2^68*a6_next
                //     coeffs = COEFF_RUN_1 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                e := addmod(e, sub(r, mulmod(QK_0x2, sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_NEXT), r)), r)           // - (2 * (sum_exprs(COEFF_RUN_1, LIMBS_A0_A6_NEXT)))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G10_A0_A6_NEXT_X_A0_A6_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_1[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^34*T[3] + 2^90*T[4] + 2^12*T[5] + 2^68*T[6] + 0x10ff0726c5de281020ad8016cf6f691213*T[7] + 0x2c64068790f917282347187665718b04c8*T[8] + 0x27241bb5338dce8a77499428839473bf3a*T[9] + 0x2b7c4a26a1c7ae6fc4b499d04e4a463c4b*T[10] + 0x274bc40fcf526be95333a8c22c79465298*T[11] + 0x2a5ee6db49930276e2939d1c43ac82f744*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                e := addmod(e, sub(r, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G10_A0_A6_NEXT_X_A0_A6_NEXT)), r) // - (sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G10_A0_A6_NEXT_X_A0_A6_NEXT))
                e := addmod(e, sub(r, mulmod(mload(EV_A7_NEXT), mload(QC_13), r)), r)                            // - (a7_next * 0x177c3f7d3de3c5ac4921407504ff3ea33e)
                e := addmod(e, sub(r, mload(QC_29)), r)                                                          // - 0x41148c6213eb9ec19e71ca82a6505638f
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A9_NEXT), mload(QC_43), r), mload(QC_16), r)), r)   // - ((a9_next + (-0xe5f301af00c2aae5c36af9c335263)) * 0x3fffffffffffffffffffffffffffffffff)
                e := mulmod(mload(EV_A10_NEXT), e, r)                                                            // e = a10_next * e
                mstore(Q_BUCKET_9, addmod(mload(Q_BUCKET_9), mulmod(mload(YP_21), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 28  (of m = 49)
            //   source : cs.gates()[10] "Foreign-field EC assert_lambda_squared" polynomial[2]
            //   bucket : Some(25) = simple selector, fixed column 25  ->  Q_BUCKET_9
            //   weight : y_pow = y^20 = Y_POW[m-1-j]  ->  YP_20
            //   form   : Expression tree, node by node; 4 sum_exprs + 1 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_28(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_PREV) = 1*a0_prev + 2^56*a1_prev + 2^112*a2_prev + 2^168*a3_prev + 2^224*a4_prev + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a5_prev + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a6_prev
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_PREV = a0..a6 @ rotation -1
                let e := addmod(QK_0x2, sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_PREV), r)                             // e = 2 + sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_PREV)
                // sum_exprs(COEFF_RUN_2, LIMBS_A0_A6) = 1*a0 + 2^56*a1 + 2^112*a2 + 2^168*a3 + 2^224*a4 + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a5 + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a6
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6 = a0..a6 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_2, LIMBS_A0_A6), r)                                           // + sum_exprs(COEFF_RUN_2, LIMBS_A0_A6)
                // sum_exprs(COEFF_RUN_2, LIMBS_A7_A13) = 1*a7 + 2^56*a8 + 2^112*a9 + 2^168*a10 + 2^224*a11 + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a12 + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a13
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A7_A13 = a7..a13 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_2, LIMBS_A7_A13), r)                                          // + sum_exprs(COEFF_RUN_2, LIMBS_A7_A13)
                // sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_NEXT) = 1*a0_next + 2^56*a1_next + 2^112*a2_next + 2^168*a3_next + 2^224*a4_next + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*a5_next + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*a6_next
                //     coeffs = COEFF_RUN_2 (VK table, 7 words, zeros kept), exprs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                e := addmod(e, sub(r, mulmod(QK_0x2, sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_NEXT), r)), r)           // - (2 * (sum_exprs(COEFF_RUN_2, LIMBS_A0_A6_NEXT)))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G10_A0_A6_NEXT_X_A0_A6_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_2[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^56*T[1] + 2^112*T[2] + 2^168*T[3] + 2^224*T[4] + 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c*T[5] + 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b*T[6] + 0x1ec1c0519185dfe86132d479c76d0786e1e037d0b05ca47648a1c5d29492c9b*T[7] + 0x1e179025ca2470882b34e63940ccbd7ad9090bf414d43b696e093b5a8782528f*T[8] + 0x4298bfee9a84c8ef8e83702075cb1abeb576f146636342e3db9ea6b0a4adf29d*T[9] + 0x3c83b078e9abed278d042acc8f3bd21e228716f04be96af8025da860e2d1bba9*T[10] + 0x427868260f487d1ef07edaadf37f5dbe705bd1318290f2577ae756b009c24f11*T[11] + 0x3020e6a35e595abd22838beeadc45cfcb0545d85ca0ab2c59d44c203fac84a7*T[12]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1,  ys = LIMBS_A0_A6_NEXT = a0..a6 @ rotation 1
                e := addmod(e, sub(r, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G10_A0_A6_NEXT_X_A0_A6_NEXT)), r) // - (sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G10_A0_A6_NEXT_X_A0_A6_NEXT))
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A7_NEXT), mload(QC_31), r), mload(QC_18), r)), r)   // - ((a7_next + (-0x5d3794d6068559a12a24903436e6b)) * (-0xd201000000010000))
                e := mulmod(mload(EV_A10_NEXT), e, r)                                                            // e = a10_next * e
                mstore(Q_BUCKET_9, addmod(mload(Q_BUCKET_9), mulmod(mload(YP_20), e, r), r))
            }
            
            // sum_exprs(coeffs, exprs)   circuits/src/field/foreign/util.rs sum_exprs
            //   Rust: exprs.zip(coeffs).map(|(v, b)| Constant(b) * v).fold(0, |acc, e| acc + e)
            //   = sum_i coeffs[i] * exprs[i] over a VK coefficient run and a limb vector (memory pointers).
            //   Zero coefficients are multiplied, not skipped (the Rust tree drops them; the value is the same).
            function sum_exprs(coeffs, exprs) -> s {
                // Never taken (the first operand is a non-zero memory pointer). The dead self call makes
                // the function recursive, which keeps solc from inlining or cloning it per call site.
                if iszero(coeffs) { s := sum_exprs(coeffs, exprs) leave }
                let r := mload(Q_R_MPTR)
                s := mulmod(mload(coeffs), mload(exprs), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0x20)), mload(add(exprs, 0x20)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0x40)), mload(add(exprs, 0x40)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0x60)), mload(add(exprs, 0x60)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0x80)), mload(add(exprs, 0x80)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0xa0)), mload(add(exprs, 0xa0)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0xc0)), mload(add(exprs, 0xc0)), r), r)
            }
            // sum_exprs_by_degree(coeffs, t)   sum_exprs over pair_wise_prod(xs, ys) after grouping by i+j
            //   = sum_t coeffs[t] * T[t], T = pair_wise_prod_by_degree(xs, ys); valid because the generator checked
            //   on the actual constants that the coefficient of xs[i]*ys[j] depends only on i+j (coeffs[i+j]).
            function sum_exprs_by_degree(coeffs, t) -> s {
                // Never taken (the first operand is a non-zero memory pointer). The dead self call makes
                // the function recursive, which keeps solc from inlining or cloning it per call site.
                if iszero(coeffs) { s := sum_exprs_by_degree(coeffs, t) leave }
                let r := mload(Q_R_MPTR)
                s := mulmod(mload(coeffs), mload(t), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0x20)), mload(add(t, 0x20)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0x40)), mload(add(t, 0x40)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0x60)), mload(add(t, 0x60)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0x80)), mload(add(t, 0x80)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0xa0)), mload(add(t, 0xa0)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0xc0)), mload(add(t, 0xc0)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0xe0)), mload(add(t, 0xe0)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0x100)), mload(add(t, 0x100)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0x120)), mload(add(t, 0x120)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0x140)), mload(add(t, 0x140)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0x160)), mload(add(t, 0x160)), r), r)
                s := addmod(s, mulmod(mload(add(coeffs, 0x180)), mload(add(t, 0x180)), r), r)
            }
            // pair_wise_prod_by_degree(t, xs, ys)   circuits/src/field/foreign/util.rs pair_wise_prod
            //   pair_wise_prod(xs, ys) = [xs[i] * ys[j] for i, for j]; writes T[k] = sum_{i+j=k} xs[i] * ys[j]
            //   (every product once, summed by degree). Computed once per gate and pair of vectors.
            function pair_wise_prod_by_degree(t, xs, ys) {
                // Never taken (the first operand is a non-zero memory pointer). The dead self call makes
                // the function recursive, which keeps solc from inlining or cloning it per call site.
                if iszero(t) { pair_wise_prod_by_degree(t, xs, ys) leave }
                let r := mload(Q_R_MPTR)
                let s
                // T[0] = xs[0]*ys[0]
                s := mulmod(mload(xs), mload(ys), r)
                mstore(t, s)
                // T[1] = xs[0]*ys[1] + xs[1]*ys[0]
                s := mulmod(mload(xs), mload(add(ys, 0x20)), r)
                s := addmod(s, mulmod(mload(add(xs, 0x20)), mload(ys), r), r)
                mstore(add(t, 0x20), s)
                // T[2] = xs[0]*ys[2] + xs[1]*ys[1] + xs[2]*ys[0]
                s := mulmod(mload(xs), mload(add(ys, 0x40)), r)
                s := addmod(s, mulmod(mload(add(xs, 0x20)), mload(add(ys, 0x20)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x40)), mload(ys), r), r)
                mstore(add(t, 0x40), s)
                // T[3] = xs[0]*ys[3] + xs[1]*ys[2] + xs[2]*ys[1] + xs[3]*ys[0]
                s := mulmod(mload(xs), mload(add(ys, 0x60)), r)
                s := addmod(s, mulmod(mload(add(xs, 0x20)), mload(add(ys, 0x40)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x40)), mload(add(ys, 0x20)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x60)), mload(ys), r), r)
                mstore(add(t, 0x60), s)
                // T[4] = xs[0]*ys[4] + xs[1]*ys[3] + xs[2]*ys[2] + xs[3]*ys[1] + xs[4]*ys[0]
                s := mulmod(mload(xs), mload(add(ys, 0x80)), r)
                s := addmod(s, mulmod(mload(add(xs, 0x20)), mload(add(ys, 0x60)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x40)), mload(add(ys, 0x40)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x60)), mload(add(ys, 0x20)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x80)), mload(ys), r), r)
                mstore(add(t, 0x80), s)
                // T[5] = xs[0]*ys[5] + xs[1]*ys[4] + xs[2]*ys[3] + xs[3]*ys[2] + xs[4]*ys[1] + xs[5]*ys[0]
                s := mulmod(mload(xs), mload(add(ys, 0xa0)), r)
                s := addmod(s, mulmod(mload(add(xs, 0x20)), mload(add(ys, 0x80)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x40)), mload(add(ys, 0x60)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x60)), mload(add(ys, 0x40)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x80)), mload(add(ys, 0x20)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0xa0)), mload(ys), r), r)
                mstore(add(t, 0xa0), s)
                // T[6] = xs[0]*ys[6] + xs[1]*ys[5] + xs[2]*ys[4] + xs[3]*ys[3] + xs[4]*ys[2] + xs[5]*ys[1] + xs[6]*ys[0]
                s := mulmod(mload(xs), mload(add(ys, 0xc0)), r)
                s := addmod(s, mulmod(mload(add(xs, 0x20)), mload(add(ys, 0xa0)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x40)), mload(add(ys, 0x80)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x60)), mload(add(ys, 0x60)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x80)), mload(add(ys, 0x40)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0xa0)), mload(add(ys, 0x20)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0xc0)), mload(ys), r), r)
                mstore(add(t, 0xc0), s)
                // T[7] = xs[1]*ys[6] + xs[2]*ys[5] + xs[3]*ys[4] + xs[4]*ys[3] + xs[5]*ys[2] + xs[6]*ys[1]
                s := mulmod(mload(add(xs, 0x20)), mload(add(ys, 0xc0)), r)
                s := addmod(s, mulmod(mload(add(xs, 0x40)), mload(add(ys, 0xa0)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x60)), mload(add(ys, 0x80)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x80)), mload(add(ys, 0x60)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0xa0)), mload(add(ys, 0x40)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0xc0)), mload(add(ys, 0x20)), r), r)
                mstore(add(t, 0xe0), s)
                // T[8] = xs[2]*ys[6] + xs[3]*ys[5] + xs[4]*ys[4] + xs[5]*ys[3] + xs[6]*ys[2]
                s := mulmod(mload(add(xs, 0x40)), mload(add(ys, 0xc0)), r)
                s := addmod(s, mulmod(mload(add(xs, 0x60)), mload(add(ys, 0xa0)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x80)), mload(add(ys, 0x80)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0xa0)), mload(add(ys, 0x60)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0xc0)), mload(add(ys, 0x40)), r), r)
                mstore(add(t, 0x100), s)
                // T[9] = xs[3]*ys[6] + xs[4]*ys[5] + xs[5]*ys[4] + xs[6]*ys[3]
                s := mulmod(mload(add(xs, 0x60)), mload(add(ys, 0xc0)), r)
                s := addmod(s, mulmod(mload(add(xs, 0x80)), mload(add(ys, 0xa0)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0xa0)), mload(add(ys, 0x80)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0xc0)), mload(add(ys, 0x60)), r), r)
                mstore(add(t, 0x120), s)
                // T[10] = xs[4]*ys[6] + xs[5]*ys[5] + xs[6]*ys[4]
                s := mulmod(mload(add(xs, 0x80)), mload(add(ys, 0xc0)), r)
                s := addmod(s, mulmod(mload(add(xs, 0xa0)), mload(add(ys, 0xa0)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0xc0)), mload(add(ys, 0x80)), r), r)
                mstore(add(t, 0x140), s)
                // T[11] = xs[5]*ys[6] + xs[6]*ys[5]
                s := mulmod(mload(add(xs, 0xa0)), mload(add(ys, 0xc0)), r)
                s := addmod(s, mulmod(mload(add(xs, 0xc0)), mload(add(ys, 0xa0)), r), r)
                mstore(add(t, 0x160), s)
                // T[12] = xs[6]*ys[6]
                s := mulmod(mload(add(xs, 0xc0)), mload(add(ys, 0xc0)), r)
                mstore(add(t, 0x180), s)
            }
            // x^5 (Poseidon S-box) used by the structured family bodies.
            function q_pow5(x) -> z {
                let q_r := mload(Q_R_MPTR)
                let x2 := mulmod(x, x, q_r)
                z := mulmod(x, mulmod(x2, x2, q_r), q_r)
            }
            
            // identities j = 29..41 (of m = 49): permutation argument (proofs/src/plonk/permutation.rs), None bucket -> Q_MAIN_ACC
            // generator's structured permutation loop; each identity folds main += Y_POW[m-1-j] * e
            function q_permutation(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this family a separate function
                {
                    let delta := 0x8634d0aa021aaf843cab354fabb0062f6502437c6a09c006c083479590189d7
                    let q_perm_vals := 0x9e00
                    let q_perm_sigmas := 0xa040
                    let q_perm_z_cur := 0xa280
                    let q_perm_z_next := 0xa340
                    let q_perm_z_last := 0xa400
                    let q_perm_delta_base_ptr := 0xa4a0
                    let q_perm_num_cols := 18
                    let q_perm_num_sets := 6
                    let q_perm_chunk_len := 3
                    let q_perm_delta_chunk := 0x4285088329c399ea457a8ca1d30f8957e74c7f529842a1579b4fee55b3982923
                    mstore(add(q_perm_vals, 0x0), mload(0x6f20))
                    {
                        for { let q_perm_val_load_i := 0 } lt(q_perm_val_load_i, 5) { q_perm_val_load_i := add(q_perm_val_load_i, 1) } {
                            let q_perm_val_load_dst_off := shl(5, q_perm_val_load_i)
                            let q_perm_val_load_src_off := q_perm_val_load_dst_off
                            mstore(add(add(q_perm_vals, 0x20), q_perm_val_load_dst_off), mload(add(0x6a20, q_perm_val_load_src_off)))
                        }
                    }
                    mstore(add(q_perm_vals, 0xc0), mload(0x6a00))
                    mstore(add(q_perm_vals, 0xe0), mload(INSTANCE_EVAL_MPTR))
                    {
                        for { let q_perm_val_load_i := 0 } lt(q_perm_val_load_i, 9) { q_perm_val_load_i := add(q_perm_val_load_i, 1) } {
                            let q_perm_val_load_dst_off := shl(5, q_perm_val_load_i)
                            let q_perm_val_load_src_off := q_perm_val_load_dst_off
                            mstore(add(add(q_perm_vals, 0x100), q_perm_val_load_dst_off), mload(add(0x6b20, q_perm_val_load_src_off)))
                        }
                    }
                    mstore(add(q_perm_vals, 0x220), mload(0x6f00))
                    {
                        for { let q_perm_sigma_load_i := 0 } lt(q_perm_sigma_load_i, 18) { q_perm_sigma_load_i := add(q_perm_sigma_load_i, 1) } {
                            let q_perm_sigma_load_dst_off := shl(5, q_perm_sigma_load_i)
                            let q_perm_sigma_load_src_off := q_perm_sigma_load_dst_off
                            mstore(add(add(q_perm_sigmas, 0x0), q_perm_sigma_load_dst_off), mload(add(0x7140, q_perm_sigma_load_src_off)))
                        }
                    }
                    {
                        for { let q_perm_z_cur_load_i := 0 } lt(q_perm_z_cur_load_i, 6) { q_perm_z_cur_load_i := add(q_perm_z_cur_load_i, 1) } {
                            let q_perm_z_cur_load_dst_off := shl(5, q_perm_z_cur_load_i)
                            let q_perm_z_cur_load_src_off := mul(q_perm_z_cur_load_i, 0x60)
                            mstore(add(add(q_perm_z_cur, 0x0), q_perm_z_cur_load_dst_off), mload(add(0x7380, q_perm_z_cur_load_src_off)))
                        }
                    }
                    {
                        for { let q_perm_z_next_load_i := 0 } lt(q_perm_z_next_load_i, 6) { q_perm_z_next_load_i := add(q_perm_z_next_load_i, 1) } {
                            let q_perm_z_next_load_dst_off := shl(5, q_perm_z_next_load_i)
                            let q_perm_z_next_load_src_off := mul(q_perm_z_next_load_i, 0x60)
                            mstore(add(add(q_perm_z_next, 0x0), q_perm_z_next_load_dst_off), mload(add(0x73a0, q_perm_z_next_load_src_off)))
                        }
                    }
                    {
                        for { let q_perm_z_last_load_i := 0 } lt(q_perm_z_last_load_i, 5) { q_perm_z_last_load_i := add(q_perm_z_last_load_i, 1) } {
                            let q_perm_z_last_load_dst_off := shl(5, q_perm_z_last_load_i)
                            let q_perm_z_last_load_src_off := mul(q_perm_z_last_load_i, 0x60)
                            mstore(add(add(q_perm_z_last, 0x0), q_perm_z_last_load_dst_off), mload(add(0x73c0, q_perm_z_last_load_src_off)))
                        }
                    }
                    let q_perm_eval := 0
                    q_perm_eval := mulmod(mload(L_0_MPTR), addmod(1, sub(r, mload(q_perm_z_cur)), r), r)
                    mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_19), q_perm_eval, r), r))
                    let q_perm_zn := mload(add(q_perm_z_cur, 0xa0))
                    q_perm_eval := mulmod(mload(L_LAST_MPTR), addmod(mulmod(q_perm_zn, q_perm_zn, r), sub(r, q_perm_zn), r), r)
                    mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_18), q_perm_eval, r), r))
                    for { let q_perm_i := 1 } lt(q_perm_i, 6) { q_perm_i := add(q_perm_i, 1) } {
                        let q_perm_cur := mload(add(q_perm_z_cur, shl(5, q_perm_i)))
                        let q_perm_prev := mload(add(q_perm_z_last, shl(5, sub(q_perm_i, 1))))
                        q_perm_eval := mulmod(mload(L_0_MPTR), addmod(q_perm_cur, sub(r, q_perm_prev), r), r)
                        mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(sub(YP_18, shl(5, q_perm_i))), q_perm_eval, r), r))
                    }
                    mstore(q_perm_delta_base_ptr, mulmod(mload(BETA_MPTR), mload(X_MPTR), r))
                    for { let q_perm_set := 0 } lt(q_perm_set, 6) { q_perm_set := add(q_perm_set, 1) } {
                        let q_perm_start := mul(q_perm_set, q_perm_chunk_len)
                        let q_perm_end := add(q_perm_start, q_perm_chunk_len)
                        if gt(q_perm_end, q_perm_num_cols) { q_perm_end := q_perm_num_cols }
                        let q_perm_left := mload(add(q_perm_z_next, shl(5, q_perm_set)))
                        let q_perm_right := mload(add(q_perm_z_cur, shl(5, q_perm_set)))
                        let q_perm_delta_pow := mload(q_perm_delta_base_ptr)
                        for { let q_perm_j := q_perm_start } lt(q_perm_j, q_perm_end) { q_perm_j := add(q_perm_j, 1) } {
                            let q_perm_off := shl(5, q_perm_j)
                            let q_perm_v := mload(add(q_perm_vals, q_perm_off))
                            let q_perm_s := mload(add(q_perm_sigmas, q_perm_off))
                            q_perm_left := mulmod(q_perm_left, addmod(addmod(q_perm_v, mulmod(mload(BETA_MPTR), q_perm_s, r), r), mload(GAMMA_MPTR), r), r)
                            q_perm_right := mulmod(q_perm_right, addmod(addmod(q_perm_v, q_perm_delta_pow, r), mload(GAMMA_MPTR), r), r)
                            q_perm_delta_pow := mulmod(q_perm_delta_pow, delta, r)
                        }
                        q_perm_eval := mulmod(addmod(1, sub(r, addmod(mload(L_LAST_MPTR), mload(L_BLIND_MPTR), r)), r), addmod(q_perm_left, sub(r, q_perm_right), r), r)
                        mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(sub(YP_12, shl(5, q_perm_set))), q_perm_eval, r), r))
                        mstore(q_perm_delta_base_ptr, mulmod(mload(q_perm_delta_base_ptr), q_perm_delta_chunk, r))
                    }
                }
            }
            
            // identities j = 42..47 (of m = 49): LogUp lookups (proofs/src/plonk/logup.rs), None bucket -> Q_MAIN_ACC
            // generator's structured lookup emitter; each identity folds main += Y_POW[m-1-j] * e
            function q_lookups(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this family a separate function
                {
                    let q_lookup_f := 0x9e00
                    let q_lookup_prefix := 0x9e80
                    let q_lookup_suffix := 0x9f00
                    let q_lookup_l0 := mload(L_0_MPTR)
                    let q_lookup_llast := mload(L_LAST_MPTR)
                    let q_lookup_lblind := mload(L_BLIND_MPTR)
                    let q_lookup_lsum := addmod(q_lookup_l0, q_lookup_llast, r)
                    let q_lookup_active := addmod(1, sub(r, addmod(q_lookup_llast, q_lookup_lblind, r)), r)
                    let q_lookup_beta := mload(BETA_MPTR)
                    let q_lookup_theta := mload(THETA_MPTR)
                    {
                        {
                            let q_lookup_eval := mulmod(q_lookup_lsum, mload(0x75e0), r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_6), q_lookup_eval, r), r))
                        }
                        {
                            let f_10 := mload(0x7060)
                            let var0 := addmod(mulmod(0, q_lookup_theta, r), f_10, r)
                            let var1 := mulmod(var0, q_lookup_theta, r)
                            for { let q_lookup_shared_i := 0 } lt(q_lookup_shared_i, 4) { q_lookup_shared_i := add(q_lookup_shared_i, 1) } {
                                let q_lookup_shared_off := shl(5, q_lookup_shared_i)
                                let q_lookup_shared_tail := mload(add(0x6a40, q_lookup_shared_off))
                                let q_lookup_shared_compressed := addmod(var1, q_lookup_shared_tail, r)
                                mstore(add(q_lookup_f, q_lookup_shared_off), addmod(q_lookup_shared_compressed, q_lookup_beta, r))
                            }
                            let q_lookup_product := 1
                            for { let q_lookup_prod_i := 0 } lt(q_lookup_prod_i, 4) { q_lookup_prod_i := add(q_lookup_prod_i, 1) } {
                                q_lookup_product := mulmod(q_lookup_product, mload(add(q_lookup_f, shl(5, q_lookup_prod_i))), r)
                            }
                            mstore(q_lookup_prefix, 1)
                            for { let q_lookup_pref_i := 1 } lt(q_lookup_pref_i, 4) { q_lookup_pref_i := add(q_lookup_pref_i, 1) } {
                                let q_lookup_pref_prev := sub(q_lookup_pref_i, 1)
                                mstore(add(q_lookup_prefix, shl(5, q_lookup_pref_i)), mulmod(mload(add(q_lookup_prefix, shl(5, q_lookup_pref_prev))), mload(add(q_lookup_f, shl(5, q_lookup_pref_prev))), r))
                            }
                            mstore(add(q_lookup_suffix, 0x60), 1)
                            for { let q_lookup_suf_i := sub(4, 1) } gt(q_lookup_suf_i, 0) { q_lookup_suf_i := sub(q_lookup_suf_i, 1) } {
                                let q_lookup_suf_prev := sub(q_lookup_suf_i, 1)
                                mstore(add(q_lookup_suffix, shl(5, q_lookup_suf_prev)), mulmod(mload(add(q_lookup_suffix, shl(5, q_lookup_suf_i))), mload(add(q_lookup_f, shl(5, q_lookup_suf_i))), r))
                            }
                            let q_lookup_sum := 0
                            for { let q_lookup_sum_i := 0 } lt(q_lookup_sum_i, 4) { q_lookup_sum_i := add(q_lookup_sum_i, 1) } {
                                q_lookup_sum := addmod(q_lookup_sum, mulmod(mload(add(q_lookup_prefix, shl(5, q_lookup_sum_i))), mload(add(q_lookup_suffix, shl(5, q_lookup_sum_i))), r), r)
                            }
                            let q_lookup_eval := addmod(mulmod(mload(0x75c0), q_lookup_product, r), sub(r, q_lookup_sum), r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_5), q_lookup_eval, r), r))
                        }
                        {
                            let q_lookup_sum_h := mload(0x75c0)
                            let f_17 := mload(0x70e0)
                            let f_11 := mload(0x7080)
                            let var0 := addmod(mulmod(0, q_lookup_theta, r), f_11, r)
                            let f_12 := mload(0x70a0)
                            let var1 := addmod(mulmod(var0, q_lookup_theta, r), f_12, r)
                            let q_lookup_s_sum_h := mulmod(f_17, q_lookup_sum_h, r)
                            let q_lookup_diff := addmod(mload(0x7600), sub(r, addmod(mload(0x75e0), q_lookup_s_sum_h, r)), r)
                            let q_lookup_t_beta := addmod(var1, q_lookup_beta, r)
                            let q_lookup_core := addmod(mulmod(q_lookup_diff, q_lookup_t_beta, r), mload(0x75a0), r)
                            let q_lookup_eval := mulmod(q_lookup_active, q_lookup_core, r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_4), q_lookup_eval, r), r))
                        }
                    }
                    {
                        {
                            let q_lookup_eval := mulmod(q_lookup_lsum, mload(0x7660), r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_3), q_lookup_eval, r), r))
                        }
                        {
                            let a_14 := mload(0x6f00)
                            let var0 := addmod(mulmod(0, q_lookup_theta, r), a_14, r)
                            let a_0 := mload(0x6a20)
                            let var1 := addmod(mulmod(var0, q_lookup_theta, r), a_0, r)
                            let a_1 := mload(0x6a40)
                            let var2 := addmod(mulmod(var1, q_lookup_theta, r), a_1, r)
                            let a_2 := mload(0x6a60)
                            let var3 := addmod(mulmod(var2, q_lookup_theta, r), a_2, r)
                            let a_3 := mload(0x6a80)
                            let var4 := addmod(mulmod(var3, q_lookup_theta, r), a_3, r)
                            let a_4 := mload(0x6aa0)
                            let var5 := addmod(mulmod(var4, q_lookup_theta, r), a_4, r)
                            let a_5 := mload(0x6b20)
                            let var6 := addmod(mulmod(var5, q_lookup_theta, r), a_5, r)
                            let a_6 := mload(0x6b40)
                            let var7 := addmod(mulmod(var6, q_lookup_theta, r), a_6, r)
                            let a_7 := mload(0x6b60)
                            let var8 := addmod(mulmod(var7, q_lookup_theta, r), a_7, r)
                            let a_8 := mload(0x6b80)
                            let var9 := addmod(mulmod(var8, q_lookup_theta, r), a_8, r)
                            let a_9 := mload(0x6ba0)
                            let var10 := addmod(mulmod(var9, q_lookup_theta, r), a_9, r)
                            let a_10 := mload(0x6bc0)
                            let var11 := addmod(mulmod(var10, q_lookup_theta, r), a_10, r)
                            let a_11 := mload(0x6be0)
                            let var12 := addmod(mulmod(var11, q_lookup_theta, r), a_11, r)
                            let a_12 := mload(0x6c00)
                            let var13 := addmod(mulmod(var12, q_lookup_theta, r), a_12, r)
                            let a_13 := mload(0x6c20)
                            let var14 := addmod(mulmod(var13, q_lookup_theta, r), a_13, r)
                            let f_13 := mload(0x70c0)
                            let var15 := addmod(mulmod(var14, q_lookup_theta, r), f_13, r)
                            let q_lookup_eval := addmod(mulmod(mload(0x7640), addmod(var15, q_lookup_beta, r), r), sub(r, 1), r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_2), q_lookup_eval, r), r))
                        }
                        {
                            let q_lookup_sum_h := mload(0x7640)
                            let var0 := 0x1
                            let f_26 := mload(0x7120)
                            let var1 := addmod(0, sub(r, f_26), r)
                            let var2 := addmod(var0, var1, r)
                            let a_14 := mload(0x6f00)
                            let var3 := mulmod(var2, a_14, r)
                            let var4 := addmod(mulmod(0, q_lookup_theta, r), var3, r)
                            let a_0 := mload(0x6a20)
                            let var5 := mulmod(var2, a_0, r)
                            let var6 := addmod(mulmod(var4, q_lookup_theta, r), var5, r)
                            let a_1 := mload(0x6a40)
                            let var7 := mulmod(var2, a_1, r)
                            let var8 := addmod(mulmod(var6, q_lookup_theta, r), var7, r)
                            let a_2 := mload(0x6a60)
                            let var9 := mulmod(var2, a_2, r)
                            let var10 := addmod(mulmod(var8, q_lookup_theta, r), var9, r)
                            let a_3 := mload(0x6a80)
                            let var11 := mulmod(var2, a_3, r)
                            let var12 := addmod(mulmod(var10, q_lookup_theta, r), var11, r)
                            let a_4 := mload(0x6aa0)
                            let var13 := mulmod(var2, a_4, r)
                            let var14 := addmod(mulmod(var12, q_lookup_theta, r), var13, r)
                            let a_5 := mload(0x6b20)
                            let var15 := mulmod(var2, a_5, r)
                            let var16 := addmod(mulmod(var14, q_lookup_theta, r), var15, r)
                            let a_6 := mload(0x6b40)
                            let var17 := mulmod(var2, a_6, r)
                            let var18 := addmod(mulmod(var16, q_lookup_theta, r), var17, r)
                            let a_7 := mload(0x6b60)
                            let var19 := mulmod(var2, a_7, r)
                            let var20 := addmod(mulmod(var18, q_lookup_theta, r), var19, r)
                            let a_8 := mload(0x6b80)
                            let var21 := mulmod(var2, a_8, r)
                            let var22 := addmod(mulmod(var20, q_lookup_theta, r), var21, r)
                            let a_9 := mload(0x6ba0)
                            let var23 := mulmod(var2, a_9, r)
                            let var24 := addmod(mulmod(var22, q_lookup_theta, r), var23, r)
                            let a_10 := mload(0x6bc0)
                            let var25 := mulmod(var2, a_10, r)
                            let var26 := addmod(mulmod(var24, q_lookup_theta, r), var25, r)
                            let a_11 := mload(0x6be0)
                            let var27 := mulmod(var2, a_11, r)
                            let var28 := addmod(mulmod(var26, q_lookup_theta, r), var27, r)
                            let a_12 := mload(0x6c00)
                            let var29 := mulmod(var2, a_12, r)
                            let var30 := addmod(mulmod(var28, q_lookup_theta, r), var29, r)
                            let a_13 := mload(0x6c20)
                            let var31 := mulmod(var2, a_13, r)
                            let var32 := addmod(mulmod(var30, q_lookup_theta, r), var31, r)
                            let f_13 := mload(0x70c0)
                            let var33 := mulmod(var2, f_13, r)
                            let var34 := addmod(mulmod(var32, q_lookup_theta, r), var33, r)
                            let q_lookup_s_sum_h := mulmod(var0, q_lookup_sum_h, r)
                            let q_lookup_diff := addmod(mload(0x7680), sub(r, addmod(mload(0x7660), q_lookup_s_sum_h, r)), r)
                            let q_lookup_t_beta := addmod(var34, q_lookup_beta, r)
                            let q_lookup_core := addmod(mulmod(q_lookup_diff, q_lookup_t_beta, r), mload(0x7620), r)
                            let q_lookup_eval := mulmod(q_lookup_active, q_lookup_core, r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_1), q_lookup_eval, r), r))
                        }
                    }
                }
            }
            
            // identities j = 48..48 (of m = 49): trash argument (proofs/src/plonk/trash.rs), None bucket -> Q_MAIN_ACC
            // generator's structured trash emitter; each identity folds main += Y_POW[m-1-j] * e
            function q_trash(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this family a separate function
                {
                    let q_trash_tau := mload(TRASH_CHALLENGE_MPTR)
                    {
                        let f_0 := mload(0x6fe0)
                        let a_0_next_1 := mload(0x6ac0)
                        let var0 := 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000
                        let var1 := mulmod(a_0_next_1, var0, r)
                        let var2 := addmod(f_0, var1, r)
                        let var3 := 0x590ba402032e82eb1f660ef09796c5686345a5054ed96dae8e2d233633788771
                        let a_0 := mload(0x6a20)
                        let var4 := mulmod(var3, a_0, r)
                        let var5 := addmod(var2, var4, r)
                        let var6 := 0x52f789e4afc3801f7411102ee2f47cc5954a744e71cac98e75ea962a55a0a76f
                        let a_1 := mload(0x6a40)
                        let var7 := mulmod(var6, a_1, r)
                        let var8 := addmod(var5, var7, r)
                        let var9 := 0x3509dd2fe3aac0080783557fec090fb1cb4b2b0901253c55282024331d1fe1a8
                        let a_2 := mload(0x6a60)
                        let var10 := q_pow5(a_2)
                        let var11 := mulmod(var9, var10, r)
                        let var12 := addmod(var8, var11, r)
                        let var13 := 0x333f8046ece5579cbd6872449c57f2703dfc8864cfadc06d587ff104a0d0c1f2
                        let a_3 := mload(0x6a80)
                        let var14 := q_pow5(a_3)
                        let var15 := mulmod(var13, var14, r)
                        let var16 := addmod(var12, var15, r)
                        let var17 := 0x412c98232b6ab8a47aa76ee814ef7ec6261987c9802f2cfc490e007951a60ca5
                        let a_4 := mload(0x6aa0)
                        let var18 := q_pow5(a_4)
                        let var19 := mulmod(var17, var18, r)
                        let var20 := addmod(var16, var19, r)
                        let var21 := 0x53fded36d490ba6b05a5d10fd99ffe5456baec6a6a8753199d5ebdc33c99790e
                        let a_5 := mload(0x6b20)
                        let var22 := q_pow5(a_5)
                        let var23 := mulmod(var21, var22, r)
                        let var24 := addmod(var20, var23, r)
                        let var25 := 0x6ccb1c7d87f3c12a2bde4e68ac7f1e8b03481ba15d7f88f9a7f9b8310dd6d34
                        let a_6 := mload(0x6b40)
                        let var26 := q_pow5(a_6)
                        let var27 := mulmod(var25, var26, r)
                        let var28 := addmod(var24, var27, r)
                        let var29 := 0x3f05c4df7a6664dabe258779bf548eb4007f33601591080b3ecd34aea0e1edc1
                        let a_7 := mload(0x6b60)
                        let var30 := q_pow5(a_7)
                        let var31 := mulmod(var29, var30, r)
                        let var32 := addmod(var28, var31, r)
                        let var33 := addmod(mulmod(0, q_trash_tau, r), var32, r)
                        let f_1 := mload(0x7000)
                        let a_1_next_1 := mload(0x6ae0)
                        let var34 := mulmod(a_1_next_1, var0, r)
                        let var35 := addmod(f_1, var34, r)
                        let var36 := 0x5b1fc262a28cbb8bf75d9b1a6edaa74591ec24cd9a209512213cec3a3c0f1a5d
                        let var37 := mulmod(var36, a_0, r)
                        let var38 := addmod(var35, var37, r)
                        let var39 := 0x4d0ea7f9c3fda06d9535b0fdafd8338bd47c2200b284fa71a325ff41ac358028
                        let var40 := mulmod(var39, a_1, r)
                        let var41 := addmod(var38, var40, r)
                        let var42 := 0x26cc223e16f47c20e17cc6069605fa5a8af05ea4f6eb36029a641d23b818eb10
                        let var43 := mulmod(var42, var10, r)
                        let var44 := addmod(var41, var43, r)
                        let var45 := 0x31e823a45e567484c1544e310c0fa5cd66547a8f0dde659ac61698c30e838d25
                        let var46 := mulmod(var45, var14, r)
                        let var47 := addmod(var44, var46, r)
                        let var48 := 0x275a20361ea91992193920270d3e2d1f6361880ac0a439c64bef815d4469ba85
                        let var49 := mulmod(var48, var18, r)
                        let var50 := addmod(var47, var49, r)
                        let var51 := 0x5f3a15bab4ce4097b1edc3a25002694b92395ce355a8a12fe557459d9633f701
                        let var52 := mulmod(var51, var22, r)
                        let var53 := addmod(var50, var52, r)
                        let var54 := 0x301cf56f9b4577112cc4241cddf6484aaadedbf1bbd0f2351adf2e41c2fb2ecd
                        let var55 := mulmod(var54, var26, r)
                        let var56 := addmod(var53, var55, r)
                        let var57 := 0xfdf664da55059fa5a9388c641035d496d0bb519834348b4e2a8fc8c637f1a1f
                        let var58 := mulmod(var57, var30, r)
                        let var59 := addmod(var56, var58, r)
                        let var60 := addmod(mulmod(var33, q_trash_tau, r), var59, r)
                        let f_2 := mload(0x7020)
                        let var61 := mulmod(a_3, var0, r)
                        let var62 := addmod(f_2, var61, r)
                        let var63 := 0x5e1d3dbecda6214343e24a47f45c5d033197ad01b65a730af95dc57e90c49140
                        let var64 := mulmod(var63, a_0, r)
                        let var65 := addmod(var62, var64, r)
                        let var66 := 0x6bd72f9cfc53af9d931896e77ea5c61244cb6d5fae8954f37dc7b9002f5aa78a
                        let var67 := mulmod(var66, a_1, r)
                        let var68 := addmod(var65, var67, r)
                        let var69 := 0x4997c5aa3a5fa07bcaf880a9054bef831effbd9cd58e46d9bb4fb88ef99de0db
                        let var70 := mulmod(var69, var10, r)
                        let var71 := addmod(var68, var70, r)
                        let var72 := addmod(mulmod(var60, q_trash_tau, r), var71, r)
                        let f_3 := mload(0x7040)
                        let var73 := mulmod(a_4, var0, r)
                        let var74 := addmod(f_3, var73, r)
                        let var75 := 0x222e83e70453dfee19b402e9fa8dfe2c4987b034d0be3ceb478b3022e97934c1
                        let var76 := mulmod(var75, a_0, r)
                        let var77 := addmod(var74, var76, r)
                        let var78 := 0x26c2cc87f95726b28f33ca03409a460ec987cfe12adae32769e3565865d07191
                        let var79 := mulmod(var78, a_1, r)
                        let var80 := addmod(var77, var79, r)
                        let var81 := 0x4382d0938a760120dd6cef8f3b90a0c38abae475e3d21e39365472b76d780272
                        let var82 := mulmod(var81, var10, r)
                        let var83 := addmod(var80, var82, r)
                        let var84 := mulmod(var69, var14, r)
                        let var85 := addmod(var83, var84, r)
                        let var86 := addmod(mulmod(var72, q_trash_tau, r), var85, r)
                        let f_4 := mload(0x6f40)
                        let var87 := mulmod(a_5, var0, r)
                        let var88 := addmod(f_4, var87, r)
                        let var89 := 0x726df1506749848155630b86ae25a82b281ecd050fe3a52d85a181fa87202e4b
                        let var90 := mulmod(var89, a_0, r)
                        let var91 := addmod(var88, var90, r)
                        let var92 := 0x24822e1af9aa2887c912c87eb0f20bd332330e7e55cd784de67cb407a9f05520
                        let var93 := mulmod(var92, a_1, r)
                        let var94 := addmod(var91, var93, r)
                        let var95 := 0x4e5280109d8f96b8bfb543a6b1af25fb56a9db616af85a90eedc558e3eb1ea29
                        let var96 := mulmod(var95, var10, r)
                        let var97 := addmod(var94, var96, r)
                        let var98 := mulmod(var81, var14, r)
                        let var99 := addmod(var97, var98, r)
                        let var100 := mulmod(var69, var18, r)
                        let var101 := addmod(var99, var100, r)
                        let var102 := addmod(mulmod(var86, q_trash_tau, r), var101, r)
                        let f_5 := mload(0x6f60)
                        let var103 := mulmod(a_6, var0, r)
                        let var104 := addmod(f_5, var103, r)
                        let var105 := 0x2f5908b169c6cf1bd26dcf0f9e5105481f5164f3ece0582bf3098312167751a7
                        let var106 := mulmod(var105, a_0, r)
                        let var107 := addmod(var104, var106, r)
                        let var108 := 0x23a6684b942d726a22e4d5b8d8ff83aeaa773f62600184efe5d033d7c7c6e827
                        let var109 := mulmod(var108, a_1, r)
                        let var110 := addmod(var107, var109, r)
                        let var111 := 0x1981b4b33d6a9dab957b351d981d3323e65da39493af5bc01f7e8ffe17f98d4e
                        let var112 := mulmod(var111, var10, r)
                        let var113 := addmod(var110, var112, r)
                        let var114 := mulmod(var95, var14, r)
                        let var115 := addmod(var113, var114, r)
                        let var116 := mulmod(var81, var18, r)
                        let var117 := addmod(var115, var116, r)
                        let var118 := mulmod(var69, var22, r)
                        let var119 := addmod(var117, var118, r)
                        let var120 := addmod(mulmod(var102, q_trash_tau, r), var119, r)
                        let f_6 := mload(0x6f80)
                        let var121 := mulmod(a_7, var0, r)
                        let var122 := addmod(f_6, var121, r)
                        let var123 := 0x6d05a41959f539a7fc9ec0972ea1e3dbb6fc67dd51daf3414f7fbbb091c7274a
                        let var124 := mulmod(var123, a_0, r)
                        let var125 := addmod(var122, var124, r)
                        let var126 := 0x27e7119226c42a6d19c1541904b99ae40685511ed2e078964b74594d38340849
                        let var127 := mulmod(var126, a_1, r)
                        let var128 := addmod(var125, var127, r)
                        let var129 := 0xd94c46a8456352aa44d7a885ab59e3a36664e6fb25e826f8a4cd79822f0533
                        let var130 := mulmod(var129, var10, r)
                        let var131 := addmod(var128, var130, r)
                        let var132 := mulmod(var111, var14, r)
                        let var133 := addmod(var131, var132, r)
                        let var134 := mulmod(var95, var18, r)
                        let var135 := addmod(var133, var134, r)
                        let var136 := mulmod(var81, var22, r)
                        let var137 := addmod(var135, var136, r)
                        let var138 := mulmod(var69, var26, r)
                        let var139 := addmod(var137, var138, r)
                        let var140 := addmod(mulmod(var120, q_trash_tau, r), var139, r)
                        let f_7 := mload(0x6fa0)
                        let a_2_next_1 := mload(0x6b00)
                        let var141 := mulmod(a_2_next_1, var0, r)
                        let var142 := addmod(f_7, var141, r)
                        let var143 := 0x70d8f2a733a64d650faccc9b1c2a766a9544bb3ff1a11ee73cb43947ef386633
                        let var144 := mulmod(var143, a_0, r)
                        let var145 := addmod(var142, var144, r)
                        let var146 := 0x40fa389feb2522bb934881ac9ed749aee2296502af592418c6b5675c0f560261
                        let var147 := mulmod(var146, a_1, r)
                        let var148 := addmod(var145, var147, r)
                        let var149 := 0x1f61345b652161410c5e29f51e301ae56342af824bc110649393d2b911c50d3e
                        let var150 := mulmod(var149, var10, r)
                        let var151 := addmod(var148, var150, r)
                        let var152 := mulmod(var129, var14, r)
                        let var153 := addmod(var151, var152, r)
                        let var154 := mulmod(var111, var18, r)
                        let var155 := addmod(var153, var154, r)
                        let var156 := mulmod(var95, var22, r)
                        let var157 := addmod(var155, var156, r)
                        let var158 := mulmod(var81, var26, r)
                        let var159 := addmod(var157, var158, r)
                        let var160 := mulmod(var69, var30, r)
                        let var161 := addmod(var159, var160, r)
                        let var162 := addmod(mulmod(var140, q_trash_tau, r), var161, r)
                        let f_19 := mload(0x7100)
                        let q_trash_one_minus_selector := addmod(1, sub(r, f_19), r)
                        let q_trash_scaled := mulmod(q_trash_one_minus_selector, mload(0x76a0), r)
                        let q_trash_eval := addmod(var162, sub(r, q_trash_scaled), r)
                        mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_0), q_trash_eval, r), r))
                    }
                }
            }

            let r := FR_MODULUS
            let success := true

    

            // ===============================================================
            // VK loading: either bake in the embedded VK bytes or fetch
            // them from the linked AUTHORIZED_VK contract.
            //
            // This is the first verifier phase after helper definitions. Its
            // job is to make the generated VK payload available at VK_MPTR in
            // one canonical memory layout, regardless of whether this render
            // embeds the VK directly or links a separate Halo2VerifyingKey
            // contract.
            //
            // Later template partials treat VK_MPTR as already populated with:
            //   - header words: vk_digest, domain data, accumulator metadata;
            //   - BLS12-381 base points used by the final pairing;
            //   - compact quotient VM constants/program bytes, when enabled;
            //   - fixed and permutation commitments in 4-word G1 slots.
            // ===============================================================
            {
                // Re-check the pinned VK dependency on every proof. The
                // constructor check catches normal deployment mistakes, while
                // this fresh check hardens forks or same-transaction edge
                // cases where code at the authorized address could differ
                // from the runtime originally pinned by this verifier.
                //
                // EXPECTED_VK_LENGTH includes the leading INVALID byte in the
                // Halo2VerifyingKey runtime. EXPECTED_VK_CODEHASH_WORD is the
                // full runtime hash, not only the payload hash.
                if iszero(and(
                    eq(extcodesize(vk), EXPECTED_VK_LENGTH),
                    eq(extcodehash(vk), EXPECTED_VK_CODEHASH_WORD)
                )) { revert(0, 0) }
                // Runtime byte 0 is INVALID so direct calls cannot execute the
                // payload. Copy from byte 1 into VK_MPTR to reconstruct the
                // exact payload layout used by the embedded branch.
                extcodecopy(vk, VK_MPTR, 0x01, EXPECTED_VK_PAYLOAD_LENGTH)

                // Cross-check loaded VK header words against the verifier
                // constants used by later parser, domain, and accumulator
                // paths. Codehash pinning protects the external VK address;
                // these checks catch generator drift before calldata parsing
                // chooses a stale schema.
                success := and(success, eq(mload(NUM_INSTANCES_MPTR), 16))
                success := and(success, eq(mload(K_MPTR), 20))
                success := and(success, eq(mload(HAS_ACCUMULATOR_MPTR), 1))
                success := and(success, eq(mload(ACC_OFFSET_MPTR), 4))
                success := and(success, eq(mload(NUM_ACC_LIMBS_MPTR), 7))
                success := and(success, eq(mload(NUM_ACC_LIMB_BITS_MPTR), 56))
                success := and(success, eq(mload(QUOTIENT_CERTIFICATE_HASH_MPTR), EXPECTED_QUOTIENT_CERTIFICATE_HASH_WORD))
                if iszero(success) { revert(0, 0) }
                //
                // The checks below validate the dynamic ABI envelope before the
                // transcript parser starts walking raw calldata:
                //   - proof bytes length equals the generated proof layout;
                //   - instance array length equals the generated public input
                //     count;
                //   - total calldata length has no missing or trailing words.
                //
                // `success` is folded through `and` for consistency with later
                // sections, then immediately enforced at the end of this block.
                // A failure here means the verifier is not looking at the proof
                // shape it was generated to parse.
                success := and(success, eq(0x1e60, calldataload(PROOF_LEN_CPTR)))
                success := and(success, eq(16, calldataload(NUM_INSTANCE_CPTR)))
                // Calldata must contain exactly the ABI selector, proof bytes,
                // instance-array length, and generated number of instance
                // words. Any trailing bytes fail closed.
                success := and(
                    success,
                    eq(calldatasize(), add(INSTANCE_CPTR, 0x0200))
                )
                // Stop before any transcript absorption if the ABI/proof shape
                // is not exactly the generated one.
                if iszero(success) { revert(0, 0) }
            }
            // Fail malformed accumulator public inputs before transcript,
            // quotient, PCS, and final pairing work. The late accumulator block
            // only batches these already-validated G1 outputs into the final
            // pairing equation.
            //
            // Accumulator validation decodes shifted public-input limbs into
            // EIP-2537 G1 slots, checks canonical encodings, and routes points
            // through G1MSM for curve/subgroup validation. Doing it here means
            // invalid accumulator public inputs cannot influence transcript
            // challenge derivation or waste gas in later quotient/PCS work.
            // validate_public_accumulator returns a boolean to share the same
            // success-plumbing style as other helper calls; this boundary is
            // where the verifier converts failure to a revert.
            success := validate_public_accumulator(success, r)
            if iszero(success) { revert(0, 0) }

                // ===============================================================
            // Transcript: VK digest + instances + proof.
            //
            // This block is the Solidity mirror of the native Midfall verifier
            // transcript schedule. It does three jobs at once:
            //
            //   1. Absorb public data and proof bytes into the streaming
            //      Keccak transcript in exactly the native order.
            //   2. Decode/range-check proof scalars and canonical G1 calldata.
            //   3. Copy proof commitments/evaluations into planned memory
            //      slots consumed by Lagrange, quotient, PCS, and pairing
            //      blocks later in the verifier.
            //
            // `buf_len` is a write cursor into the transcript buffer. The
            // helper functions append bytes and return the new cursor; squeeze
            // helpers hash memory[TRANSCRIPT_MPTR..buf_len), reseed the buffer
            // with the digest, and write the sampled Fr challenge to memory.
            // ===============================================================
            let buf_len := transcript_init()
            // VK_DIGEST_MPTR holds the digest as a BE 32-byte word (the
            // VK contract stores it via `mstore`, which matches the
            // Keccak Fq transcript input).
            //
            // This digest commits to the verifier key / constraint system
            // before any proof material is read.
            buf_len := common_word(buf_len, mload(VK_DIGEST_MPTR))

            // Absorb committed_pi = G1Affine::identity() when the
            // `committed-instances` feature is on in midnight-proofs.
            // Under the patched `Hashable<Keccak256>::to_input` (see
            // `midfall/proofs/src/transcript/implementors.rs`), the
            // identity hashes as 128 zero bytes (EIP-2537 (0,0)
            // convention), NOT the 48-byte ZCash compressed form
            // 0xc0||47*0x00 that the previous emitter produced.
            // Native verifier absorbs this BEFORE the instance count.
            {
                // 128 zero bytes: zero out 4 consecutive 32-byte words
                // at buf_len.
                // This is a raw transcript absorb, not a memory slot kept for
                // later elliptic-curve operations.
                mstore(buf_len, 0)
                mstore(add(buf_len, 0x20), 0)
                mstore(add(buf_len, 0x40), 0)
                mstore(add(buf_len, 0x60), 0)
                buf_len := add(buf_len, 0x80)
            }

            {
                // Native verifier absorbs a length scalar before instance
                // values; Keccak Fq transcript input is canonical BE.
                // The ABI length was already checked against this generated
                // constant in VkLoading.yul.
                buf_len := common_word(buf_len, 16)

                let instance_cptr := INSTANCE_CPTR
                for { let instance_cptr_end := add(instance_cptr, 0x0200) }
                    lt(instance_cptr, instance_cptr_end)
                    { instance_cptr := add(instance_cptr, 0x20) } {
                    let inst_be := calldataload(instance_cptr)
                    // Public inputs are BLS12-381 scalar-field elements. They
                    // must be canonical before transcript absorption; accepting
                    // non-canonical encodings would admit transcript aliases.
                    success := and(success, lt(inst_be, r))
                    // Instances are passed BE in calldata, matching the
                    // Keccak Fq transcript input.
                    buf_len := common_word(buf_len, inst_be)
                }
                if iszero(success) { revert(0, 0) }
            }

            // ===============================================================
            // Per-user-phase reads + challenge squeezes.
            //
            // Each proof G1 is already EIP-2537 padded in calldata. The
            // verifier validates and absorbs that 128-byte form, then copies
            // it into the corresponding per-category MPTR. The PCS /
            // quotient-fold blocks below dereference those MPTRs.
            //
            // All G1 reads follow the same pattern:
            //   - common_uncompressed_g1 canonicalizes/range-checks the two Fp
            //     coordinates and appends the exact 128 calldata bytes;
            //   - calldatacopy stores the same 4-word G1 slot in planned
            //     memory for later EIP-2537 precompile calls;
            //   - proof_cptr advances by one G1 byte length.
            // ===============================================================
            // proof_cptr walks the raw proof bytes inside the ABI `bytes`
            // payload. Every successful read advances it exactly once, and the
            // final equality check below proves the parser consumed the whole
            // generated proof layout.
            let proof_cptr := PROOF_CPTR
            // advice_walk mirrors proof commitment order into the contiguous
            // G1 commitment memory region used by PCS and quotient folding.
            let advice_walk := ADVICE_COMMS_MPTR_BASE
            // ---- User phase 1 ----
            // Advice commitments for this phase are absorbed before the phase's
            // challenge squeezes. The number of commitments and challenges is
            // generated from the protocol plan.
            for { let end := add(proof_cptr, 0x0780) }
                lt(proof_cptr, end)
                {} {
                buf_len := common_uncompressed_g1(buf_len, proof_cptr)
                // Store the commitment at its phase-ordered advice slot.
                calldatacopy(advice_walk, proof_cptr, 0x80)
                advice_walk := add(advice_walk, 0x80)
                proof_cptr := add(proof_cptr, 0x80)
            }

            // ---- theta ----
            // From this point onward the transcript alternates between
            // squeezed challenges and proof commitments exactly as
            // midnight-proofs does in `plonk/verifier.rs`.
            // theta batches lookup input expressions.
            buf_len := squeeze_to(buf_len, THETA_MPTR)
            // ---- multiplicities (one G1 per lookup) ----
            // Lookup multiplicity commitments are absorbed after theta and
            // copied into their own contiguous G1 region.
            let lookup_m_walk := LOOKUP_M_COMMS_MPTR_BASE
            for { let end := add(proof_cptr, 0x0100) }
                lt(proof_cptr, end)
                {} {
                buf_len := common_uncompressed_g1(buf_len, proof_cptr)
                calldatacopy(lookup_m_walk, proof_cptr, 0x80)
                lookup_m_walk := add(lookup_m_walk, 0x80)
                proof_cptr := add(proof_cptr, 0x80)
            }

            // ---- beta, gamma ----
            // beta and gamma are the permutation/lookup randomizers. They are
            // squeezed after lookup multiplicities and before permutation
            // product commitments, matching the native verifier schedule.
            buf_len := squeeze_to(buf_len, BETA_MPTR)
            buf_len := squeeze_to(buf_len, GAMMA_MPTR)
            // ---- permutation Z products ----
            // Permutation product commitments are used by the permutation
            // identities in the quotient numerator and later by PCS openings.
            let perm_z_walk := PERM_Z_COMMS_MPTR_BASE
            for { let end := add(proof_cptr, 0x0300) }
                lt(proof_cptr, end)
                {} {
                buf_len := common_uncompressed_g1(buf_len, proof_cptr)
                calldatacopy(perm_z_walk, proof_cptr, 0x80)
                perm_z_walk := add(perm_z_walk, 0x80)
                proof_cptr := add(proof_cptr, 0x80)
            }
            // ---- lookup helpers + accumulators (per-lookup) ----
            // Each lookup contributes zero or more helper commitments followed
            // by its lookup accumulator Z commitment. The generated layout keeps
            // helper commitments and accumulator commitments in separate memory
            // regions because the quotient/PCS schedules address them
            // differently.
            let lookup_helper_walk := LOOKUP_HELPER_COMMS_MPTR_BASE
            let lookup_z_walk := LOOKUP_Z_COMMS_MPTR_BASE
            // lookup 0: 1 helper(s) + 1 acc
            // Helper commitments for lookup 0.
            for { let end := add(proof_cptr, 0x80) }
                lt(proof_cptr, end)
                {} {
                buf_len := common_uncompressed_g1(buf_len, proof_cptr)
                calldatacopy(lookup_helper_walk, proof_cptr, 0x80)
                lookup_helper_walk := add(lookup_helper_walk, 0x80)
                proof_cptr := add(proof_cptr, 0x80)
            }
            // Accumulator commitment for lookup 0. This is
            // always one G1 when the lookup section is present.
            buf_len := common_uncompressed_g1(buf_len, proof_cptr)
            calldatacopy(lookup_z_walk, proof_cptr, 0x80)
            lookup_z_walk := add(lookup_z_walk, 0x80)
            proof_cptr := add(proof_cptr, 0x80)
            // lookup 1: 1 helper(s) + 1 acc
            // Helper commitments for lookup 1.
            for { let end := add(proof_cptr, 0x80) }
                lt(proof_cptr, end)
                {} {
                buf_len := common_uncompressed_g1(buf_len, proof_cptr)
                calldatacopy(lookup_helper_walk, proof_cptr, 0x80)
                lookup_helper_walk := add(lookup_helper_walk, 0x80)
                proof_cptr := add(proof_cptr, 0x80)
            }
            // Accumulator commitment for lookup 1. This is
            // always one G1 when the lookup section is present.
            buf_len := common_uncompressed_g1(buf_len, proof_cptr)
            calldatacopy(lookup_z_walk, proof_cptr, 0x80)
            lookup_z_walk := add(lookup_z_walk, 0x80)
            proof_cptr := add(proof_cptr, 0x80)

            // ---- trash_challenge ----
            // Midnight squeezes this challenge unconditionally, even when the
            // circuit has no trash arguments.
            // Keeping this squeeze unconditional preserves transcript
            // compatibility across circuits with and without trash columns.
            buf_len := squeeze_to(buf_len, TRASH_CHALLENGE_MPTR)
            // ---- trashcans ----
            // Trashcan commitments are optional, but when present they are
            // absorbed before y so the quotient batching challenge binds them.
            let trashcan_walk := TRASHCAN_COMMS_MPTR_BASE
            for { let end := add(proof_cptr, 0x80) }
                lt(proof_cptr, end)
                {} {
                buf_len := common_uncompressed_g1(buf_len, proof_cptr)
                calldatacopy(trashcan_walk, proof_cptr, 0x80)
                trashcan_walk := add(trashcan_walk, 0x80)
                proof_cptr := add(proof_cptr, 0x80)
            }

            // ---- y ----
            // y batches all quotient identities. Quotient commitments are read
            // only after y is sampled, matching the Rust verifier flow.
            buf_len := squeeze_to(buf_len, Y_MPTR)

            // ---- quotient commitment(s) ----
            // Each uncompressed quotient commitment is calldatacopied directly to
            // QUOTIENT_LIMB_COMMS_MPTR_BASE; the Horner fold below reads
            // them back from memory. common_uncompressed_g1 absorbs the
            // 128-byte calldata form into the transcript verbatim.
            //
            // Multi-limb quotient mode reads several Q_i commitments; single-H
            // mode renders this loop with one limb.
            let quotient_walk := QUOTIENT_LIMB_COMMS_MPTR_BASE
            for { let end := add(proof_cptr, 0x0200) }
                lt(proof_cptr, end)
                {} {
                buf_len := common_uncompressed_g1(buf_len, proof_cptr)
                calldatacopy(quotient_walk, proof_cptr, 0x80)
                quotient_walk := add(quotient_walk, 0x80)
                proof_cptr := add(proof_cptr, 0x80)
            }

            // ---- x ----
            // x is the main evaluation point. Values read after this point are
            // alleged polynomial evaluations at x or derived PCS openings.
            buf_len := squeeze_to(buf_len, X_MPTR)

            // ---- evaluations ----
            // Optimisation H3: the off-chain Solidity proof shim rewrites
            // proof scalars into BE calldata words. Spill each decoded eval
            // into REVERSED_EVALS_MPTR in the same iteration we range-check
            // it, so downstream references can use cheap mload.
            //
            // The Rust verifier conceptually reads evaluations in query order.
            // The lowering plan arranges REVERSED_EVALS_MPTR in the order used
            // by the quotient VM/direct evaluator, hence the generated name.
            {
                let eval_buf := REVERSED_EVALS_MPTR
                for { let end := add(proof_cptr, 0x0cc0) }
                    lt(proof_cptr, end)
                    {} {
                    let eval := calldataload(proof_cptr)
                    // Proof evaluation scalars must be canonical Fr elements
                    // before they are absorbed or made available to quotient
                    // reconstruction.
                    if iszero(lt(eval, r)) { revert(0, 0) }
                    // Spill for quotient numerator and PCS codegen.
                    mstore(eval_buf, eval)
                    eval_buf := add(eval_buf, 0x20)
                    // Absorb the exact BE field word used by the native
                    // Keccak transcript.
                    buf_len := common_word(buf_len, eval)
                    proof_cptr := add(proof_cptr, 0x20)
                }
            }

            // ---- x1, x2 ----
            // x1 and x2 batch the KZG multi-opening reduction. They are
            // squeezed after all polynomial evaluations are absorbed.
            buf_len := squeeze_to(buf_len, X1_MPTR)
            buf_len := squeeze_to(buf_len, X2_MPTR)

            // ---- f_com (1 uncompressed G1) ----
            // f_com is the commitment to the batched polynomial used by the PCS
            // multi-open protocol. It is both transcript material and later
            // pairing/MSM input.
            buf_len := common_uncompressed_g1(buf_len, proof_cptr)
            calldatacopy(F_COM_MPTR, proof_cptr, 0x80)
            proof_cptr := add(proof_cptr, 0x80)

            // ---- x3 ----
            // x3 is the PCS evaluation point for f_com.
            buf_len := squeeze_to(buf_len, X3_MPTR)
            // truncated-challenges mirrors midnight-proofs
            // proofs/src/poly/kzg/mod.rs:
            //   - x3 is the f_com evaluation point and is truncated
            //     immediately after squeeze.
            //   - x1 and x4 remain full squeezed Fr words, but later PCS
            //     batching stores truncate(x1^i) and truncate(x4^i) while
            //     keeping the internal power accumulators full precision.
            // This direct x3 mask is therefore one part of the PCS truncation
            // rule, not the only truncated value used by the verifier.
            mstore(X3_MPTR, and(mload(X3_MPTR), 0xffffffffffffffffffffffffffffffff))

            // ---- q_evals (one Fq per point set) ----
            // q_evals are not spilled into REVERSED_EVALS_MPTR because the PCS
            // emitter reads them as a contiguous calldata range from the saved
            // Q_EVAL_CPTR_MPTR cursor.
            //
            // Each q_eval is the claimed evaluation for one prepared point set
            // in the KZG multi-open reduction. They are still transcript
            // material and must be range-checked as Fr scalars.
            mstore(Q_EVAL_CPTR_MPTR, proof_cptr)
            for { let end := add(proof_cptr, 0xa0) }
                lt(proof_cptr, end)
                {} {
                let eval := calldataload(proof_cptr)
                // Canonical Fr check before transcript absorption.
                if iszero(lt(eval, r)) { revert(0, 0) }
                buf_len := common_word(buf_len, eval)
                proof_cptr := add(proof_cptr, 0x20)
            }

            // ---- x4 ----
            // x4 is the final PCS batching challenge, sampled after q_evals
            // and before the opening proof point pi.
            buf_len := squeeze_to(buf_len, X4_MPTR)

            // ---- pi (1 uncompressed G1) ----
            // pi is the KZG opening proof commitment. It is the last proof
            // object absorbed into the transcript and later becomes one side of
            // the final pairing check.
            buf_len := common_uncompressed_g1(buf_len, proof_cptr)
            calldatacopy(PI_MPTR, proof_cptr, 0x80)
            proof_cptr := add(proof_cptr, 0x80)

            // The hand-rolled proof parser must consume exactly the ABI
            // `proof` bytes before the `instances` length word. This is
            // redundant with the generated proof length today, but makes
            // future proof-layout drift fail closed.
            //
            // NUM_INSTANCE_CPTR is the calldata word immediately after the
            // dynamic proof bytes payload. If proof_cptr lands anywhere else,
            // some section was under-read or over-read.
            if iszero(eq(proof_cptr, NUM_INSTANCE_CPTR)) { revert(0, 0) }

            // `success` carries deferred canonicality failures from public
            // instance reads. G1/proof scalar helpers revert immediately.
            if iszero(success) { revert(0, 0) }

                // ===============================================================
            // Lagrange & instance-evaluation block (pure Fr arithmetic).
            // ===============================================================
            {
                let k := 20
                let x := mload(X_MPTR)
                // Compute x^n by repeated squaring, with n = 2^k.
                let x_n := x
                for { let idx := 0 } lt(idx, k) { idx := add(idx, 1) } {
                    x_n := mulmod(x_n, x_n, r)
                }

                let omega := mload(OMEGA_MPTR)

                // First pass writes denominators (x - omega_i) for every
                // Lagrange value needed below, then appends x^n - 1. The
                // batch inversion pass turns all of them into inverses in one
                // modexp call.
                let mptr := X_N_MPTR
                let mptr_end := add(mptr, 0x0340)
                for { let pow_of_omega := mload(OMEGA_INV_TO_L_MPTR) }
                    lt(mptr, mptr_end)
                    { mptr := add(mptr, 0x20) } {
                    mstore(mptr, addmod(x, sub(r, pow_of_omega), r))
                    pow_of_omega := mulmod(pow_of_omega, omega, r)
                }
                let x_n_minus_1 := addmod(x_n, sub(r, 1), r)
                mstore(mptr_end, x_n_minus_1)
                success := batch_invert(success, X_N_MPTR, add(mptr_end, 0x20), BATCH_INV_SCRATCH_MPTR, r)

                // Convert inverted denominators into Lagrange evaluations:
                // L_i(x) = (x^n - 1) * n^-1 * omega_i / (x - omega_i).
                mptr := X_N_MPTR
                let l_i_common := mulmod(x_n_minus_1, mload(N_INV_MPTR), r)
                for { let pow_of_omega := mload(OMEGA_INV_TO_L_MPTR) }
                    lt(mptr, mptr_end)
                    { mptr := add(mptr, 0x20) } {
                    mstore(mptr, mulmod(l_i_common, mulmod(mload(mptr), pow_of_omega, r), r))
                    pow_of_omega := mulmod(pow_of_omega, omega, r)
                }

                // l_blind is the sum of the negative-rotation Lagrange terms
                // used by the midnight-proofs blinding identity.
                let l_blind := mload(add(X_N_MPTR, 0x20))
                let l_i_cptr := add(X_N_MPTR, 0x40)
                for { let l_i_cptr_end := add(X_N_MPTR, 0x0140) }
                    lt(l_i_cptr, l_i_cptr_end)
                    { l_i_cptr := add(l_i_cptr, 0x20) } {
                    l_blind := addmod(l_blind, mload(l_i_cptr), r)
                }

                // Public instance polynomial evaluation at x. Instance words
                // have already been range-checked and absorbed in transcript
                // order; this loop only forms the linear combination.
                let instance_eval := 0
                for {
                        let instance_cptr := INSTANCE_CPTR
                        let instance_cptr_end := add(instance_cptr, 0x0200)
                    }
                    lt(instance_cptr, instance_cptr_end)
                    { instance_cptr := add(instance_cptr, 0x20)
                      l_i_cptr := add(l_i_cptr, 0x20) } {
                    instance_eval := addmod(instance_eval, mulmod(mload(l_i_cptr), calldataload(instance_cptr), r), r)
                }

                // Persist the derived values into named memory slots consumed
                // by quotient reconstruction and PCS preparation.
                let x_n_minus_1_inv := mload(mptr_end)
                let l_last := mload(X_N_MPTR)
                let l_0 := mload(add(X_N_MPTR, 0x0140))

                mstore(X_N_MPTR, x_n)
                mstore(X_N_MINUS_1_INV_MPTR, x_n_minus_1_inv)
                mstore(L_LAST_MPTR, l_last)
                mstore(L_BLIND_MPTR, l_blind)
                mstore(L_0_MPTR, l_0)
                mstore(INSTANCE_EVAL_MPTR, instance_eval)
            }

            if iszero(success) { revert(0, 0) }

    
            // ===============================================================
            // Batched identity numerator / linearization target (QuotientLowering::Direct).
            //
            // Rust source of truth:
            //   proofs/src/plonk/mod.rs::partially_evaluate_identities: identity stream in the order
            //     gates -> permutation -> lookups -> trash, m = 49 identities (29 gate, 13 permutation, 6 lookup, 1 trash)
            //   proofs/src/plonk/linearization/verifier.rs::compute_linearization_commitment:
            //     identity j carries y^(m-1-j); Some(col) identities go to the selector bucket of col, None
            //     identities are summed and negated into expected_eval (QUOTIENT_EVAL_MPTR).
            // Every gate identity is one function q_identity_<j> (header: j, source gate/polynomial, bucket,
            // weight) whose body is the gate's Expression tree written node by node; sub-trees recognised as
            // sum_exprs / pair_wise_prod sums are helper calls, each preceded by its terms. At code
            // generation, the lowered gate IR was checked against Expression::evaluate at random points
            // (IR translation validation, not this Yul), and every fold below (gate functions and family
            // loops) was checked against the identity manifest: each j once, weight Y_POW[m-1-j], its bucket.
            // ===============================================================
            {
                let y := mload(Y_MPTR)
                // r is stored once and read back below, so that it is a run-time value inside the section
                // (a DUP / one mload) rather than a 32-byte literal re-materialised at every use.
                mstore(Q_R_MPTR, r)
                // Selector buckets Q_BUCKET_0..9 and Q_MAIN_ACC (adjacent) start at zero.
                for { let q_o := 0 } lt(q_o, 0x160) { q_o := add(q_o, 0x20) } { mstore(add(Q_BUCKET_0, q_o), 0) }
                // Limb views: these vectors' limbs are not adjacent in the evaluation table, so they are
                // copied once into adjacent words (the other vectors are read in place).
                mcopy(LIMBS_A0_A6, EV_A0, 0xa0)   // LIMBS_A0_A6[0..4] = a0..a4
                mcopy(add(LIMBS_A0_A6, 0xa0), EV_A5, 0x40)   // LIMBS_A0_A6[5..6] = a5..a6
                mcopy(LIMBS_A0_A6_NEXT, EV_A0_NEXT, 0x60)   // LIMBS_A0_A6_NEXT[0..2] = a0_next..a2_next
                mcopy(add(LIMBS_A0_A6_NEXT, 0x60), EV_A3_NEXT, 0x80)   // LIMBS_A0_A6_NEXT[3..6] = a3_next..a6_next
                let q_r := mload(Q_R_MPTR)
                // Y_POW[k] = y^k for k in [0, m)   (Rust: y_pow = ONE; ...; y_pow *= y).
                {
                    let q_y_pow := 1
                    for { let q_p := Y_POW_MPTR } lt(q_p, 0x8e60) { q_p := add(q_p, 0x20) } {
                        mstore(q_p, q_y_pow)
                        q_y_pow := mulmod(q_y_pow, y, q_r)
                    }
                }
                // Identities in Rust stream order.
                // cs.gates()[0] "arith_gate"
                q_identity_0(q_r)
                // cs.gates()[1] "12_minus_34"
                q_identity_1(q_r)
                // cs.gates()[2] "parallel_add_gate"
                q_identity_2(q_r)
                q_identity_3(q_r)
                q_identity_4(q_r)
                // cs.gates()[3] "full_round_gate"
                q_identity_5(q_r)
                q_identity_6(q_r)
                q_identity_7(q_r)
                q_identity_8(q_r)
                q_identity_9(q_r)
                q_identity_10(q_r)
                // cs.gates()[5] "Foreign-field multiplication"
                // T_G5_A0_A6_X_A0_A6_NEXT = pair_wise_prod(LIMBS_A0_A6, LIMBS_A0_A6_NEXT) summed by i+j, shared by the polynomials of gate 5
                pair_wise_prod_by_degree(T_G5_A0_A6_X_A0_A6_NEXT, LIMBS_A0_A6, LIMBS_A0_A6_NEXT)
                q_identity_11(q_r)
                q_identity_12(q_r)
                q_identity_13(q_r)
                // cs.gates()[6] "Foreign-field normalization"
                // SHIFTED_LIMBS_A0_A6 = (a0..a6 @ rotation 0) + 2^112: shifted limbs x_i + shift (as norm.rs `shifted_x`), shift = 2^112
                for { let q_i := 0 } lt(q_i, 0xe0) { q_i := add(q_i, 0x20) } {
                    mstore(add(SHIFTED_LIMBS_A0_A6, q_i), addmod(mload(add(LIMBS_A0_A6, q_i)), mload(QC_19), q_r))
                }
                q_identity_14(q_r)
                q_identity_15(q_r)
                q_identity_16(q_r)
                // cs.gates()[7] "Foreign-field EC is_on_curve"
                // T_G7_A0_A6_NEXT_X_A0_A6_NEXT = pair_wise_prod(LIMBS_A0_A6_NEXT, LIMBS_A0_A6_NEXT) summed by i+j, shared by the polynomials of gate 7
                pair_wise_prod_by_degree(T_G7_A0_A6_NEXT_X_A0_A6_NEXT, LIMBS_A0_A6_NEXT, LIMBS_A0_A6_NEXT)
                // T_G7_A0_A6_X_A7_A13 = pair_wise_prod(LIMBS_A0_A6, LIMBS_A7_A13) summed by i+j, shared by the polynomials of gate 7
                pair_wise_prod_by_degree(T_G7_A0_A6_X_A7_A13, LIMBS_A0_A6, LIMBS_A7_A13)
                q_identity_17(q_r)
                q_identity_18(q_r)
                q_identity_19(q_r)
                // cs.gates()[8] "Foreign-field EC lambda slope"
                // T_G8_A0_A6_NEXT_X_A7_A13_PREV = pair_wise_prod(LIMBS_A0_A6_NEXT, LIMBS_A7_A13_PREV) summed by i+j, shared by the polynomials of gate 8
                pair_wise_prod_by_degree(T_G8_A0_A6_NEXT_X_A7_A13_PREV, LIMBS_A0_A6_NEXT, LIMBS_A7_A13_PREV)
                // T_G8_A0_A6_NEXT_X_A0_A6_PREV = pair_wise_prod(LIMBS_A0_A6_NEXT, LIMBS_A0_A6_PREV) summed by i+j, shared by the polynomials of gate 8
                pair_wise_prod_by_degree(T_G8_A0_A6_NEXT_X_A0_A6_PREV, LIMBS_A0_A6_NEXT, LIMBS_A0_A6_PREV)
                q_identity_20(q_r)
                q_identity_21(q_r)
                q_identity_22(q_r)
                // cs.gates()[9] "Foreign-field EC assert_tangent"
                // T_G9_A0_A6_X_A0_A6 = pair_wise_prod(LIMBS_A0_A6, LIMBS_A0_A6) summed by i+j, shared by the polynomials of gate 9
                pair_wise_prod_by_degree(T_G9_A0_A6_X_A0_A6, LIMBS_A0_A6, LIMBS_A0_A6)
                // T_G9_A0_A6_NEXT_X_A7_A13 = pair_wise_prod(LIMBS_A0_A6_NEXT, LIMBS_A7_A13) summed by i+j, shared by the polynomials of gate 9
                pair_wise_prod_by_degree(T_G9_A0_A6_NEXT_X_A7_A13, LIMBS_A0_A6_NEXT, LIMBS_A7_A13)
                q_identity_23(q_r)
                q_identity_24(q_r)
                q_identity_25(q_r)
                // cs.gates()[10] "Foreign-field EC assert_lambda_squared"
                // T_G10_A0_A6_NEXT_X_A0_A6_NEXT = pair_wise_prod(LIMBS_A0_A6_NEXT, LIMBS_A0_A6_NEXT) summed by i+j, shared by the polynomials of gate 10
                pair_wise_prod_by_degree(T_G10_A0_A6_NEXT_X_A0_A6_NEXT, LIMBS_A0_A6_NEXT, LIMBS_A0_A6_NEXT)
                q_identity_26(q_r)
                q_identity_27(q_r)
                q_identity_28(q_r)
                q_permutation(q_r)
                q_lookups(q_r)
                q_trash(q_r)
                // Rust: `None => expected_eval -= eval`.
                mstore(QUOTIENT_EVAL_MPTR, addmod(0, sub(q_r, mload(Q_MAIN_ACC)), q_r))
            }

            // ===============================================================
            // Prepare linearization scalars for the final PCS MSM.
            //
            // The linearized commitment is
            //   (1 - x^n) * Σ_i x_split^i * Q_i
            // + Σ_j sel_acc_j * S_j_com,
            // where x_split = x^(n-1). Instead of materializing that point
            // with a standalone G1MSM here, PCS block 5 expands the
            // linearized commitment into its quotient and selector
            // pairs inside the already-fused final MSM.
            //
            // QUOTIENT_MPTR is no longer a G1 point in this path. Its first
            // two words carry:
            //   word 0: x_split
            //   word 1: one_minus_x_n
            // ===============================================================
            {
                let x := mload(X_MPTR)
                let k := 20
                // Compute both x^n and x^(n-1) with the same squaring walk:
                // x_pow_2i tracks x^(2^i), while x_pow_2i_minus1 tracks
                // x^(2^i - 1).
                let x_pow_2i := x
                let x_pow_2i_minus1 := 1
                for { let idx := 0 } lt(idx, k) { idx := add(idx, 1) } {
                    x_pow_2i_minus1 := mulmod(
                        mulmod(x_pow_2i_minus1, x_pow_2i_minus1, r),
                        x,
                        r
                    )
                    x_pow_2i := mulmod(x_pow_2i, x_pow_2i, r)
                }
                let x_split := x_pow_2i_minus1
                let one_minus_x_n := addmod(1, sub(r, x_pow_2i), r)

                // PCS block 5 interprets this 2-word payload as scalar
                // metadata, not as a materialized G1 point.
                mstore(QUOTIENT_MPTR, x_split)
                mstore(add(QUOTIENT_MPTR, 0x20), one_minus_x_n)
            }

                // ===============================================================
            // PCS computation (multi-prepare emitter from Step 5).
            //
            // The Rust lowering stage has already expanded the KZG multi-open
            // equation into a sequence of generated Yul sub-blocks. Those
            // blocks populate:
            //   - F_EVAL_MPTR / V_MPTR scalar batching values;
            //   - FINAL_COM_MPTR for the fused commitment MSM;
            //   - PAIRING_LHS_MPTR and PAIRING_RHS_MPTR for the final pairing.
            // ===============================================================
            {
                // Generated PCS sub-block 1. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // 4 distinct rotation(s)
                    let x := mload(X_MPTR)
                    let omega := mload(OMEGA_MPTR)
                    let omega_inv := mload(OMEGA_INV_MPTR)
                    let x_pow_of_omega := x
                    mstore(add(ROT_POINTS_MPTR, 0x40), x_pow_of_omega)
                    x_pow_of_omega := mulmod(x_pow_of_omega, omega, r)
                    mstore(add(ROT_POINTS_MPTR, 0x60), x_pow_of_omega)
                    x_pow_of_omega := x
                    x_pow_of_omega := mulmod(x_pow_of_omega, omega_inv, r)
                    mstore(add(ROT_POINTS_MPTR, 0x20), x_pow_of_omega)
                    x_pow_of_omega := mulmod(x_pow_of_omega, omega_inv, r)
                    x_pow_of_omega := mulmod(x_pow_of_omega, omega_inv, r)
                    x_pow_of_omega := mulmod(x_pow_of_omega, omega_inv, r)
                    x_pow_of_omega := mulmod(x_pow_of_omega, omega_inv, r)
                    x_pow_of_omega := mulmod(x_pow_of_omega, omega_inv, r)
                    x_pow_of_omega := mulmod(x_pow_of_omega, omega_inv, r)
                    x_pow_of_omega := mulmod(x_pow_of_omega, omega_inv, r)
                    x_pow_of_omega := mulmod(x_pow_of_omega, omega_inv, r)
                    x_pow_of_omega := mulmod(x_pow_of_omega, omega_inv, r)
                    mstore(add(ROT_POINTS_MPTR, 0x0), x_pow_of_omega)
                }
                // Generated PCS sub-block 2. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // pre-compute 43 x1 power(s)
                    let x1 := mload(X1_MPTR)
                    mstore(X1_POWERS_MPTR, 1)
                    let acc := 1
                    let p := X1_POWERS_MPTR
                    for { let i := 0 } lt(i, 0x2a) { i := add(i, 1) } {
                        p := add(p, 0x20)
                        acc := mulmod(acc, x1, r)
                        mstore(p, and(acc, 0xffffffffffffffffffffffffffffffff))
                    }
                }
                // Generated PCS sub-block 3. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // q_eval_set[0]: 43 commitment(s) (rolled, m>=4)
                    // stage per-(commit, rotation) eval source addresses
                    mstore(0x8800, 0x6f00)
                    mstore(0x8820, 0x6a00)
                    mstore(0x8840, 0x75a0)
                    mstore(0x8860, 0x75c0)
                    mstore(0x8880, 0x7620)
                    mstore(0x88a0, 0x7640)
                    mstore(0x88c0, 0x76a0)
                    mstore(0x88e0, 0x6f20)
                    mstore(0x8900, 0x6f40)
                    mstore(0x8920, 0x6f60)
                    mstore(0x8940, 0x6f80)
                    mstore(0x8960, 0x6fa0)
                    mstore(0x8980, 0x6fc0)
                    mstore(0x89a0, 0x6fe0)
                    mstore(0x89c0, 0x7000)
                    mstore(0x89e0, 0x7020)
                    mstore(0x8a00, 0x7040)
                    mstore(0x8a20, 0x7060)
                    mstore(0x8a40, 0x7080)
                    mstore(0x8a60, 0x70a0)
                    mstore(0x8a80, 0x70c0)
                    mstore(0x8aa0, 0x70e0)
                    mstore(0x8ac0, 0x7100)
                    mstore(0x8ae0, 0x7120)
                    mstore(0x8b00, 0x7140)
                    mstore(0x8b20, 0x7160)
                    mstore(0x8b40, 0x7180)
                    mstore(0x8b60, 0x71a0)
                    mstore(0x8b80, 0x71c0)
                    mstore(0x8ba0, 0x71e0)
                    mstore(0x8bc0, 0x7200)
                    mstore(0x8be0, 0x7220)
                    mstore(0x8c00, 0x7240)
                    mstore(0x8c20, 0x7260)
                    mstore(0x8c40, 0x7280)
                    mstore(0x8c60, 0x72a0)
                    mstore(0x8c80, 0x72c0)
                    mstore(0x8ca0, 0x72e0)
                    mstore(0x8cc0, 0x7300)
                    mstore(0x8ce0, 0x7320)
                    mstore(0x8d00, 0x7340)
                    mstore(0x8d20, 0x7360)
                    mstore(0x8d40, QUOTIENT_EVAL_MPTR)
                    let q_eval_set_0 := mload(0x6f00)
                    let pow_p := add(X1_POWERS_MPTR, 0x20)
                    let eval_p := add(0x8800, 0x20)
                    for { let i := 1 } lt(i, 0x2b) { i := add(i, 1) } {
                        let pow := mload(pow_p)
                        q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(mload(eval_p)), pow, r), r)
                        pow_p := add(pow_p, 0x20)
                        eval_p := add(eval_p, 0x20)
                    }
                    mstore(add(Q_EVAL_SET_MPTR, 0x0), q_eval_set_0)
                }
                // Generated PCS sub-block 4. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // q_eval_set[1]: 3 commitment(s)
                    let q_eval_set_0 := mload(0x6be0)
                    let q_eval_set_1 := mload(0x6ea0)
                    q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(0x6c00), mload(add(X1_POWERS_MPTR, 0x20)), r), r)
                    q_eval_set_1 := addmod(q_eval_set_1, mulmod(mload(0x6ec0), mload(add(X1_POWERS_MPTR, 0x20)), r), r)
                    q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(0x6c20), mload(add(X1_POWERS_MPTR, 0x40)), r), r)
                    q_eval_set_1 := addmod(q_eval_set_1, mulmod(mload(0x6ee0), mload(add(X1_POWERS_MPTR, 0x40)), r), r)
                    mstore(add(Q_EVAL_SET_MPTR, 0x20), q_eval_set_0)
                    mstore(add(Q_EVAL_SET_MPTR, 0x40), q_eval_set_1)
                }
                // Generated PCS sub-block 5. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // q_eval_set[2]: 3 commitment(s)
                    let q_eval_set_0 := mload(0x7560)
                    let q_eval_set_1 := mload(0x7580)
                    q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(0x75e0), mload(add(X1_POWERS_MPTR, 0x20)), r), r)
                    q_eval_set_1 := addmod(q_eval_set_1, mulmod(mload(0x7600), mload(add(X1_POWERS_MPTR, 0x20)), r), r)
                    q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(0x7660), mload(add(X1_POWERS_MPTR, 0x40)), r), r)
                    q_eval_set_1 := addmod(q_eval_set_1, mulmod(mload(0x7680), mload(add(X1_POWERS_MPTR, 0x40)), r), r)
                    mstore(add(Q_EVAL_SET_MPTR, 0x60), q_eval_set_0)
                    mstore(add(Q_EVAL_SET_MPTR, 0x80), q_eval_set_1)
                }
                // Generated PCS sub-block 6. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // q_eval_set[3]: 11 commitment(s) (rolled, m>=4)
                    // stage per-(commit, rotation) eval source addresses
                    mstore(0x8800, 0x6a20)
                    mstore(0x8820, 0x6ac0)
                    mstore(0x8840, 0x6d40)
                    mstore(0x8860, 0x6a40)
                    mstore(0x8880, 0x6ae0)
                    mstore(0x88a0, 0x6d60)
                    mstore(0x88c0, 0x6a60)
                    mstore(0x88e0, 0x6b00)
                    mstore(0x8900, 0x6d80)
                    mstore(0x8920, 0x6a80)
                    mstore(0x8940, 0x6c40)
                    mstore(0x8960, 0x6da0)
                    mstore(0x8980, 0x6aa0)
                    mstore(0x89a0, 0x6c60)
                    mstore(0x89c0, 0x6dc0)
                    mstore(0x89e0, 0x6b20)
                    mstore(0x8a00, 0x6c80)
                    mstore(0x8a20, 0x6de0)
                    mstore(0x8a40, 0x6b40)
                    mstore(0x8a60, 0x6ca0)
                    mstore(0x8a80, 0x6e00)
                    mstore(0x8aa0, 0x6b60)
                    mstore(0x8ac0, 0x6cc0)
                    mstore(0x8ae0, 0x6e20)
                    mstore(0x8b00, 0x6b80)
                    mstore(0x8b20, 0x6ce0)
                    mstore(0x8b40, 0x6e40)
                    mstore(0x8b60, 0x6ba0)
                    mstore(0x8b80, 0x6d00)
                    mstore(0x8ba0, 0x6e60)
                    mstore(0x8bc0, 0x6bc0)
                    mstore(0x8be0, 0x6d20)
                    mstore(0x8c00, 0x6e80)
                    let q_eval_set_0 := mload(0x6a20)
                    let q_eval_set_1 := mload(0x6ac0)
                    let q_eval_set_2 := mload(0x6d40)
                    let pow_p := add(X1_POWERS_MPTR, 0x20)
                    let eval_p := add(0x8800, 0x60)
                    for { let i := 1 } lt(i, 0xb) { i := add(i, 1) } {
                        let pow := mload(pow_p)
                        q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(mload(eval_p)), pow, r), r)
                        q_eval_set_1 := addmod(q_eval_set_1, mulmod(mload(mload(add(eval_p, 0x20))), pow, r), r)
                        q_eval_set_2 := addmod(q_eval_set_2, mulmod(mload(mload(add(eval_p, 0x40))), pow, r), r)
                        pow_p := add(pow_p, 0x20)
                        eval_p := add(eval_p, 0x60)
                    }
                    mstore(add(Q_EVAL_SET_MPTR, 0xa0), q_eval_set_0)
                    mstore(add(Q_EVAL_SET_MPTR, 0xc0), q_eval_set_1)
                    mstore(add(Q_EVAL_SET_MPTR, 0xe0), q_eval_set_2)
                }
                // Generated PCS sub-block 7. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // q_eval_set[4]: 5 commitment(s) (rolled, m>=4)
                    // stage per-(commit, rotation) eval source addresses
                    mstore(0x8800, 0x7380)
                    mstore(0x8820, 0x73a0)
                    mstore(0x8840, 0x73c0)
                    mstore(0x8860, 0x73e0)
                    mstore(0x8880, 0x7400)
                    mstore(0x88a0, 0x7420)
                    mstore(0x88c0, 0x7440)
                    mstore(0x88e0, 0x7460)
                    mstore(0x8900, 0x7480)
                    mstore(0x8920, 0x74a0)
                    mstore(0x8940, 0x74c0)
                    mstore(0x8960, 0x74e0)
                    mstore(0x8980, 0x7500)
                    mstore(0x89a0, 0x7520)
                    mstore(0x89c0, 0x7540)
                    let q_eval_set_0 := mload(0x7380)
                    let q_eval_set_1 := mload(0x73a0)
                    let q_eval_set_2 := mload(0x73c0)
                    let pow_p := add(X1_POWERS_MPTR, 0x20)
                    let eval_p := add(0x8800, 0x60)
                    for { let i := 1 } lt(i, 0x5) { i := add(i, 1) } {
                        let pow := mload(pow_p)
                        q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(mload(eval_p)), pow, r), r)
                        q_eval_set_1 := addmod(q_eval_set_1, mulmod(mload(mload(add(eval_p, 0x20))), pow, r), r)
                        q_eval_set_2 := addmod(q_eval_set_2, mulmod(mload(mload(add(eval_p, 0x40))), pow, r), r)
                        pow_p := add(pow_p, 0x20)
                        eval_p := add(eval_p, 0x60)
                    }
                    mstore(add(Q_EVAL_SET_MPTR, 0x100), q_eval_set_0)
                    mstore(add(Q_EVAL_SET_MPTR, 0x120), q_eval_set_1)
                    mstore(add(Q_EVAL_SET_MPTR, 0x140), q_eval_set_2)
                }
                // Generated PCS sub-block 8. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // f_eval via Horner over 5 reversed set(s)
                    let x2 := mload(X2_MPTR)
                    let x3 := mload(X3_MPTR)
                    let f_eval := 0
                    let Q_EVAL_CPTR := mload(Q_EVAL_CPTR_MPTR)
                    let rot_pt_0 := mload(add(ROT_POINTS_MPTR, 0x0))
                    let rot_pt_1 := mload(add(ROT_POINTS_MPTR, 0x20))
                    let rot_pt_2 := mload(add(ROT_POINTS_MPTR, 0x40))
                    let rot_pt_3 := mload(add(ROT_POINTS_MPTR, 0x60))
                    // --- set 4 (cardinality 3) ---
                    {
                    let dx_0 := addmod(x3, sub(r, rot_pt_2), r)
                    let dx_1 := addmod(x3, sub(r, rot_pt_3), r)
                    let dx_2 := addmod(x3, sub(r, rot_pt_0), r)
                    let lbasis_0 := 1
                    lbasis_0 := mulmod(lbasis_0, addmod(rot_pt_2, sub(r, rot_pt_3), r), r)
                    lbasis_0 := mulmod(lbasis_0, addmod(rot_pt_2, sub(r, rot_pt_0), r), r)
                    let lbasis_1 := 1
                    lbasis_1 := mulmod(lbasis_1, addmod(rot_pt_3, sub(r, rot_pt_2), r), r)
                    lbasis_1 := mulmod(lbasis_1, addmod(rot_pt_3, sub(r, rot_pt_0), r), r)
                    let lbasis_2 := 1
                    lbasis_2 := mulmod(lbasis_2, addmod(rot_pt_0, sub(r, rot_pt_2), r), r)
                    lbasis_2 := mulmod(lbasis_2, addmod(rot_pt_0, sub(r, rot_pt_3), r), r)
                    let bp_0 := dx_0
                    let bp_1 := mulmod(bp_0, dx_1, r)
                    let bp_2 := mulmod(bp_1, dx_2, r)
                    let bp_3 := mulmod(bp_2, lbasis_0, r)
                    let bp_4 := mulmod(bp_3, lbasis_1, r)
                    let bp_5 := mulmod(bp_4, lbasis_2, r)
                    let bq := scalar_inv(bp_5)
                    let lbasis_inv_2 := mulmod(bq, bp_4, r)
                    bq := mulmod(bq, lbasis_2, r)
                    let lbasis_inv_1 := mulmod(bq, bp_3, r)
                    bq := mulmod(bq, lbasis_1, r)
                    let lbasis_inv_0 := mulmod(bq, bp_2, r)
                    bq := mulmod(bq, lbasis_0, r)
                    let dx_inv_2 := mulmod(bq, bp_1, r)
                    bq := mulmod(bq, dx_2, r)
                    let dx_inv_1 := mulmod(bq, bp_0, r)
                    bq := mulmod(bq, dx_1, r)
                    let dx_inv_0 := bq
                    let den_inv := dx_inv_0
                    den_inv := mulmod(den_inv, dx_inv_1, r)
                    den_inv := mulmod(den_inv, dx_inv_2, r)
                    let eval := mulmod(calldataload(add(Q_EVAL_CPTR, 0x80)), den_inv, r)
                    let term_0 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0x100)), dx_inv_0, r), lbasis_inv_0, r)
                    eval := addmod(eval, sub(r, term_0), r)
                    let term_1 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0x120)), dx_inv_1, r), lbasis_inv_1, r)
                    eval := addmod(eval, sub(r, term_1), r)
                    let term_2 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0x140)), dx_inv_2, r), lbasis_inv_2, r)
                    eval := addmod(eval, sub(r, term_2), r)
                    f_eval := addmod(mulmod(f_eval, x2, r), eval, r)
                    }
                    // --- set 3 (cardinality 3) ---
                    {
                    let dx_0 := addmod(x3, sub(r, rot_pt_2), r)
                    let dx_1 := addmod(x3, sub(r, rot_pt_3), r)
                    let dx_2 := addmod(x3, sub(r, rot_pt_1), r)
                    let lbasis_0 := 1
                    lbasis_0 := mulmod(lbasis_0, addmod(rot_pt_2, sub(r, rot_pt_3), r), r)
                    lbasis_0 := mulmod(lbasis_0, addmod(rot_pt_2, sub(r, rot_pt_1), r), r)
                    let lbasis_1 := 1
                    lbasis_1 := mulmod(lbasis_1, addmod(rot_pt_3, sub(r, rot_pt_2), r), r)
                    lbasis_1 := mulmod(lbasis_1, addmod(rot_pt_3, sub(r, rot_pt_1), r), r)
                    let lbasis_2 := 1
                    lbasis_2 := mulmod(lbasis_2, addmod(rot_pt_1, sub(r, rot_pt_2), r), r)
                    lbasis_2 := mulmod(lbasis_2, addmod(rot_pt_1, sub(r, rot_pt_3), r), r)
                    let bp_0 := dx_0
                    let bp_1 := mulmod(bp_0, dx_1, r)
                    let bp_2 := mulmod(bp_1, dx_2, r)
                    let bp_3 := mulmod(bp_2, lbasis_0, r)
                    let bp_4 := mulmod(bp_3, lbasis_1, r)
                    let bp_5 := mulmod(bp_4, lbasis_2, r)
                    let bq := scalar_inv(bp_5)
                    let lbasis_inv_2 := mulmod(bq, bp_4, r)
                    bq := mulmod(bq, lbasis_2, r)
                    let lbasis_inv_1 := mulmod(bq, bp_3, r)
                    bq := mulmod(bq, lbasis_1, r)
                    let lbasis_inv_0 := mulmod(bq, bp_2, r)
                    bq := mulmod(bq, lbasis_0, r)
                    let dx_inv_2 := mulmod(bq, bp_1, r)
                    bq := mulmod(bq, dx_2, r)
                    let dx_inv_1 := mulmod(bq, bp_0, r)
                    bq := mulmod(bq, dx_1, r)
                    let dx_inv_0 := bq
                    let den_inv := dx_inv_0
                    den_inv := mulmod(den_inv, dx_inv_1, r)
                    den_inv := mulmod(den_inv, dx_inv_2, r)
                    let eval := mulmod(calldataload(add(Q_EVAL_CPTR, 0x60)), den_inv, r)
                    let term_0 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0xa0)), dx_inv_0, r), lbasis_inv_0, r)
                    eval := addmod(eval, sub(r, term_0), r)
                    let term_1 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0xc0)), dx_inv_1, r), lbasis_inv_1, r)
                    eval := addmod(eval, sub(r, term_1), r)
                    let term_2 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0xe0)), dx_inv_2, r), lbasis_inv_2, r)
                    eval := addmod(eval, sub(r, term_2), r)
                    f_eval := addmod(mulmod(f_eval, x2, r), eval, r)
                    }
                    // --- set 2 (cardinality 2) ---
                    {
                    let dx_0 := addmod(x3, sub(r, rot_pt_2), r)
                    let dx_1 := addmod(x3, sub(r, rot_pt_3), r)
                    let lbasis_0 := 1
                    lbasis_0 := mulmod(lbasis_0, addmod(rot_pt_2, sub(r, rot_pt_3), r), r)
                    let lbasis_1 := 1
                    lbasis_1 := mulmod(lbasis_1, addmod(rot_pt_3, sub(r, rot_pt_2), r), r)
                    let bp_0 := dx_0
                    let bp_1 := mulmod(bp_0, dx_1, r)
                    let bp_2 := mulmod(bp_1, lbasis_0, r)
                    let bp_3 := mulmod(bp_2, lbasis_1, r)
                    let bq := scalar_inv(bp_3)
                    let lbasis_inv_1 := mulmod(bq, bp_2, r)
                    bq := mulmod(bq, lbasis_1, r)
                    let lbasis_inv_0 := mulmod(bq, bp_1, r)
                    bq := mulmod(bq, lbasis_0, r)
                    let dx_inv_1 := mulmod(bq, bp_0, r)
                    bq := mulmod(bq, dx_1, r)
                    let dx_inv_0 := bq
                    let den_inv := dx_inv_0
                    den_inv := mulmod(den_inv, dx_inv_1, r)
                    let eval := mulmod(calldataload(add(Q_EVAL_CPTR, 0x40)), den_inv, r)
                    let term_0 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0x60)), dx_inv_0, r), lbasis_inv_0, r)
                    eval := addmod(eval, sub(r, term_0), r)
                    let term_1 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0x80)), dx_inv_1, r), lbasis_inv_1, r)
                    eval := addmod(eval, sub(r, term_1), r)
                    f_eval := addmod(mulmod(f_eval, x2, r), eval, r)
                    }
                    // --- set 1 (cardinality 2) ---
                    {
                    let dx_0 := addmod(x3, sub(r, rot_pt_2), r)
                    let dx_1 := addmod(x3, sub(r, rot_pt_1), r)
                    let lbasis_0 := 1
                    lbasis_0 := mulmod(lbasis_0, addmod(rot_pt_2, sub(r, rot_pt_1), r), r)
                    let lbasis_1 := 1
                    lbasis_1 := mulmod(lbasis_1, addmod(rot_pt_1, sub(r, rot_pt_2), r), r)
                    let bp_0 := dx_0
                    let bp_1 := mulmod(bp_0, dx_1, r)
                    let bp_2 := mulmod(bp_1, lbasis_0, r)
                    let bp_3 := mulmod(bp_2, lbasis_1, r)
                    let bq := scalar_inv(bp_3)
                    let lbasis_inv_1 := mulmod(bq, bp_2, r)
                    bq := mulmod(bq, lbasis_1, r)
                    let lbasis_inv_0 := mulmod(bq, bp_1, r)
                    bq := mulmod(bq, lbasis_0, r)
                    let dx_inv_1 := mulmod(bq, bp_0, r)
                    bq := mulmod(bq, dx_1, r)
                    let dx_inv_0 := bq
                    let den_inv := dx_inv_0
                    den_inv := mulmod(den_inv, dx_inv_1, r)
                    let eval := mulmod(calldataload(add(Q_EVAL_CPTR, 0x20)), den_inv, r)
                    let term_0 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0x20)), dx_inv_0, r), lbasis_inv_0, r)
                    eval := addmod(eval, sub(r, term_0), r)
                    let term_1 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0x40)), dx_inv_1, r), lbasis_inv_1, r)
                    eval := addmod(eval, sub(r, term_1), r)
                    f_eval := addmod(mulmod(f_eval, x2, r), eval, r)
                    }
                    // --- set 0 (cardinality 1) ---
                    {
                    let dx0 := addmod(x3, sub(r, rot_pt_2), r)
                    let dx0_inv := scalar_inv(dx0)
                    let eval := mulmod(addmod(calldataload(add(Q_EVAL_CPTR, 0x0)), sub(r, mload(add(Q_EVAL_SET_MPTR, 0x0))), r), dx0_inv, r)
                    f_eval := addmod(mulmod(f_eval, x2, r), eval, r)
                    }
                    mstore(F_EVAL_MPTR, f_eval)
                }
                // Generated PCS sub-block 9. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // build final_com and v (KZG single-opening proof, fused MSM)
                    // final MSM input length from circuit/VK shape: 78 term(s)
                    let x4 := mload(X4_MPTR)
                    let lin_x_split := mload(QUOTIENT_MPTR)
                    let lin_one_minus_x_n := mload(add(QUOTIENT_MPTR, 0x20))
                    let Q_EVAL_CPTR := mload(Q_EVAL_CPTR_MPTR)
                    let x4_pow_full := 1
                    x4_pow_full := mulmod(x4_pow_full, x4, r)
                    let x4_pow_1 := and(x4_pow_full, 0xffffffffffffffffffffffffffffffff)
                    x4_pow_full := mulmod(x4_pow_full, x4, r)
                    let x4_pow_2 := and(x4_pow_full, 0xffffffffffffffffffffffffffffffff)
                    x4_pow_full := mulmod(x4_pow_full, x4, r)
                    let x4_pow_3 := and(x4_pow_full, 0xffffffffffffffffffffffffffffffff)
                    x4_pow_full := mulmod(x4_pow_full, x4, r)
                    let x4_pow_4 := and(x4_pow_full, 0xffffffffffffffffffffffffffffffff)
                    x4_pow_full := mulmod(x4_pow_full, x4, r)
                    let x4_pow_5 := and(x4_pow_full, 0xffffffffffffffffffffffffffffffff)
                    let v := calldataload(Q_EVAL_CPTR)
                    v := addmod(v, mulmod(calldataload(add(Q_EVAL_CPTR, 0x20)), x4_pow_1, r), r)
                    v := addmod(v, mulmod(calldataload(add(Q_EVAL_CPTR, 0x40)), x4_pow_2, r), r)
                    v := addmod(v, mulmod(calldataload(add(Q_EVAL_CPTR, 0x60)), x4_pow_3, r), r)
                    v := addmod(v, mulmod(calldataload(add(Q_EVAL_CPTR, 0x80)), x4_pow_4, r), r)
                    v := addmod(v, mulmod(mload(F_EVAL_MPTR), x4_pow_5, r), r)
                    mcopy(0x8800, 0x7dc0, 0x80)
                    mstore(0x8880, 1)
                    mcopy(0x88a0, 0x7e40, 0x80)
                    mstore(0x8920, mload(add(X1_POWERS_MPTR, 0x40)))
                    mcopy(0x8940, 0x8240, 0x80)
                    mstore(0x89c0, mload(add(X1_POWERS_MPTR, 0x60)))
                    mcopy(0x89e0, 0x7ec0, 0x80)
                    mstore(0x8a60, mload(add(X1_POWERS_MPTR, 0x80)))
                    mcopy(0x8a80, 0x82c0, 0x80)
                    mstore(0x8b00, mload(add(X1_POWERS_MPTR, 0xa0)))
                    mcopy(0x8b20, 0x8440, 0x80)
                    mstore(0x8ba0, mload(add(X1_POWERS_MPTR, 0xc0)))
                    mcopy(0x8bc0, 0x3c80, 0x80)
                    mstore(0x8c40, mload(add(X1_POWERS_MPTR, 0xe0)))
                    mcopy(0x8c60, 0x3a00, 0x80)
                    mstore(0x8ce0, mload(add(X1_POWERS_MPTR, 0x100)))
                    mcopy(0x8d00, 0x3a80, 0x80)
                    mstore(0x8d80, mload(add(X1_POWERS_MPTR, 0x120)))
                    mcopy(0x8da0, 0x3b00, 0x80)
                    mstore(0x8e20, mload(add(X1_POWERS_MPTR, 0x140)))
                    mcopy(0x8e40, 0x3b80, 0x80)
                    mstore(0x8ec0, mload(add(X1_POWERS_MPTR, 0x160)))
                    mcopy(0x8ee0, 0x3c00, 0x80)
                    mstore(0x8f60, mload(add(X1_POWERS_MPTR, 0x180)))
                    mcopy(0x8f80, 0x3800, 0x80)
                    mstore(0x9000, mload(add(X1_POWERS_MPTR, 0x1a0)))
                    mcopy(0x9020, 0x3880, 0x80)
                    mstore(0x90a0, mload(add(X1_POWERS_MPTR, 0x1c0)))
                    mcopy(0x90c0, 0x3900, 0x80)
                    mstore(0x9140, mload(add(X1_POWERS_MPTR, 0x1e0)))
                    mcopy(0x9160, 0x3980, 0x80)
                    mstore(0x91e0, mload(add(X1_POWERS_MPTR, 0x200)))
                    mcopy(0x9200, 0x3d00, 0x80)
                    mstore(0x9280, mload(add(X1_POWERS_MPTR, 0x220)))
                    mcopy(0x92a0, 0x3d80, 0x80)
                    mstore(0x9320, mload(add(X1_POWERS_MPTR, 0x240)))
                    mcopy(0x9340, 0x3e00, 0x80)
                    mstore(0x93c0, mload(add(X1_POWERS_MPTR, 0x260)))
                    mcopy(0x93e0, 0x3e80, 0x80)
                    mstore(0x9460, mload(add(X1_POWERS_MPTR, 0x280)))
                    mcopy(0x9480, 0x4080, 0x80)
                    mstore(0x9500, mload(add(X1_POWERS_MPTR, 0x2a0)))
                    mcopy(0x9520, 0x4180, 0x80)
                    mstore(0x95a0, mload(add(X1_POWERS_MPTR, 0x2c0)))
                    mcopy(0x95c0, 0x4500, 0x80)
                    mstore(0x9640, mload(add(X1_POWERS_MPTR, 0x2e0)))
                    mcopy(0x9660, 0x4580, 0x80)
                    mstore(0x96e0, mload(add(X1_POWERS_MPTR, 0x300)))
                    mcopy(0x9700, 0x4600, 0x80)
                    mstore(0x9780, mload(add(X1_POWERS_MPTR, 0x320)))
                    mcopy(0x97a0, 0x4680, 0x80)
                    mstore(0x9820, mload(add(X1_POWERS_MPTR, 0x340)))
                    mcopy(0x9840, 0x4700, 0x80)
                    mstore(0x98c0, mload(add(X1_POWERS_MPTR, 0x360)))
                    mcopy(0x98e0, 0x4780, 0x80)
                    mstore(0x9960, mload(add(X1_POWERS_MPTR, 0x380)))
                    mcopy(0x9980, 0x4800, 0x80)
                    mstore(0x9a00, mload(add(X1_POWERS_MPTR, 0x3a0)))
                    mcopy(0x9a20, 0x4880, 0x80)
                    mstore(0x9aa0, mload(add(X1_POWERS_MPTR, 0x3c0)))
                    mcopy(0x9ac0, 0x4900, 0x80)
                    mstore(0x9b40, mload(add(X1_POWERS_MPTR, 0x3e0)))
                    mcopy(0x9b60, 0x4980, 0x80)
                    mstore(0x9be0, mload(add(X1_POWERS_MPTR, 0x400)))
                    mcopy(0x9c00, 0x4a00, 0x80)
                    mstore(0x9c80, mload(add(X1_POWERS_MPTR, 0x420)))
                    mcopy(0x9ca0, 0x4a80, 0x80)
                    mstore(0x9d20, mload(add(X1_POWERS_MPTR, 0x440)))
                    mcopy(0x9d40, 0x4b00, 0x80)
                    mstore(0x9dc0, mload(add(X1_POWERS_MPTR, 0x460)))
                    mcopy(0x9de0, 0x4b80, 0x80)
                    mstore(0x9e60, mload(add(X1_POWERS_MPTR, 0x480)))
                    mcopy(0x9e80, 0x4c00, 0x80)
                    mstore(0x9f00, mload(add(X1_POWERS_MPTR, 0x4a0)))
                    mcopy(0x9f20, 0x4c80, 0x80)
                    mstore(0x9fa0, mload(add(X1_POWERS_MPTR, 0x4c0)))
                    mcopy(0x9fc0, 0x4d00, 0x80)
                    mstore(0xa040, mload(add(X1_POWERS_MPTR, 0x4e0)))
                    mcopy(0xa060, 0x4d80, 0x80)
                    mstore(0xa0e0, mload(add(X1_POWERS_MPTR, 0x500)))
                    mcopy(0xa100, 0x4e00, 0x80)
                    mstore(0xa180, mload(add(X1_POWERS_MPTR, 0x520)))
                    let lin_query_scalar_41 := mload(add(X1_POWERS_MPTR, 0x540))
                    let lin_cur_scalar_41 := mulmod(lin_query_scalar_41, lin_one_minus_x_n, r)
                    mcopy(0xa1a0, add(QUOTIENT_LIMB_COMMS_MPTR_BASE, 0x0), 0x80)
                    mstore(0xa220, lin_cur_scalar_41)
                    lin_cur_scalar_41 := mulmod(lin_cur_scalar_41, lin_x_split, r)
                    mcopy(0xa240, add(QUOTIENT_LIMB_COMMS_MPTR_BASE, 0x80), 0x80)
                    mstore(0xa2c0, lin_cur_scalar_41)
                    lin_cur_scalar_41 := mulmod(lin_cur_scalar_41, lin_x_split, r)
                    mcopy(0xa2e0, add(QUOTIENT_LIMB_COMMS_MPTR_BASE, 0x100), 0x80)
                    mstore(0xa360, lin_cur_scalar_41)
                    lin_cur_scalar_41 := mulmod(lin_cur_scalar_41, lin_x_split, r)
                    mcopy(0xa380, add(QUOTIENT_LIMB_COMMS_MPTR_BASE, 0x180), 0x80)
                    mstore(0xa400, lin_cur_scalar_41)
                    mcopy(0xa420, 0x3f00, 0x80)
                    mstore(0xa4a0, mulmod(lin_query_scalar_41, mload(add(SELECTOR_ACC_MPTR, 0x0)), r))
                    mcopy(0xa4c0, 0x3f80, 0x80)
                    mstore(0xa540, mulmod(lin_query_scalar_41, mload(add(SELECTOR_ACC_MPTR, 0x20)), r))
                    mcopy(0xa560, 0x4000, 0x80)
                    mstore(0xa5e0, mulmod(lin_query_scalar_41, mload(add(SELECTOR_ACC_MPTR, 0x40)), r))
                    mcopy(0xa600, 0x4100, 0x80)
                    mstore(0xa680, mulmod(lin_query_scalar_41, mload(add(SELECTOR_ACC_MPTR, 0x60)), r))
                    mcopy(0xa6a0, 0x4200, 0x80)
                    mstore(0xa720, mulmod(lin_query_scalar_41, mload(add(SELECTOR_ACC_MPTR, 0x80)), r))
                    mcopy(0xa740, 0x4280, 0x80)
                    mstore(0xa7c0, mulmod(lin_query_scalar_41, mload(add(SELECTOR_ACC_MPTR, 0xa0)), r))
                    mcopy(0xa7e0, 0x4300, 0x80)
                    mstore(0xa860, mulmod(lin_query_scalar_41, mload(add(SELECTOR_ACC_MPTR, 0xc0)), r))
                    mcopy(0xa880, 0x4380, 0x80)
                    mstore(0xa900, mulmod(lin_query_scalar_41, mload(add(SELECTOR_ACC_MPTR, 0xe0)), r))
                    mcopy(0xa920, 0x4400, 0x80)
                    mstore(0xa9a0, mulmod(lin_query_scalar_41, mload(add(SELECTOR_ACC_MPTR, 0x100)), r))
                    mcopy(0xa9c0, 0x4480, 0x80)
                    mstore(0xaa40, mulmod(lin_query_scalar_41, mload(add(SELECTOR_ACC_MPTR, 0x120)), r))
                    mcopy(0xaa60, 0x7c40, 0x80)
                    mstore(0xaae0, x4_pow_1)
                    mcopy(0xab00, 0x7cc0, 0x80)
                    mstore(0xab80, mulmod(mload(add(X1_POWERS_MPTR, 0x20)), x4_pow_1, r))
                    mcopy(0xaba0, 0x7d40, 0x80)
                    mstore(0xac20, mulmod(mload(add(X1_POWERS_MPTR, 0x40)), x4_pow_1, r))
                    mcopy(0xac40, 0x81c0, 0x80)
                    mstore(0xacc0, x4_pow_2)
                    mcopy(0xace0, 0x8340, 0x80)
                    mstore(0xad60, mulmod(mload(add(X1_POWERS_MPTR, 0x20)), x4_pow_2, r))
                    mcopy(0xad80, 0x83c0, 0x80)
                    mstore(0xae00, mulmod(mload(add(X1_POWERS_MPTR, 0x40)), x4_pow_2, r))
                    mcopy(0xae20, 0x76c0, 0x80)
                    mstore(0xaea0, x4_pow_3)
                    mcopy(0xaec0, 0x7740, 0x80)
                    mstore(0xaf40, mulmod(mload(add(X1_POWERS_MPTR, 0x20)), x4_pow_3, r))
                    mcopy(0xaf60, 0x77c0, 0x80)
                    mstore(0xafe0, mulmod(mload(add(X1_POWERS_MPTR, 0x40)), x4_pow_3, r))
                    mcopy(0xb000, 0x7840, 0x80)
                    mstore(0xb080, mulmod(mload(add(X1_POWERS_MPTR, 0x60)), x4_pow_3, r))
                    mcopy(0xb0a0, 0x78c0, 0x80)
                    mstore(0xb120, mulmod(mload(add(X1_POWERS_MPTR, 0x80)), x4_pow_3, r))
                    mcopy(0xb140, 0x7940, 0x80)
                    mstore(0xb1c0, mulmod(mload(add(X1_POWERS_MPTR, 0xa0)), x4_pow_3, r))
                    mcopy(0xb1e0, 0x79c0, 0x80)
                    mstore(0xb260, mulmod(mload(add(X1_POWERS_MPTR, 0xc0)), x4_pow_3, r))
                    mcopy(0xb280, 0x7a40, 0x80)
                    mstore(0xb300, mulmod(mload(add(X1_POWERS_MPTR, 0xe0)), x4_pow_3, r))
                    mcopy(0xb320, 0x7ac0, 0x80)
                    mstore(0xb3a0, mulmod(mload(add(X1_POWERS_MPTR, 0x100)), x4_pow_3, r))
                    mcopy(0xb3c0, 0x7b40, 0x80)
                    mstore(0xb440, mulmod(mload(add(X1_POWERS_MPTR, 0x120)), x4_pow_3, r))
                    mcopy(0xb460, 0x7bc0, 0x80)
                    mstore(0xb4e0, mulmod(mload(add(X1_POWERS_MPTR, 0x140)), x4_pow_3, r))
                    mcopy(0xb500, 0x7f40, 0x80)
                    mstore(0xb580, x4_pow_4)
                    mcopy(0xb5a0, 0x7fc0, 0x80)
                    mstore(0xb620, mulmod(mload(add(X1_POWERS_MPTR, 0x20)), x4_pow_4, r))
                    mcopy(0xb640, 0x8040, 0x80)
                    mstore(0xb6c0, mulmod(mload(add(X1_POWERS_MPTR, 0x40)), x4_pow_4, r))
                    mcopy(0xb6e0, 0x80c0, 0x80)
                    mstore(0xb760, mulmod(mload(add(X1_POWERS_MPTR, 0x60)), x4_pow_4, r))
                    mcopy(0xb780, 0x8140, 0x80)
                    mstore(0xb800, mulmod(mload(add(X1_POWERS_MPTR, 0x80)), x4_pow_4, r))
                    mcopy(0xb820, F_COM_MPTR, 0x80)
                    mstore(0xb8a0, x4_pow_5)
                    if success {
                        success := staticcall(gas(), 0x0c, 0x8800, 0x30c0, FINAL_COM_MPTR, 0x80)
                        success := and(success, eq(returndatasize(), 0x80))
                    }
                    mstore(V_MPTR, v)
                }
                // Generated PCS sub-block 10. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // Scale z*pi - vG before the final pairing check
                    // pairing inputs (LHS = pi; RHS = final_com - v*G + x3*pi)
                    mcopy(PAIRING_LHS_MPTR, PI_MPTR, 0x80)
                    mcopy(0x80, G1_BASE_MPTR, 0x80)
                    mstore(0x100, addmod(0, sub(r, mload(V_MPTR)), r))
                    if success {
                        success := staticcall(gas(), 0x0c, 0x80, 0xa0, 0x80, 0x80)
                        success := and(success, eq(returndatasize(), 0x80))
                    }
                    mcopy(0x100, FINAL_COM_MPTR, 0x80)
                    if success {
                        success := staticcall(gas(), 0x0b, 0x80, 0x100, 0x80, 0x80)
                        success := and(success, eq(returndatasize(), 0x80))
                    }
                    mcopy(0x100, PI_MPTR, 0x80)
                    mstore(0x180, mload(X3_MPTR))
                    if success {
                        success := staticcall(gas(), 0x0c, 0x100, 0xa0, 0x100, 0x80)
                        success := and(success, eq(returndatasize(), 0x80))
                    }
                    if success {
                        success := staticcall(gas(), 0x0b, 0x80, 0x100, 0x80, 0x80)
                        success := and(success, eq(returndatasize(), 0x80))
                    }
                    mcopy(PAIRING_RHS_MPTR, 0x80, 0x80)
                }
            }

                // Batch the prevalidated public IVC accumulator pairing equation
            // into the final KZG pairing.
            //
            // We do not simply multiply the two pairing equations together:
            // two bad equations could cancel. Instead, after all four G1
            // pairing inputs are fixed, derive a verifier-local randomizer
            // alpha and check:
            //
            //   e(kzg_rhs + alpha * acc_rhs, G2_BASE)
            // * e(kzg_lhs + alpha * acc_lhs, NEG_S_G2_BASE) == 1
            //
            // If either original equation is bad, this combined equation
            // holds for at most one alpha in Fr.
            {
                let batch_ptr := 0x0100

                // Domain || KZG rhs/lhs || accumulator rhs/lhs.
                mstore(batch_ptr, 0x70616972696e672d62617463682d6163632d6b7a670000000000000000)
                mcopy(add(batch_ptr, 0x20),  PAIRING_RHS_MPTR, 0x80)
                mcopy(add(batch_ptr, 0xa0),  PAIRING_LHS_MPTR, 0x80)
                mcopy(add(batch_ptr, 0x0120), ACC_RHS_MPTR,     0x80)
                mcopy(add(batch_ptr, 0x01a0), ACC_LHS_MPTR,     0x80)
                // alpha is Fiat-Shamir over the fully materialized pairing
                // inputs. Replace the negligible zero draw with one so the
                // accumulator equation cannot be accidentally dropped.
                let acc_pair_alpha := mod(keccak256(batch_ptr, 0x0220), r)
                if iszero(acc_pair_alpha) { acc_pair_alpha := 1 }

                // PAIRING_RHS_MPTR += alpha * ACC_RHS_MPTR.
                // First compute alpha * ACC_RHS with a one-pair G1MSM, then
                // add it into the KZG RHS point.
                mcopy(batch_ptr, ACC_RHS_MPTR, 0x80)
                mstore(add(batch_ptr, 0x80), acc_pair_alpha)
                if success {
                    success := staticcall(gas(), 0x0c, batch_ptr, 0xa0, batch_ptr, 0x80)
                    success := and(success, eq(returndatasize(), 0x80))
                }
                mcopy(add(batch_ptr, 0x80), PAIRING_RHS_MPTR, 0x80)
                if success {
                    success := staticcall(gas(), 0x0b, batch_ptr, 0x0100, PAIRING_RHS_MPTR, 0x80)
                    success := and(success, eq(returndatasize(), 0x80))
                }

                // PAIRING_LHS_MPTR += alpha * ACC_LHS_MPTR.
                // Mirror the same randomized batching on the KZG LHS point.
                mcopy(batch_ptr, ACC_LHS_MPTR, 0x80)
                mstore(add(batch_ptr, 0x80), acc_pair_alpha)
                if success {
                    success := staticcall(gas(), 0x0c, batch_ptr, 0xa0, batch_ptr, 0x80)
                    success := and(success, eq(returndatasize(), 0x80))
                }
                mcopy(add(batch_ptr, 0x80), PAIRING_LHS_MPTR, 0x80)
                if success {
                    success := staticcall(gas(), 0x0b, batch_ptr, 0x0100, PAIRING_LHS_MPTR, 0x80)
                    success := and(success, eq(returndatasize(), 0x80))
                }
            }

            // The Yul `ec_pairing` helper checks
            //   e(arg0, G2_BASE) * e(arg1, NEG_S_G2_BASE) == 1
            // i.e.  e(arg0, [1]_2) = e(arg1, [s]_2).
            //
            // The KZG pairing identity is
            //   e(final_com - v*G + x3*pi, [1]_2) = e(pi, [s]_2),
            // so arg0 must be (final_com - v*G + x3*pi) and arg1 must be
            // pi. The PAIRING_*_MPTR slots store
            //   PAIRING_LHS_MPTR := pi
            //   PAIRING_RHS_MPTR := final_com - v*G + x3*pi
            // -- the historical "LHS"/"RHS" naming follows the dual MSM
            // accumulator (left = pi, right = combined) and *not* the
            // pairing argument order. Pass them swapped to ec_pairing.
            if iszero(success) { revert(0, 0) }
            success := ec_pairing(success, PAIRING_RHS_MPTR, PAIRING_LHS_MPTR)

    

            // Success path is terminal. Invalid inputs have already reverted,
            // so the Solidity ABI observes `true`.
            mstore(RETURN_MPTR, 1)
            return(RETURN_MPTR, 0x20)
        }
    }
}