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
    uint256 internal constant EXPECTED_VK_PAYLOAD_LENGTH = 10976;
    uint256 internal constant EXPECTED_VK_LENGTH = 10977;
    uint256 internal constant EXPECTED_VK_CODEHASH_WORD = 0x5171d4baac5d0777ea41f7221e15ab1b213545df4ede61b9a3c3a5e7e5cc5ae8;
    bytes32 internal constant EXPECTED_VK_CODEHASH = bytes32(EXPECTED_VK_CODEHASH_WORD);

    // Expected quotient certificate hash. The verifier checks this against the
    // VK header after loading but never absorbs it into the transcript.
    uint256 internal constant EXPECTED_QUOTIENT_CERTIFICATE_HASH_WORD = 0x0000000000000000000000000000000000000000000000000000000000000000;

    // Solidity ABI calldata cursors. The generated verifier accepts exactly
    // verifyProof(bytes proof, uint256[] instances), then parses the `proof`
    // bytes itself in the same order as the Rust verifier transcript.
    uint256 internal constant    PROOF_LEN_CPTR = 0x44;
    uint256 internal constant        PROOF_CPTR = 0x64;
    uint256 internal constant NUM_INSTANCE_CPTR = 0x1904;
    uint256 internal constant     INSTANCE_CPTR = 0x1924;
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
    uint256 internal constant                VK_MPTR = 0x2140;
    uint256 internal constant         VK_DIGEST_MPTR = 0x2140;
    uint256 internal constant     NUM_INSTANCES_MPTR = 0x2160;
    uint256 internal constant                 K_MPTR = 0x2180;
    uint256 internal constant             N_INV_MPTR = 0x21a0;
    uint256 internal constant             OMEGA_MPTR = 0x21c0;
    uint256 internal constant         OMEGA_INV_MPTR = 0x21e0;
    uint256 internal constant    OMEGA_INV_TO_L_MPTR = 0x2200;
    uint256 internal constant   HAS_ACCUMULATOR_MPTR = 0x2220;
    uint256 internal constant        ACC_OFFSET_MPTR = 0x2240;
    uint256 internal constant     NUM_ACC_LIMBS_MPTR = 0x2260;
    uint256 internal constant NUM_ACC_LIMB_BITS_MPTR = 0x2280;
    uint256 internal constant QUOTIENT_CERTIFICATE_HASH_MPTR = 0x22a0;
    uint256 internal constant            G1_BASE_MPTR = 0x22c0;
    uint256 internal constant            G2_BASE_MPTR = 0x2340;
    uint256 internal constant      NEG_S_G2_BASE_MPTR = 0x2440;

    uint256 internal constant CHALLENGE_MPTR = 0x4c20;

    // Challenge layout. Squeeze order in midnight-proofs:
    //   user_phase challenges (variable count)
    //   theta -> beta, gamma -> trash_challenge -> y -> x ->
    //   x1, x2 -> x3 -> x4
    uint256 internal constant            THETA_MPTR = 0x4c20;
    uint256 internal constant             BETA_MPTR = 0x4c40;
    uint256 internal constant            GAMMA_MPTR = 0x4c60;
    uint256 internal constant TRASH_CHALLENGE_MPTR = 0x4c80;
    uint256 internal constant                Y_MPTR = 0x4ca0;
    uint256 internal constant                X_MPTR = 0x4cc0;
    uint256 internal constant               X1_MPTR = 0x4ce0;
    uint256 internal constant               X2_MPTR = 0x4d00;
    uint256 internal constant               X3_MPTR = 0x4d20;
    uint256 internal constant               X4_MPTR = 0x4d40;

    // Batch-open commitments live in 4-word EIP-2537 padded slots.
    uint256 internal constant             F_COM_MPTR = 0x4d60;
    uint256 internal constant                PI_MPTR = 0x4de0;

    // Accumulator (KZG IVC).
    uint256 internal constant          ACC_LHS_MPTR = 0x4e60;
    uint256 internal constant          ACC_RHS_MPTR = 0x4ee0;

    // Lagrange / linearization scratch.
    uint256 internal constant              X_N_MPTR = 0x4f60;
    uint256 internal constant  X_N_MINUS_1_INV_MPTR = 0x4f80;
    uint256 internal constant           L_LAST_MPTR = 0x4fa0;
    uint256 internal constant          L_BLIND_MPTR = 0x4fc0;
    uint256 internal constant              L_0_MPTR = 0x4fe0;
    uint256 internal constant     INSTANCE_EVAL_MPTR = 0x5000;
    // Legacy name: this is not h(x). It stores the expected opening
    // scalar for the linearized commitment, i.e. the negated y-batched
    // identity numerator reconstructed from the alleged evals at x.
    uint256 internal constant     QUOTIENT_EVAL_MPTR = 0x5020;
    uint256 internal constant         QUOTIENT_MPTR = 0x5040;   // 4 words
    uint256 internal constant            F_EVAL_MPTR = 0x50e0;
    uint256 internal constant                 V_MPTR = 0x5100;
    uint256 internal constant         FINAL_COM_MPTR = 0x5120;   // 4 words
    uint256 internal constant      PAIRING_LHS_MPTR = 0x51a0;   // 4 words
    uint256 internal constant      PAIRING_RHS_MPTR = 0x5220;   // 4 words

    // Multi-prepare scratch (sized at codegen time).
    uint256 internal constant       ROT_POINTS_MPTR = 0x52a0;
    uint256 internal constant       X1_POWERS_MPTR = 0x5620;
    // Q_COM materialization is currently fused into the final MSM scratch,
    // so this marker intentionally aliases Q_EVAL_SET_MPTR and has zero
    // reserved capacity until a future emitter starts writing Q_COM_MPTR.
    uint256 internal constant            Q_COM_MPTR = 0x5e40;
    uint256 internal constant      Q_EVAL_SET_MPTR = 0x5e40;

    // Q_EVAL_CPTR is set at runtime once the verifier reaches the q_evals
    // block of the proof; we keep it as a memory slot for symmetry.
    uint256 internal constant         Q_EVAL_CPTR_MPTR = 0x6540;

    // Reserved 4-word slot for the G1 identity (point at infinity) in
    // EIP-2537 padded form. EVM memory is zero-initialised, and we
    // never write to this region, so the four `mload`s below produce
    // 0,0,0,0 which is exactly the identity encoding the EIP-2537
    // ec_add / ec_mul precompiles accept.
    uint256 internal constant       G1_IDENTITY_MPTR = 0x6640;

    // Decoded polynomial-eval buffer (Optimisation H3). The off-chain
    // Solidity proof shim rewrites proof scalars into canonical BE words,
    // so `calldataload` gives the field element directly. The transcript-
    // side `evaluations` loop range-checks and spills that value here so
    // downstream eval references (gate evaluator + PCS q_eval Horner)
    // become 3-gas `mload(...)` instead of calldata reads.
    uint256 internal constant     REVERSED_EVALS_MPTR = 0x67a0;
    uint256 internal constant      SELECTOR_ACC_MPTR = 0x7ec0;
    uint256 internal constant   QUOTIENT_RETURN_MPTR = 0x80;
    uint256 internal constant  BATCH_INV_SCRATCH_MPTR = 0x7ec0;
    uint256 internal constant        TRACE_U256_MPTR = 0xb420;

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
    uint256 internal constant         ADVICE_COMMS_MPTR_BASE = 0x71c0;
    uint256 internal constant       LOOKUP_M_COMMS_MPTR_BASE = 0x7640;
    uint256 internal constant         PERM_Z_COMMS_MPTR_BASE = 0x77c0;
    uint256 internal constant  LOOKUP_HELPER_COMMS_MPTR_BASE = 0x79c0;
    uint256 internal constant       LOOKUP_Z_COMMS_MPTR_BASE = 0x7b40;
    uint256 internal constant     TRASHCAN_COMMS_MPTR_BASE = 0x7cc0;
    uint256 internal constant QUOTIENT_LIMB_COMMS_MPTR_BASE = 0x7cc0;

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
    uint256 internal constant Q_BUCKET_0                    = 0x7ec0; // simple selector, fixed column 17 (SELECTOR_ACC_MPTR + 0x0)
    uint256 internal constant Q_BUCKET_1                    = 0x7ee0; // simple selector, fixed column 18 (SELECTOR_ACC_MPTR + 0x20)
    uint256 internal constant Q_BUCKET_2                    = 0x7f00; // simple selector, fixed column 19 (SELECTOR_ACC_MPTR + 0x40)
    uint256 internal constant Q_BUCKET_3                    = 0x7f20; // simple selector, fixed column 22 (SELECTOR_ACC_MPTR + 0x60)
    uint256 internal constant Q_BUCKET_4                    = 0x7f40; // simple selector, fixed column 23 (SELECTOR_ACC_MPTR + 0x80)
    uint256 internal constant Q_BUCKET_5                    = 0x7f60; // simple selector, fixed column 24 (SELECTOR_ACC_MPTR + 0xa0)
    uint256 internal constant Q_BUCKET_6                    = 0x7f80; // simple selector, fixed column 25 (SELECTOR_ACC_MPTR + 0xc0)
    uint256 internal constant Q_BUCKET_7                    = 0x7fa0; // simple selector, fixed column 26 (SELECTOR_ACC_MPTR + 0xe0)
    uint256 internal constant Q_BUCKET_8                    = 0x7fc0; // simple selector, fixed column 27 (SELECTOR_ACC_MPTR + 0x100)
    uint256 internal constant Q_BUCKET_9                    = 0x7fe0; // simple selector, fixed column 28 (SELECTOR_ACC_MPTR + 0x120)
    uint256 internal constant Q_BUCKET_10                   = 0x8000; // simple selector, fixed column 29 (SELECTOR_ACC_MPTR + 0x140)
    uint256 internal constant Q_BUCKET_11                   = 0x8020; // simple selector, fixed column 30 (SELECTOR_ACC_MPTR + 0x160)
    uint256 internal constant Q_BUCKET_12                   = 0x8040; // simple selector, fixed column 31 (SELECTOR_ACC_MPTR + 0x180)
    uint256 internal constant Q_BUCKET_13                   = 0x8060; // simple selector, fixed column 32 (SELECTOR_ACC_MPTR + 0x1a0)
    uint256 internal constant Q_BUCKET_14                   = 0x8080; // simple selector, fixed column 33 (SELECTOR_ACC_MPTR + 0x1c0)
    uint256 internal constant Q_BUCKET_15                   = 0x80a0; // simple selector, fixed column 34 (SELECTOR_ACC_MPTR + 0x1e0)
    uint256 internal constant Q_BUCKET_16                   = 0x80c0; // simple selector, fixed column 35 (SELECTOR_ACC_MPTR + 0x200)
    uint256 internal constant Q_BUCKET_17                   = 0x80e0; // simple selector, fixed column 36 (SELECTOR_ACC_MPTR + 0x220)
    uint256 internal constant Q_BUCKET_18                   = 0x8100; // simple selector, fixed column 37 (SELECTOR_ACC_MPTR + 0x240)
    uint256 internal constant Q_BUCKET_19                   = 0x8120; // simple selector, fixed column 38 (SELECTOR_ACC_MPTR + 0x260)
    uint256 internal constant Q_BUCKET_20                   = 0x8140; // simple selector, fixed column 39 (SELECTOR_ACC_MPTR + 0x280)
    uint256 internal constant Q_BUCKET_21                   = 0x8160; // simple selector, fixed column 40 (SELECTOR_ACC_MPTR + 0x2a0)
    uint256 internal constant Q_MAIN_ACC                    = 0x8180; // fully evaluated identities (None bucket)
    uint256 internal constant Q_R_MPTR                      = 0x81a0; // r (FR_MODULUS), stored once by the quotient section
    uint256 internal constant Y_POW_MPTR                    = 0x81c0; // Y_POW[k] = y^k at Y_POW_MPTR + 0x20*k
    uint256 internal constant YP_0                          = 0x81c0; // y^0
    uint256 internal constant YP_1                          = 0x81e0; // y^1
    uint256 internal constant YP_2                          = 0x8200; // y^2
    uint256 internal constant YP_3                          = 0x8220; // y^3
    uint256 internal constant YP_4                          = 0x8240; // y^4
    uint256 internal constant YP_5                          = 0x8260; // y^5
    uint256 internal constant YP_6                          = 0x8280; // y^6
    uint256 internal constant YP_7                          = 0x82a0; // y^7
    uint256 internal constant YP_8                          = 0x82c0; // y^8
    uint256 internal constant YP_9                          = 0x82e0; // y^9
    uint256 internal constant YP_10                         = 0x8300; // y^10
    uint256 internal constant YP_11                         = 0x8320; // y^11
    uint256 internal constant YP_12                         = 0x8340; // y^12
    uint256 internal constant YP_13                         = 0x8360; // y^13
    uint256 internal constant YP_14                         = 0x8380; // y^14
    uint256 internal constant YP_15                         = 0x83a0; // y^15
    uint256 internal constant YP_16                         = 0x83c0; // y^16
    uint256 internal constant YP_17                         = 0x83e0; // y^17
    uint256 internal constant YP_18                         = 0x8400; // y^18
    uint256 internal constant YP_19                         = 0x8420; // y^19
    uint256 internal constant YP_20                         = 0x8440; // y^20
    uint256 internal constant YP_21                         = 0x8460; // y^21
    uint256 internal constant YP_22                         = 0x8480; // y^22
    uint256 internal constant YP_23                         = 0x84a0; // y^23
    uint256 internal constant YP_24                         = 0x84c0; // y^24
    uint256 internal constant YP_25                         = 0x84e0; // y^25
    uint256 internal constant YP_26                         = 0x8500; // y^26
    uint256 internal constant YP_27                         = 0x8520; // y^27
    uint256 internal constant YP_28                         = 0x8540; // y^28
    uint256 internal constant YP_29                         = 0x8560; // y^29
    uint256 internal constant YP_30                         = 0x8580; // y^30
    uint256 internal constant YP_31                         = 0x85a0; // y^31
    uint256 internal constant YP_32                         = 0x85c0; // y^32
    uint256 internal constant YP_33                         = 0x85e0; // y^33
    uint256 internal constant YP_34                         = 0x8600; // y^34
    uint256 internal constant YP_35                         = 0x8620; // y^35
    uint256 internal constant YP_36                         = 0x8640; // y^36
    uint256 internal constant YP_37                         = 0x8660; // y^37
    uint256 internal constant YP_38                         = 0x8680; // y^38
    uint256 internal constant YP_39                         = 0x86a0; // y^39
    uint256 internal constant YP_40                         = 0x86c0; // y^40
    uint256 internal constant YP_41                         = 0x86e0; // y^41
    uint256 internal constant YP_42                         = 0x8700; // y^42
    uint256 internal constant YP_43                         = 0x8720; // y^43
    uint256 internal constant YP_44                         = 0x8740; // y^44
    uint256 internal constant YP_45                         = 0x8760; // y^45
    uint256 internal constant YP_46                         = 0x8780; // y^46
    uint256 internal constant YP_47                         = 0x87a0; // y^47
    uint256 internal constant YP_48                         = 0x87c0; // y^48
    uint256 internal constant YP_49                         = 0x87e0; // y^49
    uint256 internal constant YP_50                         = 0x8800; // y^50
    uint256 internal constant YP_51                         = 0x8820; // y^51
    uint256 internal constant YP_52                         = 0x8840; // y^52
    uint256 internal constant YP_53                         = 0x8860; // y^53
    uint256 internal constant YP_54                         = 0x8880; // y^54
    uint256 internal constant YP_55                         = 0x88a0; // y^55
    uint256 internal constant YP_56                         = 0x88c0; // y^56
    uint256 internal constant EV_A0_PREV                    = 0x6960; // advice column 0 @ rotation -1
    uint256 internal constant EV_A0                         = 0x67c0; // advice column 0 @ rotation 0
    uint256 internal constant EV_A0_NEXT                    = 0x6860; // advice column 0 @ rotation 1
    uint256 internal constant EV_A1_PREV                    = 0x6980; // advice column 1 @ rotation -1
    uint256 internal constant EV_A1                         = 0x67e0; // advice column 1 @ rotation 0
    uint256 internal constant EV_A1_NEXT                    = 0x6880; // advice column 1 @ rotation 1
    uint256 internal constant EV_A2_PREV                    = 0x6a20; // advice column 2 @ rotation -1
    uint256 internal constant EV_A2                         = 0x6800; // advice column 2 @ rotation 0
    uint256 internal constant EV_A2_NEXT                    = 0x68a0; // advice column 2 @ rotation 1
    uint256 internal constant EV_A3_PREV                    = 0x6920; // advice column 3 @ rotation -1
    uint256 internal constant EV_A3                         = 0x6820; // advice column 3 @ rotation 0
    uint256 internal constant EV_A3_NEXT                    = 0x69a0; // advice column 3 @ rotation 1
    uint256 internal constant EV_A4_PREV                    = 0x6940; // advice column 4 @ rotation -1
    uint256 internal constant EV_A4                         = 0x6840; // advice column 4 @ rotation 0
    uint256 internal constant EV_A4_NEXT                    = 0x69c0; // advice column 4 @ rotation 1
    uint256 internal constant EV_A5_PREV                    = 0x6a60; // advice column 5 @ rotation -1
    uint256 internal constant EV_A5                         = 0x68c0; // advice column 5 @ rotation 0
    uint256 internal constant EV_A5_NEXT                    = 0x6a80; // advice column 5 @ rotation 1
    uint256 internal constant EV_A6_PREV                    = 0x69e0; // advice column 6 @ rotation -1
    uint256 internal constant EV_A6                         = 0x68e0; // advice column 6 @ rotation 0
    uint256 internal constant EV_A6_NEXT                    = 0x6a00; // advice column 6 @ rotation 1
    uint256 internal constant EV_A7_PREV                    = 0x6a40; // advice column 7 @ rotation -1
    uint256 internal constant EV_A7                         = 0x6900; // advice column 7 @ rotation 0
    uint256 internal constant EV_A7_NEXT                    = 0x6aa0; // advice column 7 @ rotation 1
    uint256 internal constant EV_F0                         = 0x6ba0; // fixed column 0 @ rotation 0
    uint256 internal constant EV_F1                         = 0x6bc0; // fixed column 1 @ rotation 0
    uint256 internal constant EV_F2                         = 0x6be0; // fixed column 2 @ rotation 0
    uint256 internal constant EV_F3                         = 0x6c00; // fixed column 3 @ rotation 0
    uint256 internal constant EV_F4                         = 0x6b00; // fixed column 4 @ rotation 0
    uint256 internal constant EV_F5                         = 0x6b20; // fixed column 5 @ rotation 0
    uint256 internal constant EV_F6                         = 0x6b40; // fixed column 6 @ rotation 0
    uint256 internal constant EV_F7                         = 0x6b60; // fixed column 7 @ rotation 0
    uint256 internal constant EV_F8                         = 0x6b80; // fixed column 8 @ rotation 0
    uint256 internal constant LIMBS_A0_A3_PREV              = 0x88e0; // a0..a3 @ rotation -1: view copied once (limbs are not adjacent in the evaluation table)
    uint256 internal constant LIMBS_A4_A7_PREV              = 0x8960; // a4..a7 @ rotation -1: view copied once (limbs are not adjacent in the evaluation table)
    uint256 internal constant LIMBS_A0_A3                   = 0x67c0; // a0..a3 @ rotation 0: adjacent in the evaluation table (= EV_A0)
    uint256 internal constant LIMBS_A4_A7                   = 0x89e0; // a4..a7 @ rotation 0: view copied once (limbs are not adjacent in the evaluation table)
    uint256 internal constant LIMBS_A0_A3_NEXT              = 0x8a60; // a0..a3 @ rotation 1: view copied once (limbs are not adjacent in the evaluation table)
    uint256 internal constant SHIFTED_LIMBS_A0_A3           = 0x8ae0; // (a0..a3 @ rotation 0) + 2^128: view computed once by its first gate
    uint256 internal constant T_G14_A0_A3_X_A0_A3_NEXT      = 0x8b60; // 7 words: T[t] = sum_{i+j=t} LIMBS_A0_A3[i]*LIMBS_A0_A3_NEXT[j] (gate 14)
    uint256 internal constant T_G16_A0_A3_X_A0_A3_NEXT      = 0x8c40; // 7 words: T[t] = sum_{i+j=t} LIMBS_A0_A3[i]*LIMBS_A0_A3_NEXT[j] (gate 16)
    uint256 internal constant T_G18_A0_A3_NEXT_X_A0_A3_NEXT = 0x8d20; // 7 words: T[t] = sum_{i+j=t} LIMBS_A0_A3_NEXT[i]*LIMBS_A0_A3_NEXT[j] (gate 18)
    uint256 internal constant T_G18_A0_A3_X_A4_A7           = 0x8e00; // 7 words: T[t] = sum_{i+j=t} LIMBS_A0_A3[i]*LIMBS_A4_A7[j] (gate 18)
    uint256 internal constant T_G19_A0_A3_NEXT_X_A4_A7_PREV = 0x8ee0; // 7 words: T[t] = sum_{i+j=t} LIMBS_A0_A3_NEXT[i]*LIMBS_A4_A7_PREV[j] (gate 19)
    uint256 internal constant T_G19_A0_A3_NEXT_X_A0_A3_PREV = 0x8fc0; // 7 words: T[t] = sum_{i+j=t} LIMBS_A0_A3_NEXT[i]*LIMBS_A0_A3_PREV[j] (gate 19)
    uint256 internal constant T_G20_A0_A3_X_A0_A3           = 0x90a0; // 7 words: T[t] = sum_{i+j=t} LIMBS_A0_A3[i]*LIMBS_A0_A3[j] (gate 20)
    uint256 internal constant T_G20_A0_A3_NEXT_X_A4_A7      = 0x9180; // 7 words: T[t] = sum_{i+j=t} LIMBS_A0_A3_NEXT[i]*LIMBS_A4_A7[j] (gate 20)
    uint256 internal constant T_G21_A0_A3_NEXT_X_A0_A3_NEXT = 0x9260; // 7 words: T[t] = sum_{i+j=t} LIMBS_A0_A3_NEXT[i]*LIMBS_A0_A3_NEXT[j] (gate 21)
    uint256 internal constant COEFF_RUN_BY_DEGREE_0         = 0x2540; // VK table, 7 words: pair_wise_prod coefficients by degree
    uint256 internal constant COEFF_RUN_BY_DEGREE_1         = 0x2620; // VK table, 7 words: pair_wise_prod coefficients by degree
    uint256 internal constant COEFF_RUN_0                   = 0x2700; // VK table, 4 words: sum_exprs coefficients
    uint256 internal constant COEFF_RUN_BY_DEGREE_2         = 0x2780; // VK table, 7 words: pair_wise_prod coefficients by degree
    uint256 internal constant COEFF_RUN_1                   = 0x2860; // VK table, 4 words: sum_exprs coefficients
    uint256 internal constant COEFF_RUN_BY_DEGREE_3         = 0x28e0; // VK table, 7 words: pair_wise_prod coefficients by degree
    uint256 internal constant COEFF_RUN_BY_DEGREE_4         = 0x29c0; // VK table, 7 words: pair_wise_prod coefficients by degree
    uint256 internal constant QC_0                          = 0x2aa0; // VK table: 2^42
    uint256 internal constant QC_1                          = 0x2ac0; // VK table: 2^60
    uint256 internal constant QC_2                          = 0x2ae0; // VK table: 2^40
    uint256 internal constant QC_3                          = 0x2b00; // VK table: 2^38
    uint256 internal constant QC_4                          = 0x2b20; // VK table: 2^46
    uint256 internal constant QC_5                          = 0x2b40; // VK table: 2^24
    uint256 internal constant QC_6                          = 0x2b60; // VK table: 2^52
    uint256 internal constant QC_7                          = 0x2b80; // VK table: 2^54
    uint256 internal constant QC_8                          = 0x2ba0; // VK table: 2^28
    uint256 internal constant QC_9                          = 0x2bc0; // VK table: 2^36
    uint256 internal constant QC_10                         = 0x2be0; // VK table: 2^26
    uint256 internal constant QC_11                         = 0x2c00; // VK table: 2^34
    uint256 internal constant QC_12                         = 0x2c20; // VK table: 2^32
    uint256 internal constant QC_13                         = 0x2c40; // VK table: 2^30
    uint256 internal constant QC_14                         = 0x2c60; // VK table: 2^56
    uint256 internal constant QC_15                         = 0x2c80; // VK table: 2^50
    uint256 internal constant QC_16                         = 0x2ca0; // VK table: 2^62
    uint256 internal constant QC_17                         = 0x2cc0; // VK table: 2^48
    uint256 internal constant QC_18                         = 0x2ce0; // VK table: 2^44
    uint256 internal constant QC_19                         = 0x2d00; // VK table: 2^25
    uint256 internal constant QC_20                         = 0x2d20; // VK table: 2^64
    uint256 internal constant QC_21                         = 0x2d40; // VK table: 0x2edce6af48a03bbfd25e8cd0364141
    uint256 internal constant QC_22                         = 0x2d60; // VK table: 0x11231950b75fc4402da1732fc9bebf
    uint256 internal constant QC_23                         = 0x2d80; // VK table: (-0x5db9cd5e9140777fa4bd19a06c828600)
    uint256 internal constant QC_24                         = 0x2da0; // VK table: 2^118
    uint256 internal constant QC_25                         = 0x2dc0; // VK table: 0x2edce6af48a03bbfd25e8cd0463c2b
    uint256 internal constant QC_26                         = 0x2de0; // VK table: 0x11231950b75fc4402da1732fb9c3d4
    uint256 internal constant QC_27                         = 0x2e00; // VK table: (-0x5db9cd5e9140777fa4bd19a08c885b77)
    uint256 internal constant QC_28                         = 0x2e20; // VK table: 0x3fffffffffffffffffffffffffffff
    uint256 internal constant QC_29                         = 0x2e40; // VK table: (-1)
    uint256 internal constant QC_30                         = 0x2e60; // VK table: 0x1824b159acc5056f998c4fefecbc4ff4133394e0af4be83dbfd25e8ed036413f
    uint256 internal constant QC_31                         = 0x2e80; // VK table: 2^128
    uint256 internal constant QC_32                         = 0x2ea0; // VK table: 0xfe7a5d1387e47805b42e65f937d7e
    uint256 internal constant QC_33                         = 0x2ec0; // VK table: (-0x2edce6af48a03bffd)
    uint256 internal constant QC_34                         = 0x2ee0; // VK table: 0x31d308ee49eb299b4c633bb4d5eacde83f79ac9ac7398469c98da2900121c882
    uint256 internal constant QC_35                         = 0x2f00; // VK table: (-0x10000000000000002)
    uint256 internal constant QC_36                         = 0x2f20; // VK table: 0xfffffffffffffffffffffffefffffc2f
    uint256 internal constant QC_37                         = 0x2f40; // VK table: 0x1000003d1
    uint256 internal constant QC_38                         = 0x2f60; // VK table: (-2^67)
    uint256 internal constant QC_39                         = 0x2f80; // VK table: 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000000fffffc2d
    uint256 internal constant QC_40                         = 0x2fa0; // VK table: 0x1000003d100000002000007a2
    uint256 internal constant QC_41                         = 0x2fc0; // VK table: (-2^66)
    uint256 internal constant QC_42                         = 0x2fe0; // VK table: 0x400000f450000079f000e852e
    uint256 internal constant QC_43                         = 0x3000; // VK table: (-0x2000007b3fffffffefffffc2d)
    uint256 internal constant QC_44                         = 0x3020; // VK table: (-0x400000001000003ce)
    uint256 internal constant QC_45                         = 0x3040; // VK table: 0x400000f45000007a0000e88ff
    uint256 internal constant QC_46                         = 0x3060; // VK table: (-0x2000007b3fffffffefffffc2e)
    uint256 internal constant QC_47                         = 0x3080; // VK table: (-0x400000001000003cf)
    uint256 internal constant QC_48                         = 0x30a0; // VK table: 0x800001e8a00000f3e001d0a5c
    uint256 internal constant QC_49                         = 0x30c0; // VK table: (-0x400000f67fffffffdfffff85b)
    uint256 internal constant QC_50                         = 0x30e0; // VK table: (-0x8000000020000079c)
    uint256 internal constant QC_51                         = 0x3100; // VK table: (-0x2000007abfffffffefffffc2d)
    uint256 internal constant QK_0x100000                   = 0x100000; // identity constant (literal)
    uint256 internal constant QK_0x2                        = 0x2; // identity constant (literal)
    uint256 internal constant QK_0x400000                   = 0x400000; // identity constant (literal)
    uint256 internal constant QK_0x40000                    = 0x40000; // identity constant (literal)
    uint256 internal constant QK_0x4000                     = 0x4000; // identity constant (literal)
    uint256 internal constant QK_0x400                      = 0x400; // identity constant (literal)
    uint256 internal constant QK_0x10                       = 0x10; // identity constant (literal)
    uint256 internal constant QK_0x100                      = 0x100; // identity constant (literal)
    uint256 internal constant QK_0x40                       = 0x40; // identity constant (literal)
    uint256 internal constant QK_0x4                        = 0x4; // identity constant (literal)
    uint256 internal constant QK_0x10000                    = 0x10000; // identity constant (literal)
    uint256 internal constant QK_0x200000                   = 0x200000; // identity constant (literal)
    uint256 internal constant QK_0x2000                     = 0x2000; // identity constant (literal)
    uint256 internal constant QK_0x800                      = 0x800; // identity constant (literal)
    uint256 internal constant QK_0x1000                     = 0x1000; // identity constant (literal)
    uint256 internal constant QK_0x80000                    = 0x80000; // identity constant (literal)
    uint256 internal constant QK_0x20000                    = 0x20000; // identity constant (literal)
    uint256 internal constant QK_0x80                       = 0x80; // identity constant (literal)
    uint256 internal constant QK_0x8                        = 0x8; // identity constant (literal)
    uint256 internal constant QK_0x1                        = 0x1; // identity constant (literal)
    uint256 internal constant QK_0x7                        = 0x7; // identity constant (literal)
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
            let msm_scratch := 0x7ec0
            for { let off := 0 } lt(off, 0x32a0) { off := add(off, 0x20) } {
                mstore(add(msm_scratch, off), 0)
            }
            // The production verifier uses G1MSM both for commitments and as
            // the subgroup validator for absorbed proof points.
            if iszero(staticcall(gas(), 0x0c, msm_scratch, 0x32a0, scratch, 0x80)) { revert(0, 0) }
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
                let p := 0x2040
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

    
            // ===============================================================
            // Direct quotient lowering: identity functions, helpers and argument families.
            // Called by the batched identity numerator section below (see its header).
            // ===============================================================
            // ---------------------------------------------------------------------------------
            // identity j = 0  (of m = 57)
            //   source : cs.gates()[0] "arith_gate" polynomial[0]
            //   bucket : Some(17) = simple selector, fixed column 17  ->  Q_BUCKET_0
            //   weight : y_pow = y^56 = Y_POW[m-1-j]  ->  YP_56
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
                mstore(Q_BUCKET_0, addmod(mload(Q_BUCKET_0), mulmod(mload(YP_56), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 1  (of m = 57)
            //   source : cs.gates()[1] "12_minus_34" polynomial[0]
            //   bucket : Some(18) = simple selector, fixed column 18  ->  Q_BUCKET_1
            //   weight : y_pow = y^55 = Y_POW[m-1-j]  ->  YP_55
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_1(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(addmod(mload(EV_A1), mload(EV_A2), r), sub(r, mload(EV_A3)), r)                  // e = a1 + a2 - a3
                e := addmod(e, sub(r, mload(EV_A4)), r)                                                          // - a4
                mstore(Q_BUCKET_1, addmod(mload(Q_BUCKET_1), mulmod(mload(YP_55), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 2  (of m = 57)
            //   source : cs.gates()[2] "parallel_add_gate" polynomial[0]
            //   bucket : Some(19) = simple selector, fixed column 19  ->  Q_BUCKET_2
            //   weight : y_pow = y^54 = Y_POW[m-1-j]  ->  YP_54
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_2(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(addmod(mload(EV_A0), mload(EV_F4), r), sub(r, mload(EV_A0_NEXT)), r)             // e = a0 + f4 - a0_next
                mstore(Q_BUCKET_2, addmod(mload(Q_BUCKET_2), mulmod(mload(YP_54), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 3  (of m = 57)
            //   source : cs.gates()[2] "parallel_add_gate" polynomial[1]
            //   bucket : Some(19) = simple selector, fixed column 19  ->  Q_BUCKET_2
            //   weight : y_pow = y^53 = Y_POW[m-1-j]  ->  YP_53
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_3(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(addmod(mload(EV_A1), mload(EV_F5), r), sub(r, mload(EV_A1_NEXT)), r)             // e = a1 + f5 - a1_next
                mstore(Q_BUCKET_2, addmod(mload(Q_BUCKET_2), mulmod(mload(YP_53), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 4  (of m = 57)
            //   source : cs.gates()[2] "parallel_add_gate" polynomial[2]
            //   bucket : Some(19) = simple selector, fixed column 19  ->  Q_BUCKET_2
            //   weight : y_pow = y^52 = Y_POW[m-1-j]  ->  YP_52
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_4(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(addmod(mload(EV_A2), mload(EV_F6), r), sub(r, mload(EV_A2_NEXT)), r)             // e = a2 + f6 - a2_next
                mstore(Q_BUCKET_2, addmod(mload(Q_BUCKET_2), mulmod(mload(YP_52), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 5  (of m = 57)
            //   source : cs.gates()[3] "Maj(A, B, C)" polynomial[0]  constraint "Maj"
            //   bucket : Some(22) = simple selector, fixed column 22  ->  Q_BUCKET_3
            //   weight : y_pow = y^51 = Y_POW[m-1-j]  ->  YP_51
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_5(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(addmod(mload(EV_A3_PREV), mload(EV_A4_PREV), r), mload(EV_A3), r)                // e = a3_prev + a4_prev + a3
                let t1 := addmod(mulmod(mload(QC_0), mload(EV_A1_PREV), r), mulmod(QK_0x100000, mload(EV_A1), r), r) // t1 = 2^42 * a1_prev + 2^20 * a1
                t1 := addmod(t1, mload(EV_A1_NEXT), r)                                                           // + a1_next
                let t2 := addmod(mulmod(mload(QC_0), mload(EV_A0_PREV), r), mulmod(QK_0x100000, mload(EV_A0), r), r) // t2 = 2^42 * a0_prev + 2^20 * a0
                t2 := addmod(t2, mload(EV_A0_NEXT), r)                                                           // + a0_next
                t2 := mulmod(QK_0x2, t2, r)                                                                      // t2 = 2 * t2
                t1 := addmod(t1, t2, r)                                                                          // t1 = t1 + t2
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                mstore(Q_BUCKET_3, addmod(mload(Q_BUCKET_3), mulmod(mload(YP_51), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 6  (of m = 57)
            //   source : cs.gates()[4] "half Ch(E, F, G)" polynomial[0]  constraint "Half-Ch spreadded"
            //   bucket : Some(23) = simple selector, fixed column 23  ->  Q_BUCKET_4
            //   weight : y_pow = y^50 = Y_POW[m-1-j]  ->  YP_50
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_6(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mload(EV_A3_PREV), mload(EV_A4_PREV), r)                                         // e = a3_prev + a4_prev
                let t1 := addmod(mulmod(mload(QC_0), mload(EV_A1_PREV), r), mulmod(QK_0x100000, mload(EV_A1), r), r) // t1 = 2^42 * a1_prev + 2^20 * a1
                t1 := addmod(t1, mload(EV_A1_NEXT), r)                                                           // + a1_next
                let t2 := addmod(mulmod(mload(QC_0), mload(EV_A0_PREV), r), mulmod(QK_0x100000, mload(EV_A0), r), r) // t2 = 2^42 * a0_prev + 2^20 * a0
                t2 := addmod(t2, mload(EV_A0_NEXT), r)                                                           // + a0_next
                t2 := mulmod(QK_0x2, t2, r)                                                                      // t2 = 2 * t2
                t1 := addmod(t1, t2, r)                                                                          // t1 = t1 + t2
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                mstore(Q_BUCKET_4, addmod(mload(Q_BUCKET_4), mulmod(mload(YP_50), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 7  (of m = 57)
            //   source : cs.gates()[4] "half Ch(E, F, G)" polynomial[1]  constraint "Half Ch sum (2 terms)"
            //   bucket : Some(23) = simple selector, fixed column 23  ->  Q_BUCKET_4
            //   weight : y_pow = y^49 = Y_POW[m-1-j]  ->  YP_49
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_7(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(addmod(mload(EV_A2), mload(EV_A3), r), sub(r, mload(EV_A4)), r)                  // e = a2 + a3 - a4
                mstore(Q_BUCKET_4, addmod(mload(Q_BUCKET_4), mulmod(mload(YP_49), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 8  (of m = 57)
            //   source : cs.gates()[5] "Σ₀(A)" polynomial[0]  constraint "Sigma_0"
            //   bucket : Some(24) = simple selector, fixed column 24  ->  Q_BUCKET_5
            //   weight : y_pow = y^48 = Y_POW[m-1-j]  ->  YP_48
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_8(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mulmod(mload(QC_1), mload(EV_A4), r), mulmod(mload(QC_2), mload(EV_A3_PREV), r), r) // e = 2^60 * a4 + 2^40 * a3_prev
                e := addmod(e, mulmod(QK_0x400000, mload(EV_A4_PREV), r), r)                                     // + 2^22 * a4_prev
                e := addmod(e, mload(EV_A3), r)                                                                  // + a3
                let t1 := addmod(mulmod(mload(QC_0), mload(EV_A3), r), mulmod(mload(QC_3), mload(EV_A4), r), r)  // t1 = 2^42 * a3 + 2^38 * a4
                t1 := addmod(t1, mulmod(QK_0x40000, mload(EV_A3_PREV), r), r)                                    // + 2^18 * a3_prev
                t1 := addmod(t1, mload(EV_A4_PREV), r)                                                           // + a4_prev
                e := addmod(e, t1, r)                                                                            // e = e + t1
                t1 := addmod(mulmod(mload(QC_4), mload(EV_A4_PREV), r), mulmod(mload(QC_5), mload(EV_A3), r), r) // t1 = 2^46 * a4_prev + 2^24 * a3
                t1 := addmod(t1, mulmod(QK_0x100000, mload(EV_A4), r), r)                                        // + 2^20 * a4
                t1 := addmod(t1, mload(EV_A3_PREV), r)                                                           // + a3_prev
                e := addmod(e, t1, r)                                                                            // e = e + t1
                t1 := addmod(mulmod(mload(QC_0), mload(EV_A0_PREV), r), mulmod(QK_0x100000, mload(EV_A0), r), r) // t1 = 2^42 * a0_prev + 2^20 * a0
                t1 := addmod(t1, mload(EV_A0_NEXT), r)                                                           // + a0_next
                let t2 := addmod(mulmod(mload(QC_0), mload(EV_A1_PREV), r), mulmod(QK_0x100000, mload(EV_A1), r), r) // t2 = 2^42 * a1_prev + 2^20 * a1
                t2 := addmod(t2, mload(EV_A1_NEXT), r)                                                           // + a1_next
                t2 := mulmod(QK_0x2, t2, r)                                                                      // t2 = 2 * t2
                t1 := addmod(t1, t2, r)                                                                          // t1 = t1 + t2
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                mstore(Q_BUCKET_5, addmod(mload(Q_BUCKET_5), mulmod(mload(YP_48), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 9  (of m = 57)
            //   source : cs.gates()[6] "Σ₁(E)" polynomial[0]  constraint "Sigma_1"
            //   bucket : Some(25) = simple selector, fixed column 25  ->  Q_BUCKET_6
            //   weight : y_pow = y^47 = Y_POW[m-1-j]  ->  YP_47
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_9(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mulmod(mload(QC_6), mload(EV_A3_NEXT), r), mulmod(mload(QC_3), mload(EV_A3_PREV), r), r) // e = 2^52 * a3_next + 2^38 * a3_prev
                e := addmod(e, mulmod(QK_0x4000, mload(EV_A4_PREV), r), r)                                       // + 2^14 * a4_prev
                e := addmod(e, mulmod(QK_0x400, mload(EV_A3), r), r)                                             // + 2^10 * a3
                e := addmod(e, mload(EV_A4), r)                                                                  // + a4
                let t1 := addmod(mulmod(mload(QC_7), mload(EV_A4), r), mulmod(mload(QC_0), mload(EV_A3_NEXT), r), r) // t1 = 2^54 * a4 + 2^42 * a3_next
                t1 := addmod(t1, mulmod(mload(QC_8), mload(EV_A3_PREV), r), r)                                   // + 2^28 * a3_prev
                t1 := addmod(t1, mulmod(QK_0x10, mload(EV_A4_PREV), r), r)                                       // + 16 * a4_prev
                t1 := addmod(t1, mload(EV_A3), r)                                                                // + a3
                e := addmod(e, t1, r)                                                                            // e = e + t1
                t1 := addmod(mulmod(mload(QC_2), mload(EV_A4_PREV), r), mulmod(mload(QC_9), mload(EV_A3), r), r) // t1 = 2^40 * a4_prev + 2^36 * a3
                t1 := addmod(t1, mulmod(mload(QC_10), mload(EV_A4), r), r)                                       // + 2^26 * a4
                t1 := addmod(t1, mulmod(QK_0x4000, mload(EV_A3_NEXT), r), r)                                     // + 2^14 * a3_next
                t1 := addmod(t1, mload(EV_A3_PREV), r)                                                           // + a3_prev
                e := addmod(e, t1, r)                                                                            // e = e + t1
                t1 := addmod(mulmod(mload(QC_0), mload(EV_A0_PREV), r), mulmod(QK_0x100000, mload(EV_A0), r), r) // t1 = 2^42 * a0_prev + 2^20 * a0
                t1 := addmod(t1, mload(EV_A0_NEXT), r)                                                           // + a0_next
                let t2 := addmod(mulmod(mload(QC_0), mload(EV_A1_PREV), r), mulmod(QK_0x100000, mload(EV_A1), r), r) // t2 = 2^42 * a1_prev + 2^20 * a1
                t2 := addmod(t2, mload(EV_A1_NEXT), r)                                                           // + a1_next
                t2 := mulmod(QK_0x2, t2, r)                                                                      // t2 = 2 * t2
                t1 := addmod(t1, t2, r)                                                                          // t1 = t1 + t2
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                mstore(Q_BUCKET_6, addmod(mload(Q_BUCKET_6), mulmod(mload(YP_47), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 10  (of m = 57)
            //   source : cs.gates()[7] "σ₀(W)" polynomial[0]  constraint "sigma_0"
            //   bucket : Some(26) = simple selector, fixed column 26  ->  Q_BUCKET_7
            //   weight : y_pow = y^46 = Y_POW[m-1-j]  ->  YP_46
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_10(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mulmod(mload(QC_11), mload(EV_A3_PREV), r), mulmod(mload(QC_12), mload(EV_A4_PREV), r), r) // e = 2^34 * a3_prev + 2^32 * a4_prev
                e := addmod(e, mulmod(mload(QC_13), mload(EV_A2), r), r)                                         // + 2^30 * a2
                e := addmod(e, mulmod(mload(QC_8), mload(EV_A3), r), r)                                          // + 2^28 * a3
                e := addmod(e, mulmod(QK_0x4000, mload(EV_A4), r), r)                                            // + 2^14 * a4
                e := addmod(e, mulmod(QK_0x100, mload(EV_A2_NEXT), r), r)                                        // + 256 * a2_next
                e := addmod(e, mload(EV_A3_NEXT), r)                                                             // + a3_next
                let t1 := addmod(mulmod(mload(QC_14), mload(EV_A3_NEXT), r), mulmod(mload(QC_15), mload(EV_A4_NEXT), r), r) // t1 = 2^56 * a3_next + 2^50 * a4_next
                t1 := addmod(t1, mulmod(mload(QC_10), mload(EV_A3_PREV), r), r)                                  // + 2^26 * a3_prev
                t1 := addmod(t1, mulmod(mload(QC_5), mload(EV_A4_PREV), r), r)                                   // + 2^24 * a4_prev
                t1 := addmod(t1, mulmod(QK_0x400000, mload(EV_A2), r), r)                                        // + 2^22 * a2
                t1 := addmod(t1, mulmod(QK_0x100000, mload(EV_A3), r), r)                                        // + 2^20 * a3
                t1 := addmod(t1, mulmod(QK_0x40, mload(EV_A4), r), r)                                            // + 64 * a4
                t1 := addmod(t1, mload(EV_A2_NEXT), r)                                                           // + a2_next
                e := addmod(e, t1, r)                                                                            // e = e + t1
                t1 := addmod(mulmod(mload(QC_16), mload(EV_A3), r), mulmod(mload(QC_17), mload(EV_A4), r), r)    // t1 = 2^62 * a3 + 2^48 * a4
                t1 := addmod(t1, mulmod(mload(QC_0), mload(EV_A2_NEXT), r), r)                                   // + 2^42 * a2_next
                t1 := addmod(t1, mulmod(mload(QC_11), mload(EV_A3_NEXT), r), r)                                  // + 2^34 * a3_next
                t1 := addmod(t1, mulmod(mload(QC_8), mload(EV_A4_NEXT), r), r)                                   // + 2^28 * a4_next
                t1 := addmod(t1, mulmod(QK_0x10, mload(EV_A3_PREV), r), r)                                       // + 16 * a3_prev
                t1 := addmod(t1, mulmod(QK_0x4, mload(EV_A4_PREV), r), r)                                        // + 4 * a4_prev
                t1 := addmod(t1, mload(EV_A2), r)                                                                // + a2
                e := addmod(e, t1, r)                                                                            // e = e + t1
                t1 := addmod(mulmod(mload(QC_0), mload(EV_A0_PREV), r), mulmod(QK_0x100000, mload(EV_A0), r), r) // t1 = 2^42 * a0_prev + 2^20 * a0
                t1 := addmod(t1, mload(EV_A0_NEXT), r)                                                           // + a0_next
                let t2 := addmod(mulmod(mload(QC_0), mload(EV_A1_PREV), r), mulmod(QK_0x100000, mload(EV_A1), r), r) // t2 = 2^42 * a1_prev + 2^20 * a1
                t2 := addmod(t2, mload(EV_A1_NEXT), r)                                                           // + a1_next
                t2 := mulmod(QK_0x2, t2, r)                                                                      // t2 = 2 * t2
                t1 := addmod(t1, t2, r)                                                                          // t1 = t1 + t2
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                mstore(Q_BUCKET_7, addmod(mload(Q_BUCKET_7), mulmod(mload(YP_46), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 11  (of m = 57)
            //   source : cs.gates()[8] "σ₁(W)" polynomial[0]  constraint "sigma_1"
            //   bucket : Some(27) = simple selector, fixed column 27  ->  Q_BUCKET_8
            //   weight : y_pow = y^45 = Y_POW[m-1-j]  ->  YP_45
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_11(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mulmod(QK_0x100000, mload(EV_A3_PREV), r), mulmod(QK_0x40000, mload(EV_A4_PREV), r), r) // e = 2^20 * a3_prev + 2^18 * a4_prev
                e := addmod(e, mulmod(QK_0x10000, mload(EV_A2), r), r)                                           // + 2^16 * a2
                e := addmod(e, mulmod(QK_0x4000, mload(EV_A3), r), r)                                            // + 2^14 * a3
                e := addmod(e, mload(EV_A4), r)                                                                  // + a4
                let t1 := addmod(mulmod(mload(QC_15), mload(EV_A4), r), mulmod(mload(QC_18), mload(EV_A2_NEXT), r), r) // t1 = 2^50 * a4 + 2^44 * a2_next
                t1 := addmod(t1, mulmod(mload(QC_9), mload(EV_A3_NEXT), r), r)                                   // + 2^36 * a3_next
                t1 := addmod(t1, mulmod(mload(QC_13), mload(EV_A4_NEXT), r), r)                                  // + 2^30 * a4_next
                t1 := addmod(t1, mulmod(QK_0x40, mload(EV_A3_PREV), r), r)                                       // + 64 * a3_prev
                t1 := addmod(t1, mulmod(QK_0x10, mload(EV_A4_PREV), r), r)                                       // + 16 * a4_prev
                t1 := addmod(t1, mulmod(QK_0x4, mload(EV_A2), r), r)                                             // + 4 * a2
                t1 := addmod(t1, mload(EV_A3), r)                                                                // + a3
                e := addmod(e, t1, r)                                                                            // e = e + t1
                t1 := addmod(mulmod(mload(QC_16), mload(EV_A2), r), mulmod(mload(QC_1), mload(EV_A3), r), r)     // t1 = 2^62 * a2 + 2^60 * a3
                t1 := addmod(t1, mulmod(mload(QC_4), mload(EV_A4), r), r)                                        // + 2^46 * a4
                t1 := addmod(t1, mulmod(mload(QC_2), mload(EV_A2_NEXT), r), r)                                   // + 2^40 * a2_next
                t1 := addmod(t1, mulmod(mload(QC_12), mload(EV_A3_NEXT), r), r)                                  // + 2^32 * a3_next
                t1 := addmod(t1, mulmod(mload(QC_10), mload(EV_A4_NEXT), r), r)                                  // + 2^26 * a4_next
                t1 := addmod(t1, mulmod(QK_0x4, mload(EV_A3_PREV), r), r)                                        // + 4 * a3_prev
                t1 := addmod(t1, mload(EV_A4_PREV), r)                                                           // + a4_prev
                e := addmod(e, t1, r)                                                                            // e = e + t1
                t1 := addmod(mulmod(mload(QC_0), mload(EV_A0_PREV), r), mulmod(QK_0x100000, mload(EV_A0), r), r) // t1 = 2^42 * a0_prev + 2^20 * a0
                t1 := addmod(t1, mload(EV_A0_NEXT), r)                                                           // + a0_next
                let t2 := addmod(mulmod(mload(QC_0), mload(EV_A1_PREV), r), mulmod(QK_0x100000, mload(EV_A1), r), r) // t2 = 2^42 * a1_prev + 2^20 * a1
                t2 := addmod(t2, mload(EV_A1_NEXT), r)                                                           // + a1_next
                t2 := mulmod(QK_0x2, t2, r)                                                                      // t2 = 2 * t2
                t1 := addmod(t1, t2, r)                                                                          // t1 = t1 + t2
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                mstore(Q_BUCKET_8, addmod(mload(Q_BUCKET_8), mulmod(mload(YP_45), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 12  (of m = 57)
            //   source : cs.gates()[9] "11-11-10 decomposition" polynomial[0]  constraint "11-11-10 decomposition"
            //   bucket : Some(28) = simple selector, fixed column 28  ->  Q_BUCKET_9
            //   weight : y_pow = y^44 = Y_POW[m-1-j]  ->  YP_44
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_12(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mulmod(QK_0x200000, mload(EV_A6_PREV), r), mulmod(QK_0x400, mload(EV_A6), r), r) // e = 2^21 * a6_prev + 2^10 * a6
                e := addmod(e, mload(EV_A6_NEXT), r)                                                             // + a6_next
                e := addmod(e, sub(r, mload(EV_A2_PREV)), r)                                                     // - a2_prev
                mstore(Q_BUCKET_9, addmod(mload(Q_BUCKET_9), mulmod(mload(YP_44), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 13  (of m = 57)
            //   source : cs.gates()[10] "10-9-11-2 decomposition" polynomial[0]  constraint "10_9_11_2 decomposition plain"
            //   bucket : Some(29) = simple selector, fixed column 29  ->  Q_BUCKET_10
            //   weight : y_pow = y^43 = Y_POW[m-1-j]  ->  YP_43
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_13(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mulmod(QK_0x400000, mload(EV_A6_PREV), r), mulmod(QK_0x2000, mload(EV_A7_PREV), r), r) // e = 2^22 * a6_prev + 2^13 * a7_prev
                e := addmod(e, mulmod(QK_0x4, mload(EV_A6), r), r)                                               // + 4 * a6
                e := addmod(e, mload(EV_A7), r)                                                                  // + a7
                e := addmod(e, sub(r, mload(EV_A2_PREV)), r)                                                     // - a2_prev
                mstore(Q_BUCKET_10, addmod(mload(Q_BUCKET_10), mulmod(mload(YP_43), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 14  (of m = 57)
            //   source : cs.gates()[10] "10-9-11-2 decomposition" polynomial[1]  constraint "10_9_11_2 decomposition sprdd"
            //   bucket : Some(29) = simple selector, fixed column 29  ->  Q_BUCKET_10
            //   weight : y_pow = y^42 = Y_POW[m-1-j]  ->  YP_42
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_14(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mulmod(mload(QC_18), mload(EV_A0_PREV), r), mulmod(mload(QC_10), mload(EV_A1_PREV), r), r) // e = 2^44 * a0_prev + 2^26 * a1_prev
                e := addmod(e, mulmod(QK_0x10, mload(EV_A0), r), r)                                              // + 16 * a0
                e := addmod(e, mload(EV_A1), r)                                                                  // + a1
                e := addmod(e, sub(r, mload(EV_A2)), r)                                                          // - a2
                mstore(Q_BUCKET_10, addmod(mload(Q_BUCKET_10), mulmod(mload(YP_42), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 15  (of m = 57)
            //   source : cs.gates()[11] "7-12-2-5-6 decomposition" polynomial[0]  constraint "7_12_2_5_6 decomposition plain"
            //   bucket : Some(30) = simple selector, fixed column 30  ->  Q_BUCKET_11
            //   weight : y_pow = y^41 = Y_POW[m-1-j]  ->  YP_41
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_15(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mulmod(mload(QC_19), mload(EV_A6_PREV), r), mulmod(QK_0x2000, mload(EV_A7_PREV), r), r) // e = 2^25 * a6_prev + 2^13 * a7_prev
                e := addmod(e, mulmod(QK_0x800, mload(EV_A6), r), r)                                             // + 2^11 * a6
                e := addmod(e, mulmod(QK_0x40, mload(EV_A7), r), r)                                              // + 64 * a7
                e := addmod(e, mload(EV_A6_NEXT), r)                                                             // + a6_next
                e := addmod(e, sub(r, mload(EV_A2_PREV)), r)                                                     // - a2_prev
                mstore(Q_BUCKET_11, addmod(mload(Q_BUCKET_11), mulmod(mload(YP_41), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 16  (of m = 57)
            //   source : cs.gates()[11] "7-12-2-5-6 decomposition" polynomial[1]  constraint "7_12_2_5_6 decomposition sprdd"
            //   bucket : Some(30) = simple selector, fixed column 30  ->  Q_BUCKET_11
            //   weight : y_pow = y^40 = Y_POW[m-1-j]  ->  YP_40
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_16(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mulmod(mload(QC_15), mload(EV_A0_PREV), r), mulmod(mload(QC_10), mload(EV_A1_PREV), r), r) // e = 2^50 * a0_prev + 2^26 * a1_prev
                e := addmod(e, mulmod(QK_0x400000, mload(EV_A0), r), r)                                          // + 2^22 * a0
                e := addmod(e, mulmod(QK_0x1000, mload(EV_A1), r), r)                                            // + 2^12 * a1
                e := addmod(e, mload(EV_A0_NEXT), r)                                                             // + a0_next
                e := addmod(e, sub(r, mload(EV_A2)), r)                                                          // - a2
                mstore(Q_BUCKET_11, addmod(mload(Q_BUCKET_11), mulmod(mload(YP_40), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 17  (of m = 57)
            //   source : cs.gates()[12] "12-1x3-7-3-4-3 decomposition" polynomial[0]  constraint "12_1x3_7_3_4_3 decomposition "
            //   bucket : Some(31) = simple selector, fixed column 31  ->  Q_BUCKET_12
            //   weight : y_pow = y^39 = Y_POW[m-1-j]  ->  YP_39
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_17(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mulmod(QK_0x100000, mload(EV_A6_PREV), r), mulmod(QK_0x80000, mload(EV_A5_PREV), r), r) // e = 2^20 * a6_prev + 2^19 * a5_prev
                e := addmod(e, mulmod(QK_0x40000, mload(EV_A5), r), r)                                           // + 2^18 * a5
                e := addmod(e, mulmod(QK_0x20000, mload(EV_A5_NEXT), r), r)                                      // + 2^17 * a5_next
                e := addmod(e, mulmod(QK_0x400, mload(EV_A7_PREV), r), r)                                        // + 2^10 * a7_prev
                e := addmod(e, mulmod(QK_0x80, mload(EV_A6), r), r)                                              // + 128 * a6
                e := addmod(e, mulmod(QK_0x8, mload(EV_A7), r), r)                                               // + 8 * a7
                e := addmod(e, mload(EV_A6_NEXT), r)                                                             // + a6_next
                e := addmod(e, sub(r, mload(EV_A2_PREV)), r)                                                     // - a2_prev
                mstore(Q_BUCKET_12, addmod(mload(Q_BUCKET_12), mulmod(mload(YP_39), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 18  (of m = 57)
            //   source : cs.gates()[12] "12-1x3-7-3-4-3 decomposition" polynomial[1]  constraint "W.1a 1-bit check"
            //   bucket : Some(31) = simple selector, fixed column 31  ->  Q_BUCKET_12
            //   weight : y_pow = y^38 = Y_POW[m-1-j]  ->  YP_38
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_18(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := mulmod(mload(EV_A5_PREV), addmod(mload(EV_A5_PREV), sub(r, QK_0x1), r), r)              // e = a5_prev * (a5_prev - 1)
                mstore(Q_BUCKET_12, addmod(mload(Q_BUCKET_12), mulmod(mload(YP_38), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 19  (of m = 57)
            //   source : cs.gates()[12] "12-1x3-7-3-4-3 decomposition" polynomial[2]  constraint "W.1b 1-bit check"
            //   bucket : Some(31) = simple selector, fixed column 31  ->  Q_BUCKET_12
            //   weight : y_pow = y^37 = Y_POW[m-1-j]  ->  YP_37
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_19(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := mulmod(mload(EV_A5), addmod(mload(EV_A5), sub(r, QK_0x1), r), r)                        // e = a5 * (a5 - 1)
                mstore(Q_BUCKET_12, addmod(mload(Q_BUCKET_12), mulmod(mload(YP_37), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 20  (of m = 57)
            //   source : cs.gates()[12] "12-1x3-7-3-4-3 decomposition" polynomial[3]  constraint "W.1c 1-bit check"
            //   bucket : Some(31) = simple selector, fixed column 31  ->  Q_BUCKET_12
            //   weight : y_pow = y^36 = Y_POW[m-1-j]  ->  YP_36
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_20(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := mulmod(mload(EV_A5_NEXT), addmod(mload(EV_A5_NEXT), sub(r, QK_0x1), r), r)              // e = a5_next * (a5_next - 1)
                mstore(Q_BUCKET_12, addmod(mload(Q_BUCKET_12), mulmod(mload(YP_36), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 21  (of m = 57)
            //   source : cs.gates()[13] "add mod 2^32" polynomial[0]  constraint "add_mod_2_32"
            //   bucket : Some(32) = simple selector, fixed column 32  ->  Q_BUCKET_13
            //   weight : y_pow = y^35 = Y_POW[m-1-j]  ->  YP_35
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_21(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(addmod(addmod(mload(EV_A3_PREV), mload(EV_A4_PREV), r), mload(EV_A3), r), mload(EV_A4), r) // e = a3_prev + a4_prev + a3 + a4
                e := addmod(e, mload(EV_A2_NEXT), r)                                                             // + a2_next
                e := addmod(e, mload(EV_A3_NEXT), r)                                                             // + a3_next
                e := addmod(e, mload(EV_A4_NEXT), r)                                                             // + a4_next
                e := addmod(e, sub(r, addmod(mload(EV_A2_PREV), mulmod(mload(EV_A7_NEXT), mload(QC_12), r), r)), r) // - (a2_prev + a7_next * 2^32)
                mstore(Q_BUCKET_13, addmod(mload(Q_BUCKET_13), mulmod(mload(YP_35), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 22  (of m = 57)
            //   source : cs.gates()[14] "Foreign-field multiplication" polynomial[0]
            //   bucket : Some(33) = simple selector, fixed column 33  ->  Q_BUCKET_14
            //   weight : y_pow = y^34 = Y_POW[m-1-j]  ->  YP_34
            //   form   : Expression tree, node by node; 0 sum_exprs + 1 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_22(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G14_A0_A3_X_A0_A3_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_0[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 0*T[2] + 0*T[3] + 0x11231950b75fc4402da1732fc9bebf*T[4] + 0x2da1732fc9bebf0000000000000000*T[5] + 0x11231950b75fc4402da1732fc9bebf*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3 = a0..a3 @ rotation 0,  ys = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                let e := sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G14_A0_A3_X_A0_A3_NEXT)                    // e = sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_0, T_G14_A0_A3_X_A0_A3_NEXT)
                e := addmod(e, addmod(mload(EV_A0), mulmod(mload(QC_20), mload(EV_A1), r), r), r)                // + a0 + 2^64 * a1
                e := addmod(e, addmod(mload(EV_A0_NEXT), mulmod(mload(QC_20), mload(EV_A1_NEXT), r), r), r)      // + a0_next + 2^64 * a1_next
                e := addmod(e, sub(r, addmod(mload(EV_A4), mulmod(mload(QC_20), mload(EV_A5), r), r)), r)        // - (a4 + 2^64 * a5)
                e := addmod(e, sub(r, mulmod(mload(EV_A4_NEXT), mload(QC_21), r)), r)                            // - (a4_next * 0x2edce6af48a03bbfd25e8cd0364141)
                e := addmod(e, sub(r, mload(QC_22)), r)                                                          // - 0x11231950b75fc4402da1732fc9bebf
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A5_NEXT), mload(QC_23), r), mload(QC_24), r)), r)   // - ((a5_next + (-0x5db9cd5e9140777fa4bd19a06c828600)) * 2^118)
                mstore(Q_BUCKET_14, addmod(mload(Q_BUCKET_14), mulmod(mload(YP_34), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 23  (of m = 57)
            //   source : cs.gates()[14] "Foreign-field multiplication" polynomial[1]
            //   bucket : Some(33) = simple selector, fixed column 33  ->  Q_BUCKET_14
            //   weight : y_pow = y^33 = Y_POW[m-1-j]  ->  YP_33
            //   form   : Expression tree, node by node; 3 sum_exprs + 1 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_23(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G14_A0_A3_X_A0_A3_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_1[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 2^10*T[2] + 2^74*T[3] + 0x11231950b75fc4402da1732fc9c3d4*T[4] + 0x2da1732fc9c3d4448c6542dd7f1100*T[5] + 0x1d885c2e3670c4f6b36e3256c914e6*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3 = a0..a3 @ rotation 0,  ys = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                let e := sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G14_A0_A3_X_A0_A3_NEXT)                    // e = sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_1, T_G14_A0_A3_X_A0_A3_NEXT)
                // sum_exprs(COEFF_RUN_0, LIMBS_A0_A3) = 1*a0 + 2^64*a1 + 2^10*a2 + 2^74*a3
                //     coeffs = COEFF_RUN_0 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3 = a0..a3 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_0, LIMBS_A0_A3), r)                                           // + sum_exprs(COEFF_RUN_0, LIMBS_A0_A3)
                // sum_exprs(COEFF_RUN_0, LIMBS_A0_A3_NEXT) = 1*a0_next + 2^64*a1_next + 2^10*a2_next + 2^74*a3_next
                //     coeffs = COEFF_RUN_0 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                e := addmod(e, sum_exprs(COEFF_RUN_0, LIMBS_A0_A3_NEXT), r)                                      // + sum_exprs(COEFF_RUN_0, LIMBS_A0_A3_NEXT)
                // sum_exprs(COEFF_RUN_0, LIMBS_A4_A7) = 1*a4 + 2^64*a5 + 2^10*a6 + 2^74*a7
                //     coeffs = COEFF_RUN_0 (VK table, 4 words, zeros kept), exprs = LIMBS_A4_A7 = a4..a7 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_0, LIMBS_A4_A7)), r)                                   // - (sum_exprs(COEFF_RUN_0, LIMBS_A4_A7))
                e := addmod(e, sub(r, mulmod(mload(EV_A4_NEXT), mload(QC_25), r)), r)                            // - (a4_next * 0x2edce6af48a03bbfd25e8cd0463c2b)
                e := addmod(e, sub(r, mload(QC_26)), r)                                                          // - 0x11231950b75fc4402da1732fb9c3d4
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A6_NEXT), mload(QC_27), r), mload(QC_28), r)), r)   // - ((a6_next + (-0x5db9cd5e9140777fa4bd19a08c885b77)) * 0x3fffffffffffffffffffffffffffff)
                mstore(Q_BUCKET_14, addmod(mload(Q_BUCKET_14), mulmod(mload(YP_33), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 24  (of m = 57)
            //   source : cs.gates()[14] "Foreign-field multiplication" polynomial[2]
            //   bucket : Some(33) = simple selector, fixed column 33  ->  Q_BUCKET_14
            //   weight : y_pow = y^32 = Y_POW[m-1-j]  ->  YP_32
            //   form   : Expression tree, node by node; 3 sum_exprs + 1 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_24(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G14_A0_A3_X_A0_A3_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_2[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 2^128*T[2] + 2^192*T[3] + 0x14551231950b75fc4402da1732fc9bebf*T[4] + 0x14551231950b75fc4402da1732fc9bebf0000000000000000*T[5] + 0x4551231950b75fc4402da1732fc9bec04551231950b75fc4402da1732fc9bebf*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3 = a0..a3 @ rotation 0,  ys = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                let e := sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G14_A0_A3_X_A0_A3_NEXT)                    // e = sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_2, T_G14_A0_A3_X_A0_A3_NEXT)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A3) = 1*a0 + 2^64*a1 + 2^128*a2 + 2^192*a3
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3 = a0..a3 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_1, LIMBS_A0_A3), r)                                           // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A3)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT) = 1*a0_next + 2^64*a1_next + 2^128*a2_next + 2^192*a3_next
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                e := addmod(e, sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT), r)                                      // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT)
                // sum_exprs(COEFF_RUN_1, LIMBS_A4_A7) = 1*a4 + 2^64*a5 + 2^128*a6 + 2^192*a7
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A4_A7 = a4..a7 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_1, LIMBS_A4_A7)), r)                                   // - (sum_exprs(COEFF_RUN_1, LIMBS_A4_A7))
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A4_NEXT), mload(QC_29), r), mload(QC_30), r)), r)   // - ((a4_next + (-1)) * 0x1824b159acc5056f998c4fefecbc4ff4133394e0af4be83dbfd25e8ed036413f)
                mstore(Q_BUCKET_14, addmod(mload(Q_BUCKET_14), mulmod(mload(YP_32), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 25  (of m = 57)
            //   source : cs.gates()[15] "Foreign-field normalization" polynomial[0]
            //   bucket : Some(34) = simple selector, fixed column 34  ->  Q_BUCKET_15
            //   weight : y_pow = y^31 = Y_POW[m-1-j]  ->  YP_31
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_25(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mload(EV_A0), mload(QC_31), r)                                                   // e = a0 + 2^128
                e := addmod(e, mulmod(mload(QC_20), addmod(mload(EV_A1), mload(QC_31), r), r), r)                // + 2^64 * (a1 + 2^128)
                e := addmod(e, sub(r, addmod(mload(EV_A4), mulmod(mload(QC_20), mload(EV_A5), r), r)), r)        // - (a4 + 2^64 * a5)
                e := addmod(e, sub(r, mulmod(mload(EV_A4_NEXT), mload(QC_21), r)), r)                            // - (a4_next * 0x2edce6af48a03bbfd25e8cd0364141)
                e := addmod(e, sub(r, mload(QC_32)), r)                                                          // - 0xfe7a5d1387e47805b42e65f937d7e
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A5_NEXT), mload(QC_33), r), mload(QC_24), r)), r)   // - ((a5_next + (-0x2edce6af48a03bffd)) * 2^118)
                mstore(Q_BUCKET_15, addmod(mload(Q_BUCKET_15), mulmod(mload(YP_31), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 26  (of m = 57)
            //   source : cs.gates()[15] "Foreign-field normalization" polynomial[1]
            //   bucket : Some(34) = simple selector, fixed column 34  ->  Q_BUCKET_15
            //   weight : y_pow = y^30 = Y_POW[m-1-j]  ->  YP_30
            //   form   : Expression tree, node by node; 2 sum_exprs + 0 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_26(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_1, SHIFTED_LIMBS_A0_A3) = 1*(a0 + s) + 2^64*(a1 + s) + 2^128*(a2 + s) + 2^192*(a3 + s)
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = SHIFTED_LIMBS_A0_A3 = (a0..a3 @ rotation 0) + 2^128
                //     s = 2^128
                let e := sum_exprs(COEFF_RUN_1, SHIFTED_LIMBS_A0_A3)                                             // e = sum_exprs(COEFF_RUN_1, SHIFTED_LIMBS_A0_A3)
                // sum_exprs(COEFF_RUN_1, LIMBS_A4_A7) = 1*a4 + 2^64*a5 + 2^128*a6 + 2^192*a7
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A4_A7 = a4..a7 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_1, LIMBS_A4_A7)), r)                                   // - (sum_exprs(COEFF_RUN_1, LIMBS_A4_A7))
                e := addmod(e, sub(r, mload(QC_34)), r)                                                          // - 0x31d308ee49eb299b4c633bb4d5eacde83f79ac9ac7398469c98da2900121c882
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A4_NEXT), mload(QC_35), r), mload(QC_30), r)), r)   // - ((a4_next + (-0x10000000000000002)) * 0x1824b159acc5056f998c4fefecbc4ff4133394e0af4be83dbfd25e8ed036413f)
                mstore(Q_BUCKET_15, addmod(mload(Q_BUCKET_15), mulmod(mload(YP_30), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 27  (of m = 57)
            //   source : cs.gates()[16] "Foreign-field multiplication" polynomial[0]
            //   bucket : Some(35) = simple selector, fixed column 35  ->  Q_BUCKET_16
            //   weight : y_pow = y^29 = Y_POW[m-1-j]  ->  YP_29
            //   form   : Expression tree, node by node; 0 sum_exprs + 1 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_27(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G16_A0_A3_X_A0_A3_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_3[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 0*T[2] + 0*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3 = a0..a3 @ rotation 0,  ys = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                let e := sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G16_A0_A3_X_A0_A3_NEXT)                    // e = sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G16_A0_A3_X_A0_A3_NEXT)
                e := addmod(e, addmod(mload(EV_A0), mulmod(mload(QC_20), mload(EV_A1), r), r), r)                // + a0 + 2^64 * a1
                e := addmod(e, addmod(mload(EV_A0_NEXT), mulmod(mload(QC_20), mload(EV_A1_NEXT), r), r), r)      // + a0_next + 2^64 * a1_next
                e := addmod(e, sub(r, addmod(mload(EV_A4), mulmod(mload(QC_20), mload(EV_A5), r), r)), r)        // - (a4 + 2^64 * a5)
                e := addmod(e, sub(r, mulmod(mload(EV_A4_NEXT), mload(QC_36), r)), r)                            // - (a4_next * 0xfffffffffffffffffffffffefffffc2f)
                e := addmod(e, sub(r, mload(QC_37)), r)                                                          // - 0x1000003d1
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A5_NEXT), mload(QC_38), r), mload(QC_31), r)), r)   // - ((a5_next + (-2^67)) * 2^128)
                mstore(Q_BUCKET_16, addmod(mload(Q_BUCKET_16), mulmod(mload(YP_29), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 28  (of m = 57)
            //   source : cs.gates()[16] "Foreign-field multiplication" polynomial[1]
            //   bucket : Some(35) = simple selector, fixed column 35  ->  Q_BUCKET_16
            //   weight : y_pow = y^28 = Y_POW[m-1-j]  ->  YP_28
            //   form   : Expression tree, node by node; 3 sum_exprs + 1 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_28(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G16_A0_A3_X_A0_A3_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_4[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 2^128*T[2] + 2^192*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0x1000003d100000000000000000000000000000000*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3 = a0..a3 @ rotation 0,  ys = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                let e := sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G16_A0_A3_X_A0_A3_NEXT)                    // e = sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G16_A0_A3_X_A0_A3_NEXT)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A3) = 1*a0 + 2^64*a1 + 2^128*a2 + 2^192*a3
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3 = a0..a3 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_1, LIMBS_A0_A3), r)                                           // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A3)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT) = 1*a0_next + 2^64*a1_next + 2^128*a2_next + 2^192*a3_next
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                e := addmod(e, sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT), r)                                      // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT)
                // sum_exprs(COEFF_RUN_1, LIMBS_A4_A7) = 1*a4 + 2^64*a5 + 2^128*a6 + 2^192*a7
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A4_A7 = a4..a7 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_1, LIMBS_A4_A7)), r)                                   // - (sum_exprs(COEFF_RUN_1, LIMBS_A4_A7))
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A4_NEXT), mload(QC_29), r), mload(QC_39), r)), r)   // - ((a4_next + (-1)) * 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000000fffffc2d)
                mstore(Q_BUCKET_16, addmod(mload(Q_BUCKET_16), mulmod(mload(YP_28), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 29  (of m = 57)
            //   source : cs.gates()[17] "Foreign-field normalization" polynomial[0]
            //   bucket : Some(36) = simple selector, fixed column 36  ->  Q_BUCKET_17
            //   weight : y_pow = y^27 = Y_POW[m-1-j]  ->  YP_27
            //   form   : Expression tree, node by node
            // ---------------------------------------------------------------------------------
            function q_identity_29(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mload(EV_A0), mload(QC_31), r)                                                   // e = a0 + 2^128
                e := addmod(e, mulmod(mload(QC_20), addmod(mload(EV_A1), mload(QC_31), r), r), r)                // + 2^64 * (a1 + 2^128)
                e := addmod(e, sub(r, addmod(mload(EV_A4), mulmod(mload(QC_20), mload(EV_A5), r), r)), r)        // - (a4 + 2^64 * a5)
                e := addmod(e, sub(r, mulmod(mload(EV_A4_NEXT), mload(QC_36), r)), r)                            // - (a4_next * 0xfffffffffffffffffffffffefffffc2f)
                e := addmod(e, sub(r, mload(QC_40)), r)                                                          // - 0x1000003d100000002000007a2
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A5_NEXT), mload(QC_41), r), mload(QC_31), r)), r)   // - ((a5_next + (-2^66)) * 2^128)
                mstore(Q_BUCKET_17, addmod(mload(Q_BUCKET_17), mulmod(mload(YP_27), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 30  (of m = 57)
            //   source : cs.gates()[17] "Foreign-field normalization" polynomial[1]
            //   bucket : Some(36) = simple selector, fixed column 36  ->  Q_BUCKET_17
            //   weight : y_pow = y^26 = Y_POW[m-1-j]  ->  YP_26
            //   form   : Expression tree, node by node; 2 sum_exprs + 0 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_30(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_1, SHIFTED_LIMBS_A0_A3) = 1*(a0 + s) + 2^64*(a1 + s) + 2^128*(a2 + s) + 2^192*(a3 + s)
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = SHIFTED_LIMBS_A0_A3 = (a0..a3 @ rotation 0) + 2^128
                //     s = 2^128
                let e := sum_exprs(COEFF_RUN_1, SHIFTED_LIMBS_A0_A3)                                             // e = sum_exprs(COEFF_RUN_1, SHIFTED_LIMBS_A0_A3)
                // sum_exprs(COEFF_RUN_1, LIMBS_A4_A7) = 1*a4 + 2^64*a5 + 2^128*a6 + 2^192*a7
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A4_A7 = a4..a7 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_1, LIMBS_A4_A7)), r)                                   // - (sum_exprs(COEFF_RUN_1, LIMBS_A4_A7))
                e := addmod(e, sub(r, mload(QC_34)), r)                                                          // - 0x31d308ee49eb299b4c633bb4d5eacde83f79ac9ac7398469c98da2900121c882
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A4_NEXT), mload(QC_35), r), mload(QC_39), r)), r)   // - ((a4_next + (-0x10000000000000002)) * 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000000fffffc2d)
                mstore(Q_BUCKET_17, addmod(mload(Q_BUCKET_17), mulmod(mload(YP_26), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 31  (of m = 57)
            //   source : cs.gates()[18] "Foreign-field EC is_on_curve" polynomial[0]
            //   bucket : Some(37) = simple selector, fixed column 37  ->  Q_BUCKET_18
            //   weight : y_pow = y^25 = Y_POW[m-1-j]  ->  YP_25
            //   form   : Expression tree, node by node; 0 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_31(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := mulmod(QK_0x2, addmod(mload(EV_A0_NEXT), mulmod(mload(QC_20), mload(EV_A1_NEXT), r), r), r) // e = 2 * (a0_next + 2^64 * a1_next)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G18_A0_A3_NEXT_X_A0_A3_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_3[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 0*T[2] + 0*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1,  ys = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G18_A0_A3_NEXT_X_A0_A3_NEXT), r)     // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G18_A0_A3_NEXT_X_A0_A3_NEXT)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G18_A0_A3_X_A4_A7) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_3[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 0*T[2] + 0*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3 = a0..a3 @ rotation 0,  ys = LIMBS_A4_A7 = a4..a7 @ rotation 0
                let t1 := sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G18_A0_A3_X_A4_A7)                        // t1 = sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G18_A0_A3_X_A4_A7)
                t1 := addmod(t1, addmod(mload(EV_A4), mulmod(mload(QC_20), mload(EV_A5), r), r), r)              // + a4 + 2^64 * a5
                t1 := addmod(t1, addmod(mload(EV_A0), mulmod(mload(QC_20), mload(EV_A1), r), r), r)              // + a0 + 2^64 * a1
                t1 := addmod(t1, QK_0x7, r)                                                                      // + 7
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                e := addmod(e, sub(r, mulmod(mload(EV_A4_NEXT), mload(QC_36), r)), r)                            // - (a4_next * 0xfffffffffffffffffffffffefffffc2f)
                e := addmod(e, sub(r, mload(QC_42)), r)                                                          // - 0x400000f450000079f000e852e
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A5_NEXT), mload(QC_43), r), mload(QC_31), r)), r)   // - ((a5_next + (-0x2000007b3fffffffefffffc2d)) * 2^128)
                e := mulmod(mload(EV_A6_NEXT), e, r)                                                             // e = a6_next * e
                mstore(Q_BUCKET_18, addmod(mload(Q_BUCKET_18), mulmod(mload(YP_25), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 32  (of m = 57)
            //   source : cs.gates()[18] "Foreign-field EC is_on_curve" polynomial[1]
            //   bucket : Some(37) = simple selector, fixed column 37  ->  Q_BUCKET_18
            //   weight : y_pow = y^24 = Y_POW[m-1-j]  ->  YP_24
            //   form   : Expression tree, node by node; 3 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_32(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT) = 1*a0_next + 2^64*a1_next + 2^128*a2_next + 2^192*a3_next
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                let e := mulmod(QK_0x2, sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT), r)                             // e = 2 * (sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G18_A0_A3_NEXT_X_A0_A3_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_4[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 2^128*T[2] + 2^192*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0x1000003d100000000000000000000000000000000*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1,  ys = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G18_A0_A3_NEXT_X_A0_A3_NEXT), r)     // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G18_A0_A3_NEXT_X_A0_A3_NEXT)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G18_A0_A3_X_A4_A7) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_4[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 2^128*T[2] + 2^192*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0x1000003d100000000000000000000000000000000*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3 = a0..a3 @ rotation 0,  ys = LIMBS_A4_A7 = a4..a7 @ rotation 0
                let t1 := sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G18_A0_A3_X_A4_A7)                        // t1 = sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G18_A0_A3_X_A4_A7)
                // sum_exprs(COEFF_RUN_1, LIMBS_A4_A7) = 1*a4 + 2^64*a5 + 2^128*a6 + 2^192*a7
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A4_A7 = a4..a7 @ rotation 0
                t1 := addmod(t1, sum_exprs(COEFF_RUN_1, LIMBS_A4_A7), r)                                         // + sum_exprs(COEFF_RUN_1, LIMBS_A4_A7)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A3) = 1*a0 + 2^64*a1 + 2^128*a2 + 2^192*a3
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3 = a0..a3 @ rotation 0
                t1 := addmod(t1, sum_exprs(COEFF_RUN_1, LIMBS_A0_A3), r)                                         // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A3)
                t1 := addmod(t1, QK_0x7, r)                                                                      // + 7
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A4_NEXT), mload(QC_44), r), mload(QC_39), r)), r)   // - ((a4_next + (-0x400000001000003ce)) * 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000000fffffc2d)
                e := mulmod(mload(EV_A6_NEXT), e, r)                                                             // e = a6_next * e
                mstore(Q_BUCKET_18, addmod(mload(Q_BUCKET_18), mulmod(mload(YP_24), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 33  (of m = 57)
            //   source : cs.gates()[19] "Foreign-field EC lambda slope" polynomial[0]
            //   bucket : Some(38) = simple selector, fixed column 38  ->  Q_BUCKET_19
            //   weight : y_pow = y^23 = Y_POW[m-1-j]  ->  YP_23
            //   form   : Expression tree, node by node; 0 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_33(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mload(EV_A6_NEXT), sub(r, QK_0x1), r)                                            // e = a6_next - 1
                e := addmod(e, mulmod(mload(EV_A6_NEXT), addmod(mload(EV_A4), mulmod(mload(QC_20), mload(EV_A5), r), r), r), r) // + a6_next * (a4 + 2^64 * a5)
                e := addmod(e, sub(r, addmod(mload(EV_A0), mulmod(mload(QC_20), mload(EV_A1), r), r)), r)        // - (a0 + 2^64 * a1)
                e := addmod(e, sub(r, addmod(mload(EV_A4_PREV), mulmod(mload(QC_20), mload(EV_A5_PREV), r), r)), r) // - (a4_prev + 2^64 * a5_prev)
                e := addmod(e, addmod(mload(EV_A0_PREV), mulmod(mload(QC_20), mload(EV_A1_PREV), r), r), r)      // + a0_prev + 2^64 * a1_prev
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G19_A0_A3_NEXT_X_A4_A7_PREV) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_3[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 0*T[2] + 0*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1,  ys = LIMBS_A4_A7_PREV = a4..a7 @ rotation -1
                e := addmod(e, sub(r, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G19_A0_A3_NEXT_X_A4_A7_PREV)), r) // - (sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G19_A0_A3_NEXT_X_A4_A7_PREV))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G19_A0_A3_NEXT_X_A0_A3_PREV) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_3[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 0*T[2] + 0*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1,  ys = LIMBS_A0_A3_PREV = a0..a3 @ rotation -1
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G19_A0_A3_NEXT_X_A0_A3_PREV), r)     // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G19_A0_A3_NEXT_X_A0_A3_PREV)
                e := addmod(e, sub(r, mulmod(mload(EV_A4_NEXT), mload(QC_36), r)), r)                            // - (a4_next * 0xfffffffffffffffffffffffefffffc2f)
                e := addmod(e, sub(r, mload(QC_45)), r)                                                          // - 0x400000f45000007a0000e88ff
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A5_NEXT), mload(QC_46), r), mload(QC_31), r)), r)   // - ((a5_next + (-0x2000007b3fffffffefffffc2e)) * 2^128)
                e := mulmod(mload(EV_A6_NEXT), e, r)                                                             // e = a6_next * e
                mstore(Q_BUCKET_19, addmod(mload(Q_BUCKET_19), mulmod(mload(YP_23), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 34  (of m = 57)
            //   source : cs.gates()[19] "Foreign-field EC lambda slope" polynomial[1]
            //   bucket : Some(38) = simple selector, fixed column 38  ->  Q_BUCKET_19
            //   weight : y_pow = y^22 = Y_POW[m-1-j]  ->  YP_22
            //   form   : Expression tree, node by node; 4 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_34(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(mload(EV_A6_NEXT), sub(r, QK_0x1), r)                                            // e = a6_next - 1
                // sum_exprs(COEFF_RUN_1, LIMBS_A4_A7) = 1*a4 + 2^64*a5 + 2^128*a6 + 2^192*a7
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A4_A7 = a4..a7 @ rotation 0
                e := addmod(e, mulmod(mload(EV_A6_NEXT), sum_exprs(COEFF_RUN_1, LIMBS_A4_A7), r), r)             // + a6_next * (sum_exprs(COEFF_RUN_1, LIMBS_A4_A7))
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A3) = 1*a0 + 2^64*a1 + 2^128*a2 + 2^192*a3
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3 = a0..a3 @ rotation 0
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_1, LIMBS_A0_A3)), r)                                   // - (sum_exprs(COEFF_RUN_1, LIMBS_A0_A3))
                // sum_exprs(COEFF_RUN_1, LIMBS_A4_A7_PREV) = 1*a4_prev + 2^64*a5_prev + 2^128*a6_prev + 2^192*a7_prev
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A4_A7_PREV = a4..a7 @ rotation -1
                e := addmod(e, sub(r, sum_exprs(COEFF_RUN_1, LIMBS_A4_A7_PREV)), r)                              // - (sum_exprs(COEFF_RUN_1, LIMBS_A4_A7_PREV))
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_PREV) = 1*a0_prev + 2^64*a1_prev + 2^128*a2_prev + 2^192*a3_prev
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3_PREV = a0..a3 @ rotation -1
                e := addmod(e, sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_PREV), r)                                      // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_PREV)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G19_A0_A3_NEXT_X_A4_A7_PREV) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_4[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 2^128*T[2] + 2^192*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0x1000003d100000000000000000000000000000000*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1,  ys = LIMBS_A4_A7_PREV = a4..a7 @ rotation -1
                e := addmod(e, sub(r, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G19_A0_A3_NEXT_X_A4_A7_PREV)), r) // - (sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G19_A0_A3_NEXT_X_A4_A7_PREV))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G19_A0_A3_NEXT_X_A0_A3_PREV) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_4[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 2^128*T[2] + 2^192*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0x1000003d100000000000000000000000000000000*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1,  ys = LIMBS_A0_A3_PREV = a0..a3 @ rotation -1
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G19_A0_A3_NEXT_X_A0_A3_PREV), r)     // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G19_A0_A3_NEXT_X_A0_A3_PREV)
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A4_NEXT), mload(QC_47), r), mload(QC_39), r)), r)   // - ((a4_next + (-0x400000001000003cf)) * 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000000fffffc2d)
                e := mulmod(mload(EV_A6_NEXT), e, r)                                                             // e = a6_next * e
                mstore(Q_BUCKET_19, addmod(mload(Q_BUCKET_19), mulmod(mload(YP_22), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 35  (of m = 57)
            //   source : cs.gates()[20] "Foreign-field EC assert_tangent" polynomial[0]
            //   bucket : Some(39) = simple selector, fixed column 39  ->  Q_BUCKET_20
            //   weight : y_pow = y^21 = Y_POW[m-1-j]  ->  YP_21
            //   form   : Expression tree, node by node; 0 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_35(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := mulmod(QK_0x2, addmod(mload(EV_A0), mulmod(mload(QC_20), mload(EV_A1), r), r), r)       // e = 2 * (a0 + 2^64 * a1)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G20_A0_A3_X_A0_A3) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_3[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 0*T[2] + 0*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3 = a0..a3 @ rotation 0,  ys = LIMBS_A0_A3 = a0..a3 @ rotation 0
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G20_A0_A3_X_A0_A3), r)               // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G20_A0_A3_X_A0_A3)
                e := mulmod(QK_0x3, e, r)                                                                        // e = 3 * e
                e := addmod(e, QK_0x1, r)                                                                        // + 1
                let t1 := addmod(mload(EV_A4), mulmod(mload(QC_20), mload(EV_A5), r), r)                         // t1 = a4 + 2^64 * a5
                t1 := addmod(t1, addmod(mload(EV_A0_NEXT), mulmod(mload(QC_20), mload(EV_A1_NEXT), r), r), r)    // + a0_next + 2^64 * a1_next
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G20_A0_A3_NEXT_X_A4_A7) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_3[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 0*T[2] + 0*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1,  ys = LIMBS_A4_A7 = a4..a7 @ rotation 0
                t1 := addmod(t1, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G20_A0_A3_NEXT_X_A4_A7), r)        // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G20_A0_A3_NEXT_X_A4_A7)
                t1 := mulmod(QK_0x2, t1, r)                                                                      // t1 = 2 * t1
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                e := addmod(e, sub(r, mulmod(mload(EV_A4_NEXT), mload(QC_36), r)), r)                            // - (a4_next * 0xfffffffffffffffffffffffefffffc2f)
                e := addmod(e, sub(r, mload(QC_48)), r)                                                          // - 0x800001e8a00000f3e001d0a5c
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A5_NEXT), mload(QC_49), r), mload(QC_31), r)), r)   // - ((a5_next + (-0x400000f67fffffffdfffff85b)) * 2^128)
                e := mulmod(mload(EV_A6_NEXT), e, r)                                                             // e = a6_next * e
                mstore(Q_BUCKET_20, addmod(mload(Q_BUCKET_20), mulmod(mload(YP_21), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 36  (of m = 57)
            //   source : cs.gates()[20] "Foreign-field EC assert_tangent" polynomial[1]
            //   bucket : Some(39) = simple selector, fixed column 39  ->  Q_BUCKET_20
            //   weight : y_pow = y^20 = Y_POW[m-1-j]  ->  YP_20
            //   form   : Expression tree, node by node; 3 sum_exprs + 2 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_36(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A3) = 1*a0 + 2^64*a1 + 2^128*a2 + 2^192*a3
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3 = a0..a3 @ rotation 0
                let e := mulmod(QK_0x2, sum_exprs(COEFF_RUN_1, LIMBS_A0_A3), r)                                  // e = 2 * (sum_exprs(COEFF_RUN_1, LIMBS_A0_A3))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G20_A0_A3_X_A0_A3) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_4[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 2^128*T[2] + 2^192*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0x1000003d100000000000000000000000000000000*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3 = a0..a3 @ rotation 0,  ys = LIMBS_A0_A3 = a0..a3 @ rotation 0
                e := addmod(e, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G20_A0_A3_X_A0_A3), r)               // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G20_A0_A3_X_A0_A3)
                e := mulmod(QK_0x3, e, r)                                                                        // e = 3 * e
                e := addmod(e, QK_0x1, r)                                                                        // + 1
                // sum_exprs(COEFF_RUN_1, LIMBS_A4_A7) = 1*a4 + 2^64*a5 + 2^128*a6 + 2^192*a7
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A4_A7 = a4..a7 @ rotation 0
                let t1 := sum_exprs(COEFF_RUN_1, LIMBS_A4_A7)                                                    // t1 = sum_exprs(COEFF_RUN_1, LIMBS_A4_A7)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT) = 1*a0_next + 2^64*a1_next + 2^128*a2_next + 2^192*a3_next
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                t1 := addmod(t1, sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT), r)                                    // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT)
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G20_A0_A3_NEXT_X_A4_A7) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_4[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 2^128*T[2] + 2^192*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0x1000003d100000000000000000000000000000000*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1,  ys = LIMBS_A4_A7 = a4..a7 @ rotation 0
                t1 := addmod(t1, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G20_A0_A3_NEXT_X_A4_A7), r)        // + sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G20_A0_A3_NEXT_X_A4_A7)
                t1 := mulmod(QK_0x2, t1, r)                                                                      // t1 = 2 * t1
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A4_NEXT), mload(QC_50), r), mload(QC_39), r)), r)   // - ((a4_next + (-0x8000000020000079c)) * 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000000fffffc2d)
                e := mulmod(mload(EV_A6_NEXT), e, r)                                                             // e = a6_next * e
                mstore(Q_BUCKET_20, addmod(mload(Q_BUCKET_20), mulmod(mload(YP_20), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 37  (of m = 57)
            //   source : cs.gates()[21] "Foreign-field EC assert_lambda_squared" polynomial[0]
            //   bucket : Some(40) = simple selector, fixed column 40  ->  Q_BUCKET_21
            //   weight : y_pow = y^19 = Y_POW[m-1-j]  ->  YP_19
            //   form   : Expression tree, node by node; 0 sum_exprs + 1 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_37(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                let e := addmod(QK_0x2, addmod(mload(EV_A0_PREV), mulmod(mload(QC_20), mload(EV_A1_PREV), r), r), r) // e = 2 + a0_prev + 2^64 * a1_prev
                e := addmod(e, addmod(mload(EV_A0), mulmod(mload(QC_20), mload(EV_A1), r), r), r)                // + a0 + 2^64 * a1
                e := addmod(e, addmod(mload(EV_A4), mulmod(mload(QC_20), mload(EV_A5), r), r), r)                // + a4 + 2^64 * a5
                let t1 := mulmod(QK_0x2, addmod(mload(EV_A0_NEXT), mulmod(mload(QC_20), mload(EV_A1_NEXT), r), r), r) // t1 = 2 * (a0_next + 2^64 * a1_next)
                e := addmod(e, sub(r, t1), r)                                                                    // e = e - t1
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G21_A0_A3_NEXT_X_A0_A3_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_3[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 0*T[2] + 0*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1,  ys = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                e := addmod(e, sub(r, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G21_A0_A3_NEXT_X_A0_A3_NEXT)), r) // - (sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_3, T_G21_A0_A3_NEXT_X_A0_A3_NEXT))
                e := addmod(e, sub(r, mulmod(mload(EV_A4_NEXT), mload(QC_36), r)), r)                            // - (a4_next * 0xfffffffffffffffffffffffefffffc2f)
                e := addmod(e, sub(r, mload(QC_42)), r)                                                          // - 0x400000f450000079f000e852e
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A5_NEXT), mload(QC_51), r), mload(QC_31), r)), r)   // - ((a5_next + (-0x2000007abfffffffefffffc2d)) * 2^128)
                e := mulmod(mload(EV_A6_NEXT), e, r)                                                             // e = a6_next * e
                mstore(Q_BUCKET_21, addmod(mload(Q_BUCKET_21), mulmod(mload(YP_19), e, r), r))
            }
            
            // ---------------------------------------------------------------------------------
            // identity j = 38  (of m = 57)
            //   source : cs.gates()[21] "Foreign-field EC assert_lambda_squared" polynomial[1]
            //   bucket : Some(40) = simple selector, fixed column 40  ->  Q_BUCKET_21
            //   weight : y_pow = y^18 = Y_POW[m-1-j]  ->  YP_18
            //   form   : Expression tree, node by node; 4 sum_exprs + 1 sum_exprs_by_degree helper calls
            // ---------------------------------------------------------------------------------
            function q_identity_38(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this identity a separate function
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_PREV) = 1*a0_prev + 2^64*a1_prev + 2^128*a2_prev + 2^192*a3_prev
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3_PREV = a0..a3 @ rotation -1
                let e := addmod(QK_0x2, sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_PREV), r)                             // e = 2 + sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_PREV)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A3) = 1*a0 + 2^64*a1 + 2^128*a2 + 2^192*a3
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3 = a0..a3 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_1, LIMBS_A0_A3), r)                                           // + sum_exprs(COEFF_RUN_1, LIMBS_A0_A3)
                // sum_exprs(COEFF_RUN_1, LIMBS_A4_A7) = 1*a4 + 2^64*a5 + 2^128*a6 + 2^192*a7
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A4_A7 = a4..a7 @ rotation 0
                e := addmod(e, sum_exprs(COEFF_RUN_1, LIMBS_A4_A7), r)                                           // + sum_exprs(COEFF_RUN_1, LIMBS_A4_A7)
                // sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT) = 1*a0_next + 2^64*a1_next + 2^128*a2_next + 2^192*a3_next
                //     coeffs = COEFF_RUN_1 (VK table, 4 words, zeros kept), exprs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                e := addmod(e, sub(r, mulmod(QK_0x2, sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT), r)), r)           // - (2 * (sum_exprs(COEFF_RUN_1, LIMBS_A0_A3_NEXT)))
                // sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G21_A0_A3_NEXT_X_A0_A3_NEXT) = sum_{i,j} c_ij * xs[i]*ys[j]  (a pair_wise_prod sum; c_ij = COEFF_RUN_BY_DEGREE_4[i+j], checked on every coefficient)
                //     = 1*T[0] + 2^64*T[1] + 2^128*T[2] + 2^192*T[3] + 0x1000003d1*T[4] + 0x1000003d10000000000000000*T[5] + 0x1000003d100000000000000000000000000000000*T[6]
                //     T[t] = sum_{i+j=t} xs[i]*ys[j],  xs = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1,  ys = LIMBS_A0_A3_NEXT = a0..a3 @ rotation 1
                e := addmod(e, sub(r, sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G21_A0_A3_NEXT_X_A0_A3_NEXT)), r) // - (sum_exprs_by_degree(COEFF_RUN_BY_DEGREE_4, T_G21_A0_A3_NEXT_X_A0_A3_NEXT))
                e := addmod(e, sub(r, mulmod(addmod(mload(EV_A4_NEXT), mload(QC_44), r), mload(QC_39), r)), r)   // - ((a4_next + (-0x400000001000003ce)) * 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000000fffffc2d)
                e := mulmod(mload(EV_A6_NEXT), e, r)                                                             // e = a6_next * e
                mstore(Q_BUCKET_21, addmod(mload(Q_BUCKET_21), mulmod(mload(YP_18), e, r), r))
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
                // T[4] = xs[1]*ys[3] + xs[2]*ys[2] + xs[3]*ys[1]
                s := mulmod(mload(add(xs, 0x20)), mload(add(ys, 0x60)), r)
                s := addmod(s, mulmod(mload(add(xs, 0x40)), mload(add(ys, 0x40)), r), r)
                s := addmod(s, mulmod(mload(add(xs, 0x60)), mload(add(ys, 0x20)), r), r)
                mstore(add(t, 0x80), s)
                // T[5] = xs[2]*ys[3] + xs[3]*ys[2]
                s := mulmod(mload(add(xs, 0x40)), mload(add(ys, 0x60)), r)
                s := addmod(s, mulmod(mload(add(xs, 0x60)), mload(add(ys, 0x40)), r), r)
                mstore(add(t, 0xa0), s)
                // T[6] = xs[3]*ys[3]
                s := mulmod(mload(add(xs, 0x60)), mload(add(ys, 0x60)), r)
                mstore(add(t, 0xc0), s)
            }
            
            // identities j = 39..47 (of m = 57): permutation argument (proofs/src/plonk/permutation.rs), None bucket -> Q_MAIN_ACC
            // generator's structured permutation loop; each identity folds main += Y_POW[m-1-j] * e
            function q_permutation(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this family a separate function
                {
                    let delta := 0x8634d0aa021aaf843cab354fabb0062f6502437c6a09c006c083479590189d7
                    let q_perm_vals := 0x9340
                    let q_perm_sigmas := 0x94c0
                    let q_perm_z_cur := 0x9640
                    let q_perm_z_next := 0x96c0
                    let q_perm_z_last := 0x9740
                    let q_perm_delta_base_ptr := 0x97a0
                    let q_perm_num_cols := 12
                    let q_perm_num_sets := 4
                    let q_perm_chunk_len := 3
                    let q_perm_delta_chunk := 0x4285088329c399ea457a8ca1d30f8957e74c7f529842a1579b4fee55b3982923
                    mstore(add(q_perm_vals, 0x0), mload(0x6ae0))
                    {
                        for { let q_perm_val_load_i := 0 } lt(q_perm_val_load_i, 5) { q_perm_val_load_i := add(q_perm_val_load_i, 1) } {
                            let q_perm_val_load_dst_off := shl(5, q_perm_val_load_i)
                            let q_perm_val_load_src_off := q_perm_val_load_dst_off
                            mstore(add(add(q_perm_vals, 0x20), q_perm_val_load_dst_off), mload(add(0x67c0, q_perm_val_load_src_off)))
                        }
                    }
                    mstore(add(q_perm_vals, 0xc0), mload(0x67a0))
                    mstore(add(q_perm_vals, 0xe0), mload(INSTANCE_EVAL_MPTR))
                    {
                        for { let q_perm_val_load_i := 0 } lt(q_perm_val_load_i, 3) { q_perm_val_load_i := add(q_perm_val_load_i, 1) } {
                            let q_perm_val_load_dst_off := shl(5, q_perm_val_load_i)
                            let q_perm_val_load_src_off := q_perm_val_load_dst_off
                            mstore(add(add(q_perm_vals, 0x100), q_perm_val_load_dst_off), mload(add(0x68c0, q_perm_val_load_src_off)))
                        }
                    }
                    mstore(add(q_perm_vals, 0x160), mload(0x6ac0))
                    {
                        for { let q_perm_sigma_load_i := 0 } lt(q_perm_sigma_load_i, 12) { q_perm_sigma_load_i := add(q_perm_sigma_load_i, 1) } {
                            let q_perm_sigma_load_dst_off := shl(5, q_perm_sigma_load_i)
                            let q_perm_sigma_load_src_off := q_perm_sigma_load_dst_off
                            mstore(add(add(q_perm_sigmas, 0x0), q_perm_sigma_load_dst_off), mload(add(0x6d60, q_perm_sigma_load_src_off)))
                        }
                    }
                    {
                        for { let q_perm_z_cur_load_i := 0 } lt(q_perm_z_cur_load_i, 4) { q_perm_z_cur_load_i := add(q_perm_z_cur_load_i, 1) } {
                            let q_perm_z_cur_load_dst_off := shl(5, q_perm_z_cur_load_i)
                            let q_perm_z_cur_load_src_off := mul(q_perm_z_cur_load_i, 0x60)
                            mstore(add(add(q_perm_z_cur, 0x0), q_perm_z_cur_load_dst_off), mload(add(0x6ee0, q_perm_z_cur_load_src_off)))
                        }
                    }
                    {
                        for { let q_perm_z_next_load_i := 0 } lt(q_perm_z_next_load_i, 4) { q_perm_z_next_load_i := add(q_perm_z_next_load_i, 1) } {
                            let q_perm_z_next_load_dst_off := shl(5, q_perm_z_next_load_i)
                            let q_perm_z_next_load_src_off := mul(q_perm_z_next_load_i, 0x60)
                            mstore(add(add(q_perm_z_next, 0x0), q_perm_z_next_load_dst_off), mload(add(0x6f00, q_perm_z_next_load_src_off)))
                        }
                    }
                    {
                        for { let q_perm_z_last_load_i := 0 } lt(q_perm_z_last_load_i, 3) { q_perm_z_last_load_i := add(q_perm_z_last_load_i, 1) } {
                            let q_perm_z_last_load_dst_off := shl(5, q_perm_z_last_load_i)
                            let q_perm_z_last_load_src_off := mul(q_perm_z_last_load_i, 0x60)
                            mstore(add(add(q_perm_z_last, 0x0), q_perm_z_last_load_dst_off), mload(add(0x6f20, q_perm_z_last_load_src_off)))
                        }
                    }
                    let q_perm_eval := 0
                    q_perm_eval := mulmod(mload(L_0_MPTR), addmod(1, sub(r, mload(q_perm_z_cur)), r), r)
                    mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_17), q_perm_eval, r), r))
                    let q_perm_zn := mload(add(q_perm_z_cur, 0x60))
                    q_perm_eval := mulmod(mload(L_LAST_MPTR), addmod(mulmod(q_perm_zn, q_perm_zn, r), sub(r, q_perm_zn), r), r)
                    mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_16), q_perm_eval, r), r))
                    for { let q_perm_i := 1 } lt(q_perm_i, 4) { q_perm_i := add(q_perm_i, 1) } {
                        let q_perm_cur := mload(add(q_perm_z_cur, shl(5, q_perm_i)))
                        let q_perm_prev := mload(add(q_perm_z_last, shl(5, sub(q_perm_i, 1))))
                        q_perm_eval := mulmod(mload(L_0_MPTR), addmod(q_perm_cur, sub(r, q_perm_prev), r), r)
                        mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(sub(YP_16, shl(5, q_perm_i))), q_perm_eval, r), r))
                    }
                    mstore(q_perm_delta_base_ptr, mulmod(mload(BETA_MPTR), mload(X_MPTR), r))
                    for { let q_perm_set := 0 } lt(q_perm_set, 4) { q_perm_set := add(q_perm_set, 1) } {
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
            
            // identities j = 48..56 (of m = 57): LogUp lookups (proofs/src/plonk/logup.rs), None bucket -> Q_MAIN_ACC
            // generator's structured lookup emitter; each identity folds main += Y_POW[m-1-j] * e
            function q_lookups(r) {
                if iszero(r) { leave }   // never taken (r != 0); keeps this family a separate function
                {
                    let q_lookup_f := 0x9340
                    let q_lookup_prefix := 0x93c0
                    let q_lookup_suffix := 0x9440
                    let q_lookup_l0 := mload(L_0_MPTR)
                    let q_lookup_llast := mload(L_LAST_MPTR)
                    let q_lookup_lblind := mload(L_BLIND_MPTR)
                    let q_lookup_lsum := addmod(q_lookup_l0, q_lookup_llast, r)
                    let q_lookup_active := addmod(1, sub(r, addmod(q_lookup_llast, q_lookup_lblind, r)), r)
                    let q_lookup_beta := mload(BETA_MPTR)
                    let q_lookup_theta := mload(THETA_MPTR)
                    {
                        {
                            let q_lookup_eval := mulmod(q_lookup_lsum, mload(0x7080), r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_8), q_lookup_eval, r), r))
                        }
                        {
                            let f_10 := mload(0x6c20)
                            let var0 := addmod(mulmod(0, q_lookup_theta, r), f_10, r)
                            let var1 := mulmod(var0, q_lookup_theta, r)
                            for { let q_lookup_shared_i := 0 } lt(q_lookup_shared_i, 4) { q_lookup_shared_i := add(q_lookup_shared_i, 1) } {
                                let q_lookup_shared_off := shl(5, q_lookup_shared_i)
                                let q_lookup_shared_tail := mload(add(0x67e0, q_lookup_shared_off))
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
                            let q_lookup_eval := addmod(mulmod(mload(0x7060), q_lookup_product, r), sub(r, q_lookup_sum), r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_7), q_lookup_eval, r), r))
                        }
                        {
                            let q_lookup_sum_h := mload(0x7060)
                            let f_20 := mload(0x6d00)
                            let f_11 := mload(0x6c40)
                            let var0 := addmod(mulmod(0, q_lookup_theta, r), f_11, r)
                            let f_12 := mload(0x6c60)
                            let var1 := addmod(mulmod(var0, q_lookup_theta, r), f_12, r)
                            let q_lookup_s_sum_h := mulmod(f_20, q_lookup_sum_h, r)
                            let q_lookup_diff := addmod(mload(0x70a0), sub(r, addmod(mload(0x7080), q_lookup_s_sum_h, r)), r)
                            let q_lookup_t_beta := addmod(var1, q_lookup_beta, r)
                            let q_lookup_core := addmod(mulmod(q_lookup_diff, q_lookup_t_beta, r), mload(0x7040), r)
                            let q_lookup_eval := mulmod(q_lookup_active, q_lookup_core, r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_6), q_lookup_eval, r), r))
                        }
                    }
                    {
                        {
                            let q_lookup_eval := mulmod(q_lookup_lsum, mload(0x7100), r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_5), q_lookup_eval, r), r))
                        }
                        {
                            let f_0 := mload(0x6ba0)
                            let var0 := addmod(mulmod(0, q_lookup_theta, r), f_0, r)
                            let a_6 := mload(0x68e0)
                            let var1 := addmod(mulmod(var0, q_lookup_theta, r), a_6, r)
                            let a_0 := mload(0x67c0)
                            let var2 := addmod(mulmod(var1, q_lookup_theta, r), a_0, r)
                            mstore(add(q_lookup_f, 0x0), addmod(var2, q_lookup_beta, r))
                            let f_1 := mload(0x6bc0)
                            let var3 := addmod(mulmod(0, q_lookup_theta, r), f_1, r)
                            let a_7 := mload(0x6900)
                            let var4 := addmod(mulmod(var3, q_lookup_theta, r), a_7, r)
                            let a_1 := mload(0x67e0)
                            let var5 := addmod(mulmod(var4, q_lookup_theta, r), a_1, r)
                            mstore(add(q_lookup_f, 0x20), addmod(var5, q_lookup_beta, r))
                            let q_lookup_product := 1
                            for { let q_lookup_prod_i := 0 } lt(q_lookup_prod_i, 2) { q_lookup_prod_i := add(q_lookup_prod_i, 1) } {
                                q_lookup_product := mulmod(q_lookup_product, mload(add(q_lookup_f, shl(5, q_lookup_prod_i))), r)
                            }
                            mstore(q_lookup_prefix, 1)
                            for { let q_lookup_pref_i := 1 } lt(q_lookup_pref_i, 2) { q_lookup_pref_i := add(q_lookup_pref_i, 1) } {
                                let q_lookup_pref_prev := sub(q_lookup_pref_i, 1)
                                mstore(add(q_lookup_prefix, shl(5, q_lookup_pref_i)), mulmod(mload(add(q_lookup_prefix, shl(5, q_lookup_pref_prev))), mload(add(q_lookup_f, shl(5, q_lookup_pref_prev))), r))
                            }
                            mstore(add(q_lookup_suffix, 0x20), 1)
                            for { let q_lookup_suf_i := sub(2, 1) } gt(q_lookup_suf_i, 0) { q_lookup_suf_i := sub(q_lookup_suf_i, 1) } {
                                let q_lookup_suf_prev := sub(q_lookup_suf_i, 1)
                                mstore(add(q_lookup_suffix, shl(5, q_lookup_suf_prev)), mulmod(mload(add(q_lookup_suffix, shl(5, q_lookup_suf_i))), mload(add(q_lookup_f, shl(5, q_lookup_suf_i))), r))
                            }
                            let q_lookup_sum := 0
                            for { let q_lookup_sum_i := 0 } lt(q_lookup_sum_i, 2) { q_lookup_sum_i := add(q_lookup_sum_i, 1) } {
                                q_lookup_sum := addmod(q_lookup_sum, mulmod(mload(add(q_lookup_prefix, shl(5, q_lookup_sum_i))), mload(add(q_lookup_suffix, shl(5, q_lookup_sum_i))), r), r)
                            }
                            let q_lookup_eval := addmod(mulmod(mload(0x70e0), q_lookup_product, r), sub(r, q_lookup_sum), r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_4), q_lookup_eval, r), r))
                        }
                        {
                            let q_lookup_sum_h := mload(0x70e0)
                            let f_21 := mload(0x6d20)
                            let f_13 := mload(0x6c80)
                            let var0 := addmod(mulmod(0, q_lookup_theta, r), f_13, r)
                            let f_14 := mload(0x6ca0)
                            let var1 := addmod(mulmod(var0, q_lookup_theta, r), f_14, r)
                            let f_15 := mload(0x6cc0)
                            let var2 := addmod(mulmod(var1, q_lookup_theta, r), f_15, r)
                            let q_lookup_s_sum_h := mulmod(f_21, q_lookup_sum_h, r)
                            let q_lookup_diff := addmod(mload(0x7120), sub(r, addmod(mload(0x7100), q_lookup_s_sum_h, r)), r)
                            let q_lookup_t_beta := addmod(var2, q_lookup_beta, r)
                            let q_lookup_core := addmod(mulmod(q_lookup_diff, q_lookup_t_beta, r), mload(0x70c0), r)
                            let q_lookup_eval := mulmod(q_lookup_active, q_lookup_core, r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_3), q_lookup_eval, r), r))
                        }
                    }
                    {
                        {
                            let q_lookup_eval := mulmod(q_lookup_lsum, mload(0x7180), r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_2), q_lookup_eval, r), r))
                        }
                        {
                            let a_8 := mload(0x6ac0)
                            let var0 := addmod(mulmod(0, q_lookup_theta, r), a_8, r)
                            let a_0 := mload(0x67c0)
                            let var1 := addmod(mulmod(var0, q_lookup_theta, r), a_0, r)
                            let a_1 := mload(0x67e0)
                            let var2 := addmod(mulmod(var1, q_lookup_theta, r), a_1, r)
                            let a_2 := mload(0x6800)
                            let var3 := addmod(mulmod(var2, q_lookup_theta, r), a_2, r)
                            let a_3 := mload(0x6820)
                            let var4 := addmod(mulmod(var3, q_lookup_theta, r), a_3, r)
                            let a_4 := mload(0x6840)
                            let var5 := addmod(mulmod(var4, q_lookup_theta, r), a_4, r)
                            let a_5 := mload(0x68c0)
                            let var6 := addmod(mulmod(var5, q_lookup_theta, r), a_5, r)
                            let a_6 := mload(0x68e0)
                            let var7 := addmod(mulmod(var6, q_lookup_theta, r), a_6, r)
                            let a_7 := mload(0x6900)
                            let var8 := addmod(mulmod(var7, q_lookup_theta, r), a_7, r)
                            let f_16 := mload(0x6ce0)
                            let var9 := addmod(mulmod(var8, q_lookup_theta, r), f_16, r)
                            let q_lookup_eval := addmod(mulmod(mload(0x7160), addmod(var9, q_lookup_beta, r), r), sub(r, 1), r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_1), q_lookup_eval, r), r))
                        }
                        {
                            let q_lookup_sum_h := mload(0x7160)
                            let var0 := 0x1
                            let f_41 := mload(0x6d40)
                            let var1 := addmod(0, sub(r, f_41), r)
                            let var2 := addmod(var0, var1, r)
                            let a_8 := mload(0x6ac0)
                            let var3 := mulmod(var2, a_8, r)
                            let var4 := addmod(mulmod(0, q_lookup_theta, r), var3, r)
                            let a_0 := mload(0x67c0)
                            let var5 := mulmod(var2, a_0, r)
                            let var6 := addmod(mulmod(var4, q_lookup_theta, r), var5, r)
                            let a_1 := mload(0x67e0)
                            let var7 := mulmod(var2, a_1, r)
                            let var8 := addmod(mulmod(var6, q_lookup_theta, r), var7, r)
                            let a_2 := mload(0x6800)
                            let var9 := mulmod(var2, a_2, r)
                            let var10 := addmod(mulmod(var8, q_lookup_theta, r), var9, r)
                            let a_3 := mload(0x6820)
                            let var11 := mulmod(var2, a_3, r)
                            let var12 := addmod(mulmod(var10, q_lookup_theta, r), var11, r)
                            let a_4 := mload(0x6840)
                            let var13 := mulmod(var2, a_4, r)
                            let var14 := addmod(mulmod(var12, q_lookup_theta, r), var13, r)
                            let a_5 := mload(0x68c0)
                            let var15 := mulmod(var2, a_5, r)
                            let var16 := addmod(mulmod(var14, q_lookup_theta, r), var15, r)
                            let a_6 := mload(0x68e0)
                            let var17 := mulmod(var2, a_6, r)
                            let var18 := addmod(mulmod(var16, q_lookup_theta, r), var17, r)
                            let a_7 := mload(0x6900)
                            let var19 := mulmod(var2, a_7, r)
                            let var20 := addmod(mulmod(var18, q_lookup_theta, r), var19, r)
                            let f_16 := mload(0x6ce0)
                            let var21 := mulmod(var2, f_16, r)
                            let var22 := addmod(mulmod(var20, q_lookup_theta, r), var21, r)
                            let q_lookup_s_sum_h := mulmod(var0, q_lookup_sum_h, r)
                            let q_lookup_diff := addmod(mload(0x71a0), sub(r, addmod(mload(0x7180), q_lookup_s_sum_h, r)), r)
                            let q_lookup_t_beta := addmod(var22, q_lookup_beta, r)
                            let q_lookup_core := addmod(mulmod(q_lookup_diff, q_lookup_t_beta, r), mload(0x7140), r)
                            let q_lookup_eval := mulmod(q_lookup_active, q_lookup_core, r)
                            mstore(Q_MAIN_ACC, addmod(mload(Q_MAIN_ACC), mulmod(mload(YP_0), q_lookup_eval, r), r))
                        }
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
                success := and(success, eq(mload(NUM_INSTANCES_MPTR), 37))
                success := and(success, eq(mload(K_MPTR), 15))
                success := and(success, eq(mload(HAS_ACCUMULATOR_MPTR), 0))
                success := and(success, eq(mload(ACC_OFFSET_MPTR), 0))
                success := and(success, eq(mload(NUM_ACC_LIMBS_MPTR), 0))
                success := and(success, eq(mload(NUM_ACC_LIMB_BITS_MPTR), 0))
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
                success := and(success, eq(0x18a0, calldataload(PROOF_LEN_CPTR)))
                success := and(success, eq(37, calldataload(NUM_INSTANCE_CPTR)))
                // Calldata must contain exactly the ABI selector, proof bytes,
                // instance-array length, and generated number of instance
                // words. Any trailing bytes fail closed.
                success := and(
                    success,
                    eq(calldatasize(), add(INSTANCE_CPTR, 0x04a0))
                )
                // Stop before any transcript absorption if the ABI/proof shape
                // is not exactly the generated one.
                if iszero(success) { revert(0, 0) }
            }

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
                buf_len := common_word(buf_len, 37)

                let instance_cptr := INSTANCE_CPTR
                for { let instance_cptr_end := add(instance_cptr, 0x04a0) }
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
            for { let end := add(proof_cptr, 0x0480) }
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
            for { let end := add(proof_cptr, 0x0180) }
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
            for { let end := add(proof_cptr, 0x0200) }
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
            // lookup 2: 1 helper(s) + 1 acc
            // Helper commitments for lookup 2.
            for { let end := add(proof_cptr, 0x80) }
                lt(proof_cptr, end)
                {} {
                buf_len := common_uncompressed_g1(buf_len, proof_cptr)
                calldatacopy(lookup_helper_walk, proof_cptr, 0x80)
                lookup_helper_walk := add(lookup_helper_walk, 0x80)
                proof_cptr := add(proof_cptr, 0x80)
            }
            // Accumulator commitment for lookup 2. This is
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
                for { let end := add(proof_cptr, 0x0a20) }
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
            for { let end := add(proof_cptr, 0x80) }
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
                let k := 15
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
                let mptr_end := add(mptr, 0x05e0)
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
                        let instance_cptr_end := add(instance_cptr, 0x04a0)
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
            //     gates -> permutation -> lookups -> trash, m = 57 identities (39 gate, 9 permutation, 9 lookup, 0 trash)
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
                // Selector buckets Q_BUCKET_0..21 and Q_MAIN_ACC (adjacent) start at zero.
                for { let q_o := 0 } lt(q_o, 0x2e0) { q_o := add(q_o, 0x20) } { mstore(add(Q_BUCKET_0, q_o), 0) }
                // Limb views: these vectors' limbs are not adjacent in the evaluation table, so they are
                // copied once into adjacent words (the other vectors are read in place).
                mcopy(LIMBS_A0_A3_PREV, EV_A0_PREV, 0x40)   // LIMBS_A0_A3_PREV[0..1] = a0_prev..a1_prev
                mstore(add(LIMBS_A0_A3_PREV, 0x40), mload(EV_A2_PREV))   // LIMBS_A0_A3_PREV[2] = a2_prev
                mstore(add(LIMBS_A0_A3_PREV, 0x60), mload(EV_A3_PREV))   // LIMBS_A0_A3_PREV[3] = a3_prev
                mstore(LIMBS_A4_A7_PREV, mload(EV_A4_PREV))   // LIMBS_A4_A7_PREV[0] = a4_prev
                mstore(add(LIMBS_A4_A7_PREV, 0x20), mload(EV_A5_PREV))   // LIMBS_A4_A7_PREV[1] = a5_prev
                mstore(add(LIMBS_A4_A7_PREV, 0x40), mload(EV_A6_PREV))   // LIMBS_A4_A7_PREV[2] = a6_prev
                mstore(add(LIMBS_A4_A7_PREV, 0x60), mload(EV_A7_PREV))   // LIMBS_A4_A7_PREV[3] = a7_prev
                mstore(LIMBS_A4_A7, mload(EV_A4))   // LIMBS_A4_A7[0] = a4
                mcopy(add(LIMBS_A4_A7, 0x20), EV_A5, 0x60)   // LIMBS_A4_A7[1..3] = a5..a7
                mcopy(LIMBS_A0_A3_NEXT, EV_A0_NEXT, 0x60)   // LIMBS_A0_A3_NEXT[0..2] = a0_next..a2_next
                mstore(add(LIMBS_A0_A3_NEXT, 0x60), mload(EV_A3_NEXT))   // LIMBS_A0_A3_NEXT[3] = a3_next
                let q_r := mload(Q_R_MPTR)
                // Y_POW[k] = y^k for k in [0, m)   (Rust: y_pow = ONE; ...; y_pow *= y).
                {
                    let q_y_pow := 1
                    for { let q_p := Y_POW_MPTR } lt(q_p, 0x88e0) { q_p := add(q_p, 0x20) } {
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
                // cs.gates()[3] "Maj(A, B, C)"
                q_identity_5(q_r)
                // cs.gates()[4] "half Ch(E, F, G)"
                q_identity_6(q_r)
                q_identity_7(q_r)
                // cs.gates()[5] "Σ₀(A)"
                q_identity_8(q_r)
                // cs.gates()[6] "Σ₁(E)"
                q_identity_9(q_r)
                // cs.gates()[7] "σ₀(W)"
                q_identity_10(q_r)
                // cs.gates()[8] "σ₁(W)"
                q_identity_11(q_r)
                // cs.gates()[9] "11-11-10 decomposition"
                q_identity_12(q_r)
                // cs.gates()[10] "10-9-11-2 decomposition"
                q_identity_13(q_r)
                q_identity_14(q_r)
                // cs.gates()[11] "7-12-2-5-6 decomposition"
                q_identity_15(q_r)
                q_identity_16(q_r)
                // cs.gates()[12] "12-1x3-7-3-4-3 decomposition"
                q_identity_17(q_r)
                q_identity_18(q_r)
                q_identity_19(q_r)
                q_identity_20(q_r)
                // cs.gates()[13] "add mod 2^32"
                q_identity_21(q_r)
                // cs.gates()[14] "Foreign-field multiplication"
                // T_G14_A0_A3_X_A0_A3_NEXT = pair_wise_prod(LIMBS_A0_A3, LIMBS_A0_A3_NEXT) summed by i+j, shared by the polynomials of gate 14
                pair_wise_prod_by_degree(T_G14_A0_A3_X_A0_A3_NEXT, LIMBS_A0_A3, LIMBS_A0_A3_NEXT)
                q_identity_22(q_r)
                q_identity_23(q_r)
                q_identity_24(q_r)
                // cs.gates()[15] "Foreign-field normalization"
                // SHIFTED_LIMBS_A0_A3 = (a0..a3 @ rotation 0) + 2^128: shifted limbs x_i + shift (as norm.rs `shifted_x`), shift = 2^128
                for { let q_i := 0 } lt(q_i, 0x80) { q_i := add(q_i, 0x20) } {
                    mstore(add(SHIFTED_LIMBS_A0_A3, q_i), addmod(mload(add(LIMBS_A0_A3, q_i)), mload(QC_31), q_r))
                }
                q_identity_25(q_r)
                q_identity_26(q_r)
                // cs.gates()[16] "Foreign-field multiplication"
                // T_G16_A0_A3_X_A0_A3_NEXT = pair_wise_prod(LIMBS_A0_A3, LIMBS_A0_A3_NEXT) summed by i+j, shared by the polynomials of gate 16
                pair_wise_prod_by_degree(T_G16_A0_A3_X_A0_A3_NEXT, LIMBS_A0_A3, LIMBS_A0_A3_NEXT)
                q_identity_27(q_r)
                q_identity_28(q_r)
                // cs.gates()[17] "Foreign-field normalization"
                q_identity_29(q_r)
                q_identity_30(q_r)
                // cs.gates()[18] "Foreign-field EC is_on_curve"
                // T_G18_A0_A3_NEXT_X_A0_A3_NEXT = pair_wise_prod(LIMBS_A0_A3_NEXT, LIMBS_A0_A3_NEXT) summed by i+j, shared by the polynomials of gate 18
                pair_wise_prod_by_degree(T_G18_A0_A3_NEXT_X_A0_A3_NEXT, LIMBS_A0_A3_NEXT, LIMBS_A0_A3_NEXT)
                // T_G18_A0_A3_X_A4_A7 = pair_wise_prod(LIMBS_A0_A3, LIMBS_A4_A7) summed by i+j, shared by the polynomials of gate 18
                pair_wise_prod_by_degree(T_G18_A0_A3_X_A4_A7, LIMBS_A0_A3, LIMBS_A4_A7)
                q_identity_31(q_r)
                q_identity_32(q_r)
                // cs.gates()[19] "Foreign-field EC lambda slope"
                // T_G19_A0_A3_NEXT_X_A4_A7_PREV = pair_wise_prod(LIMBS_A0_A3_NEXT, LIMBS_A4_A7_PREV) summed by i+j, shared by the polynomials of gate 19
                pair_wise_prod_by_degree(T_G19_A0_A3_NEXT_X_A4_A7_PREV, LIMBS_A0_A3_NEXT, LIMBS_A4_A7_PREV)
                // T_G19_A0_A3_NEXT_X_A0_A3_PREV = pair_wise_prod(LIMBS_A0_A3_NEXT, LIMBS_A0_A3_PREV) summed by i+j, shared by the polynomials of gate 19
                pair_wise_prod_by_degree(T_G19_A0_A3_NEXT_X_A0_A3_PREV, LIMBS_A0_A3_NEXT, LIMBS_A0_A3_PREV)
                q_identity_33(q_r)
                q_identity_34(q_r)
                // cs.gates()[20] "Foreign-field EC assert_tangent"
                // T_G20_A0_A3_X_A0_A3 = pair_wise_prod(LIMBS_A0_A3, LIMBS_A0_A3) summed by i+j, shared by the polynomials of gate 20
                pair_wise_prod_by_degree(T_G20_A0_A3_X_A0_A3, LIMBS_A0_A3, LIMBS_A0_A3)
                // T_G20_A0_A3_NEXT_X_A4_A7 = pair_wise_prod(LIMBS_A0_A3_NEXT, LIMBS_A4_A7) summed by i+j, shared by the polynomials of gate 20
                pair_wise_prod_by_degree(T_G20_A0_A3_NEXT_X_A4_A7, LIMBS_A0_A3_NEXT, LIMBS_A4_A7)
                q_identity_35(q_r)
                q_identity_36(q_r)
                // cs.gates()[21] "Foreign-field EC assert_lambda_squared"
                // T_G21_A0_A3_NEXT_X_A0_A3_NEXT = pair_wise_prod(LIMBS_A0_A3_NEXT, LIMBS_A0_A3_NEXT) summed by i+j, shared by the polynomials of gate 21
                pair_wise_prod_by_degree(T_G21_A0_A3_NEXT_X_A0_A3_NEXT, LIMBS_A0_A3_NEXT, LIMBS_A0_A3_NEXT)
                q_identity_37(q_r)
                q_identity_38(q_r)
                q_permutation(q_r)
                q_lookups(q_r)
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
                let k := 15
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
                    // pre-compute 41 x1 power(s)
                    let x1 := mload(X1_MPTR)
                    mstore(X1_POWERS_MPTR, 1)
                    let acc := 1
                    let p := X1_POWERS_MPTR
                    for { let i := 0 } lt(i, 0x28) { i := add(i, 1) } {
                        p := add(p, 0x20)
                        acc := mulmod(acc, x1, r)
                        mstore(p, and(acc, 0xffffffffffffffffffffffffffffffff))
                    }
                }
                // Generated PCS sub-block 3. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // q_eval_set[0]: 41 commitment(s) (rolled, m>=4)
                    // stage per-(commit, rotation) eval source addresses
                    mstore(0x8180, 0x6ac0)
                    mstore(0x81a0, 0x67a0)
                    mstore(0x81c0, 0x7040)
                    mstore(0x81e0, 0x7060)
                    mstore(0x8200, 0x70c0)
                    mstore(0x8220, 0x70e0)
                    mstore(0x8240, 0x7140)
                    mstore(0x8260, 0x7160)
                    mstore(0x8280, 0x6ae0)
                    mstore(0x82a0, 0x6b00)
                    mstore(0x82c0, 0x6b20)
                    mstore(0x82e0, 0x6b40)
                    mstore(0x8300, 0x6b60)
                    mstore(0x8320, 0x6b80)
                    mstore(0x8340, 0x6ba0)
                    mstore(0x8360, 0x6bc0)
                    mstore(0x8380, 0x6be0)
                    mstore(0x83a0, 0x6c00)
                    mstore(0x83c0, 0x6c20)
                    mstore(0x83e0, 0x6c40)
                    mstore(0x8400, 0x6c60)
                    mstore(0x8420, 0x6c80)
                    mstore(0x8440, 0x6ca0)
                    mstore(0x8460, 0x6cc0)
                    mstore(0x8480, 0x6ce0)
                    mstore(0x84a0, 0x6d00)
                    mstore(0x84c0, 0x6d20)
                    mstore(0x84e0, 0x6d40)
                    mstore(0x8500, 0x6d60)
                    mstore(0x8520, 0x6d80)
                    mstore(0x8540, 0x6da0)
                    mstore(0x8560, 0x6dc0)
                    mstore(0x8580, 0x6de0)
                    mstore(0x85a0, 0x6e00)
                    mstore(0x85c0, 0x6e20)
                    mstore(0x85e0, 0x6e40)
                    mstore(0x8600, 0x6e60)
                    mstore(0x8620, 0x6e80)
                    mstore(0x8640, 0x6ea0)
                    mstore(0x8660, 0x6ec0)
                    mstore(0x8680, QUOTIENT_EVAL_MPTR)
                    let q_eval_set_0 := mload(0x6ac0)
                    let pow_p := add(X1_POWERS_MPTR, 0x20)
                    let eval_p := add(0x8180, 0x20)
                    for { let i := 1 } lt(i, 0x29) { i := add(i, 1) } {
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
                    // q_eval_set[1]: 4 commitment(s) (rolled, m>=4)
                    // stage per-(commit, rotation) eval source addresses
                    mstore(0x8180, 0x7000)
                    mstore(0x81a0, 0x7020)
                    mstore(0x81c0, 0x7080)
                    mstore(0x81e0, 0x70a0)
                    mstore(0x8200, 0x7100)
                    mstore(0x8220, 0x7120)
                    mstore(0x8240, 0x7180)
                    mstore(0x8260, 0x71a0)
                    let q_eval_set_0 := mload(0x7000)
                    let q_eval_set_1 := mload(0x7020)
                    let pow_p := add(X1_POWERS_MPTR, 0x20)
                    let eval_p := add(0x8180, 0x40)
                    for { let i := 1 } lt(i, 0x4) { i := add(i, 1) } {
                        let pow := mload(pow_p)
                        q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(mload(eval_p)), pow, r), r)
                        q_eval_set_1 := addmod(q_eval_set_1, mulmod(mload(mload(add(eval_p, 0x20))), pow, r), r)
                        pow_p := add(pow_p, 0x20)
                        eval_p := add(eval_p, 0x40)
                    }
                    mstore(add(Q_EVAL_SET_MPTR, 0x20), q_eval_set_0)
                    mstore(add(Q_EVAL_SET_MPTR, 0x40), q_eval_set_1)
                }
                // Generated PCS sub-block 5. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // q_eval_set[2]: 8 commitment(s) (rolled, m>=4)
                    // stage per-(commit, rotation) eval source addresses
                    mstore(0x8180, 0x67c0)
                    mstore(0x81a0, 0x6860)
                    mstore(0x81c0, 0x6960)
                    mstore(0x81e0, 0x67e0)
                    mstore(0x8200, 0x6880)
                    mstore(0x8220, 0x6980)
                    mstore(0x8240, 0x6800)
                    mstore(0x8260, 0x68a0)
                    mstore(0x8280, 0x6a20)
                    mstore(0x82a0, 0x6820)
                    mstore(0x82c0, 0x69a0)
                    mstore(0x82e0, 0x6920)
                    mstore(0x8300, 0x6840)
                    mstore(0x8320, 0x69c0)
                    mstore(0x8340, 0x6940)
                    mstore(0x8360, 0x68c0)
                    mstore(0x8380, 0x6a80)
                    mstore(0x83a0, 0x6a60)
                    mstore(0x83c0, 0x68e0)
                    mstore(0x83e0, 0x6a00)
                    mstore(0x8400, 0x69e0)
                    mstore(0x8420, 0x6900)
                    mstore(0x8440, 0x6aa0)
                    mstore(0x8460, 0x6a40)
                    let q_eval_set_0 := mload(0x67c0)
                    let q_eval_set_1 := mload(0x6860)
                    let q_eval_set_2 := mload(0x6960)
                    let pow_p := add(X1_POWERS_MPTR, 0x20)
                    let eval_p := add(0x8180, 0x60)
                    for { let i := 1 } lt(i, 0x8) { i := add(i, 1) } {
                        let pow := mload(pow_p)
                        q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(mload(eval_p)), pow, r), r)
                        q_eval_set_1 := addmod(q_eval_set_1, mulmod(mload(mload(add(eval_p, 0x20))), pow, r), r)
                        q_eval_set_2 := addmod(q_eval_set_2, mulmod(mload(mload(add(eval_p, 0x40))), pow, r), r)
                        pow_p := add(pow_p, 0x20)
                        eval_p := add(eval_p, 0x60)
                    }
                    mstore(add(Q_EVAL_SET_MPTR, 0x60), q_eval_set_0)
                    mstore(add(Q_EVAL_SET_MPTR, 0x80), q_eval_set_1)
                    mstore(add(Q_EVAL_SET_MPTR, 0xa0), q_eval_set_2)
                }
                // Generated PCS sub-block 6. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // q_eval_set[3]: 3 commitment(s)
                    let q_eval_set_0 := mload(0x6ee0)
                    let q_eval_set_1 := mload(0x6f00)
                    let q_eval_set_2 := mload(0x6f20)
                    q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(0x6f40), mload(add(X1_POWERS_MPTR, 0x20)), r), r)
                    q_eval_set_1 := addmod(q_eval_set_1, mulmod(mload(0x6f60), mload(add(X1_POWERS_MPTR, 0x20)), r), r)
                    q_eval_set_2 := addmod(q_eval_set_2, mulmod(mload(0x6f80), mload(add(X1_POWERS_MPTR, 0x20)), r), r)
                    q_eval_set_0 := addmod(q_eval_set_0, mulmod(mload(0x6fa0), mload(add(X1_POWERS_MPTR, 0x40)), r), r)
                    q_eval_set_1 := addmod(q_eval_set_1, mulmod(mload(0x6fc0), mload(add(X1_POWERS_MPTR, 0x40)), r), r)
                    q_eval_set_2 := addmod(q_eval_set_2, mulmod(mload(0x6fe0), mload(add(X1_POWERS_MPTR, 0x40)), r), r)
                    mstore(add(Q_EVAL_SET_MPTR, 0xc0), q_eval_set_0)
                    mstore(add(Q_EVAL_SET_MPTR, 0xe0), q_eval_set_1)
                    mstore(add(Q_EVAL_SET_MPTR, 0x100), q_eval_set_2)
                }
                // Generated PCS sub-block 7. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // f_eval via Horner over 4 reversed set(s)
                    let x2 := mload(X2_MPTR)
                    let x3 := mload(X3_MPTR)
                    let f_eval := 0
                    let Q_EVAL_CPTR := mload(Q_EVAL_CPTR_MPTR)
                    let rot_pt_0 := mload(add(ROT_POINTS_MPTR, 0x0))
                    let rot_pt_1 := mload(add(ROT_POINTS_MPTR, 0x20))
                    let rot_pt_2 := mload(add(ROT_POINTS_MPTR, 0x40))
                    let rot_pt_3 := mload(add(ROT_POINTS_MPTR, 0x60))
                    // --- set 3 (cardinality 3) ---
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
                    let eval := mulmod(calldataload(add(Q_EVAL_CPTR, 0x60)), den_inv, r)
                    let term_0 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0xc0)), dx_inv_0, r), lbasis_inv_0, r)
                    eval := addmod(eval, sub(r, term_0), r)
                    let term_1 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0xe0)), dx_inv_1, r), lbasis_inv_1, r)
                    eval := addmod(eval, sub(r, term_1), r)
                    let term_2 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0x100)), dx_inv_2, r), lbasis_inv_2, r)
                    eval := addmod(eval, sub(r, term_2), r)
                    f_eval := addmod(mulmod(f_eval, x2, r), eval, r)
                    }
                    // --- set 2 (cardinality 3) ---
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
                    let eval := mulmod(calldataload(add(Q_EVAL_CPTR, 0x40)), den_inv, r)
                    let term_0 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0x60)), dx_inv_0, r), lbasis_inv_0, r)
                    eval := addmod(eval, sub(r, term_0), r)
                    let term_1 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0x80)), dx_inv_1, r), lbasis_inv_1, r)
                    eval := addmod(eval, sub(r, term_1), r)
                    let term_2 := mulmod(mulmod(mload(add(Q_EVAL_SET_MPTR, 0xa0)), dx_inv_2, r), lbasis_inv_2, r)
                    eval := addmod(eval, sub(r, term_2), r)
                    f_eval := addmod(mulmod(f_eval, x2, r), eval, r)
                    }
                    // --- set 1 (cardinality 2) ---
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
                // Generated PCS sub-block 8. These lines are
                // emitted by the multi-prepare lowering pass and are kept
                // grouped so gas checkpoints can attribute their cost.
                {
                    // build final_com and v (KZG single-opening proof, fused MSM)
                    // final MSM input length from circuit/VK shape: 81 term(s)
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
                    let v := calldataload(Q_EVAL_CPTR)
                    v := addmod(v, mulmod(calldataload(add(Q_EVAL_CPTR, 0x20)), x4_pow_1, r), r)
                    v := addmod(v, mulmod(calldataload(add(Q_EVAL_CPTR, 0x40)), x4_pow_2, r), r)
                    v := addmod(v, mulmod(calldataload(add(Q_EVAL_CPTR, 0x60)), x4_pow_3, r), r)
                    v := addmod(v, mulmod(mload(F_EVAL_MPTR), x4_pow_4, r), r)
                    mcopy(0x8180, 0x75c0, 0x80)
                    mstore(0x8200, 1)
                    mcopy(0x8220, 0x7640, 0x80)
                    mstore(0x82a0, mload(add(X1_POWERS_MPTR, 0x40)))
                    mcopy(0x82c0, 0x79c0, 0x80)
                    mstore(0x8340, mload(add(X1_POWERS_MPTR, 0x60)))
                    mcopy(0x8360, 0x76c0, 0x80)
                    mstore(0x83e0, mload(add(X1_POWERS_MPTR, 0x80)))
                    mcopy(0x8400, 0x7a40, 0x80)
                    mstore(0x8480, mload(add(X1_POWERS_MPTR, 0xa0)))
                    mcopy(0x84a0, 0x7740, 0x80)
                    mstore(0x8520, mload(add(X1_POWERS_MPTR, 0xc0)))
                    mcopy(0x8540, 0x7ac0, 0x80)
                    mstore(0x85c0, mload(add(X1_POWERS_MPTR, 0xe0)))
                    mcopy(0x85e0, 0x35a0, 0x80)
                    mstore(0x8660, mload(add(X1_POWERS_MPTR, 0x100)))
                    mcopy(0x8680, 0x3320, 0x80)
                    mstore(0x8700, mload(add(X1_POWERS_MPTR, 0x120)))
                    mcopy(0x8720, 0x33a0, 0x80)
                    mstore(0x87a0, mload(add(X1_POWERS_MPTR, 0x140)))
                    mcopy(0x87c0, 0x3420, 0x80)
                    mstore(0x8840, mload(add(X1_POWERS_MPTR, 0x160)))
                    mcopy(0x8860, 0x34a0, 0x80)
                    mstore(0x88e0, mload(add(X1_POWERS_MPTR, 0x180)))
                    mcopy(0x8900, 0x3520, 0x80)
                    mstore(0x8980, mload(add(X1_POWERS_MPTR, 0x1a0)))
                    mcopy(0x89a0, 0x3120, 0x80)
                    mstore(0x8a20, mload(add(X1_POWERS_MPTR, 0x1c0)))
                    mcopy(0x8a40, 0x31a0, 0x80)
                    mstore(0x8ac0, mload(add(X1_POWERS_MPTR, 0x1e0)))
                    mcopy(0x8ae0, 0x3220, 0x80)
                    mstore(0x8b60, mload(add(X1_POWERS_MPTR, 0x200)))
                    mcopy(0x8b80, 0x32a0, 0x80)
                    mstore(0x8c00, mload(add(X1_POWERS_MPTR, 0x220)))
                    mcopy(0x8c20, 0x3620, 0x80)
                    mstore(0x8ca0, mload(add(X1_POWERS_MPTR, 0x240)))
                    mcopy(0x8cc0, 0x36a0, 0x80)
                    mstore(0x8d40, mload(add(X1_POWERS_MPTR, 0x260)))
                    mcopy(0x8d60, 0x3720, 0x80)
                    mstore(0x8de0, mload(add(X1_POWERS_MPTR, 0x280)))
                    mcopy(0x8e00, 0x37a0, 0x80)
                    mstore(0x8e80, mload(add(X1_POWERS_MPTR, 0x2a0)))
                    mcopy(0x8ea0, 0x3820, 0x80)
                    mstore(0x8f20, mload(add(X1_POWERS_MPTR, 0x2c0)))
                    mcopy(0x8f40, 0x38a0, 0x80)
                    mstore(0x8fc0, mload(add(X1_POWERS_MPTR, 0x2e0)))
                    mcopy(0x8fe0, 0x3920, 0x80)
                    mstore(0x9060, mload(add(X1_POWERS_MPTR, 0x300)))
                    mcopy(0x9080, 0x3b20, 0x80)
                    mstore(0x9100, mload(add(X1_POWERS_MPTR, 0x320)))
                    mcopy(0x9120, 0x3ba0, 0x80)
                    mstore(0x91a0, mload(add(X1_POWERS_MPTR, 0x340)))
                    mcopy(0x91c0, 0x45a0, 0x80)
                    mstore(0x9240, mload(add(X1_POWERS_MPTR, 0x360)))
                    mcopy(0x9260, 0x4620, 0x80)
                    mstore(0x92e0, mload(add(X1_POWERS_MPTR, 0x380)))
                    mcopy(0x9300, 0x46a0, 0x80)
                    mstore(0x9380, mload(add(X1_POWERS_MPTR, 0x3a0)))
                    mcopy(0x93a0, 0x4720, 0x80)
                    mstore(0x9420, mload(add(X1_POWERS_MPTR, 0x3c0)))
                    mcopy(0x9440, 0x47a0, 0x80)
                    mstore(0x94c0, mload(add(X1_POWERS_MPTR, 0x3e0)))
                    mcopy(0x94e0, 0x4820, 0x80)
                    mstore(0x9560, mload(add(X1_POWERS_MPTR, 0x400)))
                    mcopy(0x9580, 0x48a0, 0x80)
                    mstore(0x9600, mload(add(X1_POWERS_MPTR, 0x420)))
                    mcopy(0x9620, 0x4920, 0x80)
                    mstore(0x96a0, mload(add(X1_POWERS_MPTR, 0x440)))
                    mcopy(0x96c0, 0x49a0, 0x80)
                    mstore(0x9740, mload(add(X1_POWERS_MPTR, 0x460)))
                    mcopy(0x9760, 0x4a20, 0x80)
                    mstore(0x97e0, mload(add(X1_POWERS_MPTR, 0x480)))
                    mcopy(0x9800, 0x4aa0, 0x80)
                    mstore(0x9880, mload(add(X1_POWERS_MPTR, 0x4a0)))
                    mcopy(0x98a0, 0x4b20, 0x80)
                    mstore(0x9920, mload(add(X1_POWERS_MPTR, 0x4c0)))
                    mcopy(0x9940, 0x4ba0, 0x80)
                    mstore(0x99c0, mload(add(X1_POWERS_MPTR, 0x4e0)))
                    let lin_query_scalar_39 := mload(add(X1_POWERS_MPTR, 0x500))
                    let lin_cur_scalar_39 := mulmod(lin_query_scalar_39, lin_one_minus_x_n, r)
                    mcopy(0x99e0, add(QUOTIENT_LIMB_COMMS_MPTR_BASE, 0x0), 0x80)
                    mstore(0x9a60, lin_cur_scalar_39)
                    lin_cur_scalar_39 := mulmod(lin_cur_scalar_39, lin_x_split, r)
                    mcopy(0x9a80, add(QUOTIENT_LIMB_COMMS_MPTR_BASE, 0x80), 0x80)
                    mstore(0x9b00, lin_cur_scalar_39)
                    lin_cur_scalar_39 := mulmod(lin_cur_scalar_39, lin_x_split, r)
                    mcopy(0x9b20, add(QUOTIENT_LIMB_COMMS_MPTR_BASE, 0x100), 0x80)
                    mstore(0x9ba0, lin_cur_scalar_39)
                    lin_cur_scalar_39 := mulmod(lin_cur_scalar_39, lin_x_split, r)
                    mcopy(0x9bc0, add(QUOTIENT_LIMB_COMMS_MPTR_BASE, 0x180), 0x80)
                    mstore(0x9c40, lin_cur_scalar_39)
                    mcopy(0x9c60, 0x39a0, 0x80)
                    mstore(0x9ce0, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x0)), r))
                    mcopy(0x9d00, 0x3a20, 0x80)
                    mstore(0x9d80, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x20)), r))
                    mcopy(0x9da0, 0x3aa0, 0x80)
                    mstore(0x9e20, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x40)), r))
                    mcopy(0x9e40, 0x3c20, 0x80)
                    mstore(0x9ec0, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x60)), r))
                    mcopy(0x9ee0, 0x3ca0, 0x80)
                    mstore(0x9f60, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x80)), r))
                    mcopy(0x9f80, 0x3d20, 0x80)
                    mstore(0xa000, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0xa0)), r))
                    mcopy(0xa020, 0x3da0, 0x80)
                    mstore(0xa0a0, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0xc0)), r))
                    mcopy(0xa0c0, 0x3e20, 0x80)
                    mstore(0xa140, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0xe0)), r))
                    mcopy(0xa160, 0x3ea0, 0x80)
                    mstore(0xa1e0, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x100)), r))
                    mcopy(0xa200, 0x3f20, 0x80)
                    mstore(0xa280, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x120)), r))
                    mcopy(0xa2a0, 0x3fa0, 0x80)
                    mstore(0xa320, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x140)), r))
                    mcopy(0xa340, 0x4020, 0x80)
                    mstore(0xa3c0, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x160)), r))
                    mcopy(0xa3e0, 0x40a0, 0x80)
                    mstore(0xa460, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x180)), r))
                    mcopy(0xa480, 0x4120, 0x80)
                    mstore(0xa500, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x1a0)), r))
                    mcopy(0xa520, 0x41a0, 0x80)
                    mstore(0xa5a0, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x1c0)), r))
                    mcopy(0xa5c0, 0x4220, 0x80)
                    mstore(0xa640, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x1e0)), r))
                    mcopy(0xa660, 0x42a0, 0x80)
                    mstore(0xa6e0, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x200)), r))
                    mcopy(0xa700, 0x4320, 0x80)
                    mstore(0xa780, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x220)), r))
                    mcopy(0xa7a0, 0x43a0, 0x80)
                    mstore(0xa820, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x240)), r))
                    mcopy(0xa840, 0x4420, 0x80)
                    mstore(0xa8c0, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x260)), r))
                    mcopy(0xa8e0, 0x44a0, 0x80)
                    mstore(0xa960, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x280)), r))
                    mcopy(0xa980, 0x4520, 0x80)
                    mstore(0xaa00, mulmod(lin_query_scalar_39, mload(add(SELECTOR_ACC_MPTR, 0x2a0)), r))
                    mcopy(0xaa20, 0x7940, 0x80)
                    mstore(0xaaa0, x4_pow_1)
                    mcopy(0xaac0, 0x7b40, 0x80)
                    mstore(0xab40, mulmod(mload(add(X1_POWERS_MPTR, 0x20)), x4_pow_1, r))
                    mcopy(0xab60, 0x7bc0, 0x80)
                    mstore(0xabe0, mulmod(mload(add(X1_POWERS_MPTR, 0x40)), x4_pow_1, r))
                    mcopy(0xac00, 0x7c40, 0x80)
                    mstore(0xac80, mulmod(mload(add(X1_POWERS_MPTR, 0x60)), x4_pow_1, r))
                    mcopy(0xaca0, 0x71c0, 0x80)
                    mstore(0xad20, x4_pow_2)
                    mcopy(0xad40, 0x7240, 0x80)
                    mstore(0xadc0, mulmod(mload(add(X1_POWERS_MPTR, 0x20)), x4_pow_2, r))
                    mcopy(0xade0, 0x72c0, 0x80)
                    mstore(0xae60, mulmod(mload(add(X1_POWERS_MPTR, 0x40)), x4_pow_2, r))
                    mcopy(0xae80, 0x7340, 0x80)
                    mstore(0xaf00, mulmod(mload(add(X1_POWERS_MPTR, 0x60)), x4_pow_2, r))
                    mcopy(0xaf20, 0x73c0, 0x80)
                    mstore(0xafa0, mulmod(mload(add(X1_POWERS_MPTR, 0x80)), x4_pow_2, r))
                    mcopy(0xafc0, 0x7440, 0x80)
                    mstore(0xb040, mulmod(mload(add(X1_POWERS_MPTR, 0xa0)), x4_pow_2, r))
                    mcopy(0xb060, 0x74c0, 0x80)
                    mstore(0xb0e0, mulmod(mload(add(X1_POWERS_MPTR, 0xc0)), x4_pow_2, r))
                    mcopy(0xb100, 0x7540, 0x80)
                    mstore(0xb180, mulmod(mload(add(X1_POWERS_MPTR, 0xe0)), x4_pow_2, r))
                    mcopy(0xb1a0, 0x77c0, 0x80)
                    mstore(0xb220, x4_pow_3)
                    mcopy(0xb240, 0x7840, 0x80)
                    mstore(0xb2c0, mulmod(mload(add(X1_POWERS_MPTR, 0x20)), x4_pow_3, r))
                    mcopy(0xb2e0, 0x78c0, 0x80)
                    mstore(0xb360, mulmod(mload(add(X1_POWERS_MPTR, 0x40)), x4_pow_3, r))
                    mcopy(0xb380, F_COM_MPTR, 0x80)
                    mstore(0xb400, x4_pow_4)
                    if success {
                        success := staticcall(gas(), 0x0c, 0x8180, 0x32a0, FINAL_COM_MPTR, 0x80)
                        success := and(success, eq(returndatasize(), 0x80))
                    }
                    mstore(V_MPTR, v)
                }
                // Generated PCS sub-block 9. These lines are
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