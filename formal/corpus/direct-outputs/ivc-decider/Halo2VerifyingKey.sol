// SPDX-License-Identifier: CC0-1.0

pragma solidity ^0.8.24;

/// @title Halo2 BLS12-381 verifying-key payload.
/// @notice Contract whose deployed runtime is `INVALID || generated verifier-key payload`.
/// @dev Byte 0 is an unconditional INVALID opcode so direct calls cannot execute payload bytes as code. The linked verifier pins the full runtime by length/codehash and copies the payload starting at byte 1.
/// @dev The layout follows the verifier inputs derived from
/// `midfall/proofs/src/plonk/mod.rs::VerifyingKey` and the transcript
/// `vk.hash_into` behavior used by `midfall/proofs/src/plonk/verifier.rs`.
///
/// Layout (in 32-byte words, big-endian). The header slots are generated from
/// Rust's `VkHeaderLayout`; the byte offsets are absolute from the start of the
/// VK payload, not from byte 0 of the runtime. Runtime byte 0 is the INVALID
/// prefix; the verifier loads the payload via
/// `extcodecopy(vk, VK_MPTR, 0x01, vk_payload_len)` and then references each
/// slot by `VK_MPTR + i`.
///
///   word  0  : vk_digest                    (Fq, transcript_repr of the CS)
///   word  1  : num_instances
///   word  2  : k                            (log2 of the domain size)
///   word  3  : n_inv                        (1/n in Fr)
///   word  4  : omega                        (n-th primitive root of unity)
///   word  5  : omega_inv
///   word  6  : omega_inv_to_l               (omega_inv ^ |rotation_last|)
///   word  7  : has_accumulator              (0 or 1)
///   word  8  : acc_offset                   (instance index of the accumulator)
///   word  9  : num_acc_limbs
///   word 10  : num_acc_limb_bits
///   word 11  : quotient_manifest_hash       (canonical quotient certificate)
///   word 12..15 : G1_BASE                   (4 words, EIP-2537 padded)
///   word 16..23 : G2_BASE                   (8 words, EIP-2537 padded)
///   word 24..31 : NEG_S_G2_BASE             (8 words, EIP-2537 padded)
///   word 32..31 + Q_PAYLOAD      : quotient VM constants + packed bytecode
///   word 32 + Q_PAYLOAD ..       : fixed_comms (4 words each)
///   word 32 + Q_PAYLOAD + 4*N_FIXED ..
///                                : permutation_comms (4 words each)
///
/// Notes:
/// - `extcodehash` of this contract is pinned by the linked verifier via
///   `EXPECTED_VK_CODEHASH`, so any byte tweak is detected at deploy time.
/// - The quotient identity interpreter's static program is stored in this
///   pinned VK runtime. The verifier reads it from memory after `extcodecopy`,
///   avoiding verifier-side PUSH32/mstore immediates while keeping the program
///   covered by `EXPECTED_VK_CODEHASH`. The header also stores the canonical
///   quotient certificate hash so generator-side identity order, selector
///   folds, execution choices, VM bytecode, and constant table are bound to the
///   generated verifier without changing the Fiat-Shamir transcript.
/// - The midnight-proofs migration bakes the per-lookup chunk counts, trashcan
///   structure, and `num_simple_selectors` into the generated verifier code.
contract Halo2VerifyingKey {
    /// @notice Deploy the verifying-key payload as this contract's runtime bytecode.
    /// @dev The constructor writes an INVALID byte followed by generated words into memory and returns that prefixed runtime.
    /// @dev The transient construction buffer starts at `0x80`, preserving Solidity's reserved memory words.
    constructor() {
        assembly {
            // Runtime layout:
            //   byte 0      : INVALID, so the payload cannot be executed
            //   byte 1..end : generated VK payload copied by Halo2Verifier
            //
            // `runtime` includes the INVALID prefix; `payload` points to word
            // zero of the verifier-key data described in the contract NatSpec.
            let runtime := 0x80
            let payload := add(runtime, 0x01)
            mstore8(runtime, 0xfe)
            // Header, base-point, and quotient-program words generated from
            // VkPayloadLayout. The inline names on each mstore identify the
            // exact slot in the rendered source.
            mstore(add(payload, 0x0000), 0x12274627639fdcc6702be979754eafa67dee59beb4afa9bbbc878a347863ecb9) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000010) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000014) // k
            mstore(add(payload, 0x0060), 0x73eda0144f284aae5b6554d46c21576b363d4ec725be2bff1a400fff00001001) // n_inv
            mstore(add(payload, 0x0080), 0x03e1c54bcb947035a57a6e07cb98de4a2f69e02d265e09d9fece7e0e39898d4b) // omega
            mstore(add(payload, 0x00a0), 0x6c39442eade0092768ac033fa6f608750624a1bb17dbc026ef97c3573a28fc8c) // omega_inv
            mstore(add(payload, 0x00c0), 0x2a0ccbaa0613f093f2bb6e97859513f0b613d8587eaa92db9e5604b8d6b68d45) // omega_inv_to_l
            mstore(add(payload, 0x00e0), 0x0000000000000000000000000000000000000000000000000000000000000001) // has_accumulator
            mstore(add(payload, 0x0100), 0x0000000000000000000000000000000000000000000000000000000000000004) // acc_offset
            mstore(add(payload, 0x0120), 0x0000000000000000000000000000000000000000000000000000000000000007) // num_acc_limbs
            mstore(add(payload, 0x0140), 0x0000000000000000000000000000000000000000000000000000000000000038) // num_acc_limb_bits
            mstore(add(payload, 0x0160), 0x0000000000000000000000000000000000000000000000000000000000000000) // quotient_manifest_hash
            mstore(add(payload, 0x0180), 0x0000000000000000000000000000000017f1d3a73197d7942695638c4fa9ac0f) // g1_x_hi
            mstore(add(payload, 0x01a0), 0xc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb) // g1_x_lo
            mstore(add(payload, 0x01c0), 0x0000000000000000000000000000000008b3f481e3aaa0f1a09e30ed741d8ae4) // g1_y_hi
            mstore(add(payload, 0x01e0), 0xfcf5e095d5d00af600db18cb2c04b3edd03cc744a2888ae40caa232946c5e7e1) // g1_y_lo
            mstore(add(payload, 0x0200), 0x00000000000000000000000000000000024aa2b2f08f0a91260805272dc51051) // g2_x_c0_hi
            mstore(add(payload, 0x0220), 0xc6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8) // g2_x_c0_lo
            mstore(add(payload, 0x0240), 0x0000000000000000000000000000000013e02b6052719f607dacd3a088274f65) // g2_x_c1_hi
            mstore(add(payload, 0x0260), 0x596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e) // g2_x_c1_lo
            mstore(add(payload, 0x0280), 0x000000000000000000000000000000000ce5d527727d6e118cc9cdc6da2e351a) // g2_y_c0_hi
            mstore(add(payload, 0x02a0), 0xadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801) // g2_y_c0_lo
            mstore(add(payload, 0x02c0), 0x000000000000000000000000000000000606c4a02ea734cc32acd2b02bc28b99) // g2_y_c1_hi
            mstore(add(payload, 0x02e0), 0xcb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be) // g2_y_c1_lo
            mstore(add(payload, 0x0300), 0x000000000000000000000000000000000316dc1cea57704ff4c5a3e6f04378c9) // neg_s_g2_x_c0_hi
            mstore(add(payload, 0x0320), 0x856ea2fe15e9df3c6446c8b087a23b728e639203318b634d95e201ad94c4cc27) // neg_s_g2_x_c0_lo
            mstore(add(payload, 0x0340), 0x000000000000000000000000000000001627cab699a2a90258f1b9c6fcaeefee) // neg_s_g2_x_c1_hi
            mstore(add(payload, 0x0360), 0x12855f67d34f1883bda30e2a1fff8c1dd8b38a97654963eb46b411a732553fb5) // neg_s_g2_x_c1_lo
            mstore(add(payload, 0x0380), 0x0000000000000000000000000000000004f8c7e504cbfced0074119f866508db) // neg_s_g2_y_c0_hi
            mstore(add(payload, 0x03a0), 0xcc0fea14c93041374d4ea085191e2a2142d1d7f67ac0d9261984d0cf107ec20b) // neg_s_g2_y_c0_lo
            mstore(add(payload, 0x03c0), 0x00000000000000000000000000000000043307da70b19d31b7828df1a839b783) // neg_s_g2_y_c1_hi
            mstore(add(payload, 0x03e0), 0x153b2096aafe4c1feebf986a0d76614fa2c98c8d281d5be1301e015a4634f1c8) // neg_s_g2_y_c1_lo
            // COEFF_RUN_BY_DEGREE_0 (13 words): pair_wise_prod coefficients grouped by degree: c[t] = c_ij for every i+j = t
            // COEFF_RUN_BY_DEGREE_0 = [1, 2^56, 2^112, 0, 0, 0, 0, 0x3212e00cde6d2002b119d800000347fcb8, 0x297784894e27525bc342b7fde37dba9366, 0x340f2ebe380a0f5eff4360543988a61dc2, 0x13af65741744bd7bb2c6872df2b800320, 0x2cb9b546d20373eaf85e8f53db883cb548, 0xc8557e86f90d0d89eed6eb5349a0f8820]
            mstore(add(payload, 0x0400), 0x0000000000000000000000000000000000000000000000000000000000000001) // COEFF_RUN_BY_DEGREE_0[0] = 1
            mstore(add(payload, 0x0420), 0x0000000000000000000000000000000000000000000000000100000000000000) // COEFF_RUN_BY_DEGREE_0[1] = 2^56
            mstore(add(payload, 0x0440), 0x0000000000000000000000000000000000010000000000000000000000000000) // COEFF_RUN_BY_DEGREE_0[2] = 2^112
            mstore(add(payload, 0x0460), 0x0000000000000000000000000000000000000000000000000000000000000000) // COEFF_RUN_BY_DEGREE_0[3] = 0
            mstore(add(payload, 0x0480), 0x0000000000000000000000000000000000000000000000000000000000000000) // COEFF_RUN_BY_DEGREE_0[4] = 0
            mstore(add(payload, 0x04a0), 0x0000000000000000000000000000000000000000000000000000000000000000) // COEFF_RUN_BY_DEGREE_0[5] = 0
            mstore(add(payload, 0x04c0), 0x0000000000000000000000000000000000000000000000000000000000000000) // COEFF_RUN_BY_DEGREE_0[6] = 0
            mstore(add(payload, 0x04e0), 0x0000000000000000000000000000003212e00cde6d2002b119d800000347fcb8) // COEFF_RUN_BY_DEGREE_0[7] = 0x3212e00cde6d2002b119d800000347fcb8
            mstore(add(payload, 0x0500), 0x000000000000000000000000000000297784894e27525bc342b7fde37dba9366) // COEFF_RUN_BY_DEGREE_0[8] = 0x297784894e27525bc342b7fde37dba9366
            mstore(add(payload, 0x0520), 0x000000000000000000000000000000340f2ebe380a0f5eff4360543988a61dc2) // COEFF_RUN_BY_DEGREE_0[9] = 0x340f2ebe380a0f5eff4360543988a61dc2
            mstore(add(payload, 0x0540), 0x000000000000000000000000000000013af65741744bd7bb2c6872df2b800320) // COEFF_RUN_BY_DEGREE_0[10] = 0x13af65741744bd7bb2c6872df2b800320
            mstore(add(payload, 0x0560), 0x0000000000000000000000000000002cb9b546d20373eaf85e8f53db883cb548) // COEFF_RUN_BY_DEGREE_0[11] = 0x2cb9b546d20373eaf85e8f53db883cb548
            mstore(add(payload, 0x0580), 0x0000000000000000000000000000000c8557e86f90d0d89eed6eb5349a0f8820) // COEFF_RUN_BY_DEGREE_0[12] = 0xc8557e86f90d0d89eed6eb5349a0f8820
            // COEFF_RUN_0 (7 words): sum_exprs coefficients c[i] (zeros kept)
            // COEFF_RUN_0 = [1, 2^56, 2^112, 0, 0, 0, 0]
            mstore(add(payload, 0x05a0), 0x0000000000000000000000000000000000000000000000000000000000000001) // COEFF_RUN_0[0] = 1
            mstore(add(payload, 0x05c0), 0x0000000000000000000000000000000000000000000000000100000000000000) // COEFF_RUN_0[1] = 2^56
            mstore(add(payload, 0x05e0), 0x0000000000000000000000000000000000010000000000000000000000000000) // COEFF_RUN_0[2] = 2^112
            mstore(add(payload, 0x0600), 0x0000000000000000000000000000000000000000000000000000000000000000) // COEFF_RUN_0[3] = 0
            mstore(add(payload, 0x0620), 0x0000000000000000000000000000000000000000000000000000000000000000) // COEFF_RUN_0[4] = 0
            mstore(add(payload, 0x0640), 0x0000000000000000000000000000000000000000000000000000000000000000) // COEFF_RUN_0[5] = 0
            mstore(add(payload, 0x0660), 0x0000000000000000000000000000000000000000000000000000000000000000) // COEFF_RUN_0[6] = 0
            // COEFF_RUN_BY_DEGREE_1 (13 words): pair_wise_prod coefficients grouped by degree: c[t] = c_ij for every i+j = t
            // COEFF_RUN_BY_DEGREE_1 = [1, 2^56, 2^112, 2^34, 2^90, 2^12, 2^68, 0x10ff0726c5de281020ad8016cf6f691213, 0x2c64068790f917282347187665718b04c8, 0x27241bb5338dce8a77499428839473bf3a, 0x2b7c4a26a1c7ae6fc4b499d04e4a463c4b, 0x274bc40fcf526be95333a8c22c79465298, 0x2a5ee6db49930276e2939d1c43ac82f744]
            mstore(add(payload, 0x0680), 0x0000000000000000000000000000000000000000000000000000000000000001) // COEFF_RUN_BY_DEGREE_1[0] = 1
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000000000000000000000000100000000000000) // COEFF_RUN_BY_DEGREE_1[1] = 2^56
            mstore(add(payload, 0x06c0), 0x0000000000000000000000000000000000010000000000000000000000000000) // COEFF_RUN_BY_DEGREE_1[2] = 2^112
            mstore(add(payload, 0x06e0), 0x0000000000000000000000000000000000000000000000000000000400000000) // COEFF_RUN_BY_DEGREE_1[3] = 2^34
            mstore(add(payload, 0x0700), 0x0000000000000000000000000000000000000000040000000000000000000000) // COEFF_RUN_BY_DEGREE_1[4] = 2^90
            mstore(add(payload, 0x0720), 0x0000000000000000000000000000000000000000000000000000000000001000) // COEFF_RUN_BY_DEGREE_1[5] = 2^12
            mstore(add(payload, 0x0740), 0x0000000000000000000000000000000000000000000000100000000000000000) // COEFF_RUN_BY_DEGREE_1[6] = 2^68
            mstore(add(payload, 0x0760), 0x00000000000000000000000000000010ff0726c5de281020ad8016cf6f691213) // COEFF_RUN_BY_DEGREE_1[7] = 0x10ff0726c5de281020ad8016cf6f691213
            mstore(add(payload, 0x0780), 0x0000000000000000000000000000002c64068790f917282347187665718b04c8) // COEFF_RUN_BY_DEGREE_1[8] = 0x2c64068790f917282347187665718b04c8
            mstore(add(payload, 0x07a0), 0x00000000000000000000000000000027241bb5338dce8a77499428839473bf3a) // COEFF_RUN_BY_DEGREE_1[9] = 0x27241bb5338dce8a77499428839473bf3a
            mstore(add(payload, 0x07c0), 0x0000000000000000000000000000002b7c4a26a1c7ae6fc4b499d04e4a463c4b) // COEFF_RUN_BY_DEGREE_1[10] = 0x2b7c4a26a1c7ae6fc4b499d04e4a463c4b
            mstore(add(payload, 0x07e0), 0x000000000000000000000000000000274bc40fcf526be95333a8c22c79465298) // COEFF_RUN_BY_DEGREE_1[11] = 0x274bc40fcf526be95333a8c22c79465298
            mstore(add(payload, 0x0800), 0x0000000000000000000000000000002a5ee6db49930276e2939d1c43ac82f744) // COEFF_RUN_BY_DEGREE_1[12] = 0x2a5ee6db49930276e2939d1c43ac82f744
            // COEFF_RUN_1 (7 words): sum_exprs coefficients c[i] (zeros kept)
            // COEFF_RUN_1 = [1, 2^56, 2^112, 2^34, 2^90, 2^12, 2^68]
            mstore(add(payload, 0x0820), 0x0000000000000000000000000000000000000000000000000000000000000001) // COEFF_RUN_1[0] = 1
            mstore(add(payload, 0x0840), 0x0000000000000000000000000000000000000000000000000100000000000000) // COEFF_RUN_1[1] = 2^56
            mstore(add(payload, 0x0860), 0x0000000000000000000000000000000000010000000000000000000000000000) // COEFF_RUN_1[2] = 2^112
            mstore(add(payload, 0x0880), 0x0000000000000000000000000000000000000000000000000000000400000000) // COEFF_RUN_1[3] = 2^34
            mstore(add(payload, 0x08a0), 0x0000000000000000000000000000000000000000040000000000000000000000) // COEFF_RUN_1[4] = 2^90
            mstore(add(payload, 0x08c0), 0x0000000000000000000000000000000000000000000000000000000000001000) // COEFF_RUN_1[5] = 2^12
            mstore(add(payload, 0x08e0), 0x0000000000000000000000000000000000000000000000100000000000000000) // COEFF_RUN_1[6] = 2^68
            // COEFF_RUN_BY_DEGREE_2 (13 words): pair_wise_prod coefficients grouped by degree: c[t] = c_ij for every i+j = t
            // COEFF_RUN_BY_DEGREE_2 = [1, 2^56, 2^112, 2^168, 2^224, 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c, 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b, 0x1ec1c0519185dfe86132d479c76d0786e1e037d0b05ca47648a1c5d29492c9b, 0x1e179025ca2470882b34e63940ccbd7ad9090bf414d43b696e093b5a8782528f, 0x4298bfee9a84c8ef8e83702075cb1abeb576f146636342e3db9ea6b0a4adf29d, 0x3c83b078e9abed278d042acc8f3bd21e228716f04be96af8025da860e2d1bba9, 0x427868260f487d1ef07edaadf37f5dbe705bd1318290f2577ae756b009c24f11, 0x3020e6a35e595abd22838beeadc45cfcb0545d85ca0ab2c59d44c203fac84a7]
            mstore(add(payload, 0x0900), 0x0000000000000000000000000000000000000000000000000000000000000001) // COEFF_RUN_BY_DEGREE_2[0] = 1
            mstore(add(payload, 0x0920), 0x0000000000000000000000000000000000000000000000000100000000000000) // COEFF_RUN_BY_DEGREE_2[1] = 2^56
            mstore(add(payload, 0x0940), 0x0000000000000000000000000000000000010000000000000000000000000000) // COEFF_RUN_BY_DEGREE_2[2] = 2^112
            mstore(add(payload, 0x0960), 0x0000000000000000000001000000000000000000000000000000000000000000) // COEFF_RUN_BY_DEGREE_2[3] = 2^168
            mstore(add(payload, 0x0980), 0x0000000100000000000000000000000000000000000000000000000000000000) // COEFF_RUN_BY_DEGREE_2[4] = 2^224
            mstore(add(payload, 0x09a0), 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c) // COEFF_RUN_BY_DEGREE_2[5] = 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c
            mstore(add(payload, 0x09c0), 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b) // COEFF_RUN_BY_DEGREE_2[6] = 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b
            mstore(add(payload, 0x09e0), 0x01ec1c0519185dfe86132d479c76d0786e1e037d0b05ca47648a1c5d29492c9b) // COEFF_RUN_BY_DEGREE_2[7] = 0x1ec1c0519185dfe86132d479c76d0786e1e037d0b05ca47648a1c5d29492c9b
            mstore(add(payload, 0x0a00), 0x1e179025ca2470882b34e63940ccbd7ad9090bf414d43b696e093b5a8782528f) // COEFF_RUN_BY_DEGREE_2[8] = 0x1e179025ca2470882b34e63940ccbd7ad9090bf414d43b696e093b5a8782528f
            mstore(add(payload, 0x0a20), 0x4298bfee9a84c8ef8e83702075cb1abeb576f146636342e3db9ea6b0a4adf29d) // COEFF_RUN_BY_DEGREE_2[9] = 0x4298bfee9a84c8ef8e83702075cb1abeb576f146636342e3db9ea6b0a4adf29d
            mstore(add(payload, 0x0a40), 0x3c83b078e9abed278d042acc8f3bd21e228716f04be96af8025da860e2d1bba9) // COEFF_RUN_BY_DEGREE_2[10] = 0x3c83b078e9abed278d042acc8f3bd21e228716f04be96af8025da860e2d1bba9
            mstore(add(payload, 0x0a60), 0x427868260f487d1ef07edaadf37f5dbe705bd1318290f2577ae756b009c24f11) // COEFF_RUN_BY_DEGREE_2[11] = 0x427868260f487d1ef07edaadf37f5dbe705bd1318290f2577ae756b009c24f11
            mstore(add(payload, 0x0a80), 0x03020e6a35e595abd22838beeadc45cfcb0545d85ca0ab2c59d44c203fac84a7) // COEFF_RUN_BY_DEGREE_2[12] = 0x3020e6a35e595abd22838beeadc45cfcb0545d85ca0ab2c59d44c203fac84a7
            // COEFF_RUN_2 (7 words): sum_exprs coefficients c[i] (zeros kept)
            // COEFF_RUN_2 = [1, 2^56, 2^112, 2^168, 2^224, 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c, 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b]
            mstore(add(payload, 0x0aa0), 0x0000000000000000000000000000000000000000000000000000000000000001) // COEFF_RUN_2[0] = 1
            mstore(add(payload, 0x0ac0), 0x0000000000000000000000000000000000000000000000000100000000000000) // COEFF_RUN_2[1] = 2^56
            mstore(add(payload, 0x0ae0), 0x0000000000000000000000000000000000010000000000000000000000000000) // COEFF_RUN_2[2] = 2^112
            mstore(add(payload, 0x0b00), 0x0000000000000000000001000000000000000000000000000000000000000000) // COEFF_RUN_2[3] = 2^168
            mstore(add(payload, 0x0b20), 0x0000000100000000000000000000000000000000000000000000000000000000) // COEFF_RUN_2[4] = 2^224
            mstore(add(payload, 0x0b40), 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c) // COEFF_RUN_2[5] = 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c
            mstore(add(payload, 0x0b60), 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b) // COEFF_RUN_2[6] = 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b
            // scalar constants QC_i of the identity trees, by first use
            mstore(add(payload, 0x0b80), 0x1b8114c381b922fd5d6d241210e2d8a68ad5744053ba9e776118de4107b51ace) // QC_0 = 0x1b8114c381b922fd5d6d241210e2d8a68ad5744053ba9e776118de4107b51ace
            mstore(add(payload, 0x0ba0), 0x3df32e4cc4cb2ed20e5d21899cf5331775990ccaec4c09b4e3717213fcc0d763) // QC_1 = 0x3df32e4cc4cb2ed20e5d21899cf5331775990ccaec4c09b4e3717213fcc0d763
            mstore(add(payload, 0x0bc0), 0x3f05c4df7a6664dabe258779bf548eb4007f33601591080b3ecd34aea0e1edc1) // QC_2 = 0x3f05c4df7a6664dabe258779bf548eb4007f33601591080b3ecd34aea0e1edc1
            mstore(add(payload, 0x0be0), 0x404d21073985d14e432a4ad76d3fae06ca74314b950fe7b1d7f501cd31a8b374) // QC_3 = 0x404d21073985d14e432a4ad76d3fae06ca74314b950fe7b1d7f501cd31a8b374
            mstore(add(payload, 0x0c00), 0x0b2cc8704264c6bd81bc620e9e524d4b73e9b2317679422ff7fa1603955649f1) // QC_4 = 0xb2cc8704264c6bd81bc620e9e524d4b73e9b2317679422ff7fa1603955649f1
            mstore(add(payload, 0x0c20), 0x0fdf664da55059fa5a9388c641035d496d0bb519834348b4e2a8fc8c637f1a1f) // QC_5 = 0xfdf664da55059fa5a9388c641035d496d0bb519834348b4e2a8fc8c637f1a1f
            mstore(add(payload, 0x0c40), 0x5e1d3dbecda6214343e24a47f45c5d033197ad01b65a730af95dc57e90c49140) // QC_6 = 0x5e1d3dbecda6214343e24a47f45c5d033197ad01b65a730af95dc57e90c49140
            mstore(add(payload, 0x0c60), 0x6bd72f9cfc53af9d931896e77ea5c61244cb6d5fae8954f37dc7b9002f5aa78a) // QC_7 = 0x6bd72f9cfc53af9d931896e77ea5c61244cb6d5fae8954f37dc7b9002f5aa78a
            mstore(add(payload, 0x0c80), 0x4997c5aa3a5fa07bcaf880a9054bef831effbd9cd58e46d9bb4fb88ef99de0db) // QC_8 = 0x4997c5aa3a5fa07bcaf880a9054bef831effbd9cd58e46d9bb4fb88ef99de0db
            mstore(add(payload, 0x0ca0), 0x000000000000000000000000000000241eabfffeb153ffffb9feffffffffaaab) // QC_9 = 0x241eabfffeb153ffffb9feffffffffaaab
            mstore(add(payload, 0x0cc0), 0x0000000000000000000000000000003212e00cde6d2002b119d800000347fcb8) // QC_10 = 0x3212e00cde6d2002b119d800000347fcb8
            mstore(add(payload, 0x0ce0), 0x73eda753299d7d483339d80809a1d80553b9202d7ffe85d4800008bb20000001) // QC_11 = (-0x483d57fffd62a7ffff743e0000000)
            mstore(add(payload, 0x0d00), 0x0000000000000000000000000000004000000000000000000000000000000000) // QC_12 = 2^134
            mstore(add(payload, 0x0d20), 0x000000000000000000000000000000177c3f7d3de3c5ac4921407504ff3ea33e) // QC_13 = 0x177c3f7d3de3c5ac4921407504ff3ea33e
            mstore(add(payload, 0x0d40), 0x00000000000000000000000000000010ef0726c5de281020ad8016cf6f691213) // QC_14 = 0x10ef0726c5de281020ad8016cf6f691213
            mstore(add(payload, 0x0d60), 0x73eda753299d7d483339d80809a1d80553bab47b10569f864a76dbd2f15f5019) // QC_15 = (-0x2ef87efa7bc78b589242c0ea0afe8)
            mstore(add(payload, 0x0d80), 0x0000000000000000000000000000003fffffffffffffffffffffffffffffffff) // QC_16 = 0x3fffffffffffffffffffffffffffffffff
            mstore(add(payload, 0x0da0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffefffff629) // QC_17 = (-0x9d8)
            mstore(add(payload, 0x0dc0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfe2dfefffeffff0001) // QC_18 = (-0xd201000000010000)
            mstore(add(payload, 0x0de0), 0x0000000000000000000000000000000000010000000000000000000000000000) // QC_19 = 2^112
            mstore(add(payload, 0x0e00), 0x0000000000000000000000000000000d9d44a30b019261257667fde3844a8cd6) // QC_20 = 0xd9d44a30b019261257667fde3844a8cd6
            mstore(add(payload, 0x0e20), 0x73eda753299d7d483339d80809a1d80553bda402fffe5b6e855000003ab00002) // QC_21 = (-0x907aaffffec54fffff)
            mstore(add(payload, 0x0e40), 0x0000000000000000000000000000000010010000040000100000400400001000) // QC_22 = 0x10010000040000100000400400001000
            mstore(add(payload, 0x0e60), 0x0000000000000000000000000000000e4214d51cb5674864a2186404505d28ef) // QC_23 = 0xe4214d51cb5674864a2186404505d28ef
            mstore(add(payload, 0x0e80), 0x73eda753299d7d483339d80809a1d80553bda402fffe5ba10f020b0370e93edd) // QC_24 = (-0x5df0fdf4fb8f16c124)
            mstore(add(payload, 0x0ea0), 0x07e1ea1a0ddf1b22dcc123fb286e7ff5286f332462dee25f28bd15862773f5df) // QC_25 = 0x7e1ea1a0ddf1b22dcc123fb286e7ff5286f332462dee25f28bd15862773f5df
            mstore(add(payload, 0x0ec0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bf527ca2d0b3361a683) // QC_26 = (-0x9d835d2f3cc9e597e)
            mstore(add(payload, 0x0ee0), 0x0000000000000000000000000000001f53095bc816b88409087d2053790d3087) // QC_27 = 0x1f53095bc816b88409087d2053790d3087
            mstore(add(payload, 0x0f00), 0x73eda753299d7d483339d80809a1d80553a7c5a3163cd9e9437aa6ab03bbfe41) // QC_28 = (-0x15de5fe9c18215bc855953fc4401c0)
            mstore(add(payload, 0x0f20), 0x000000000000000000000000000000041148c6213eb9ec19e71ca82a6505638f) // QC_29 = 0x41148c6213eb9ec19e71ca82a6505638f
            mstore(add(payload, 0x0f40), 0x73eda753299d7d483339d80809a1d80553ac554af566935b9c1aa527552c0db6) // QC_30 = (-0x114eb80a97c8a363e55ad7aad3f24b)
            mstore(add(payload, 0x0f60), 0x73eda753299d7d483339d80809a1d80553b7d089b29df3a965ed5db5fcbc9196) // QC_31 = (-0x5d3794d6068559a12a24903436e6b)
            mstore(add(payload, 0x0f80), 0x0000000000000000000000000000001165e968a683d886ba225520537c552d3f) // QC_32 = 0x1165e968a683d886ba225520537c552d3f
            mstore(add(payload, 0x0fa0), 0x73eda753299d7d483339d80809a1d80553a7c5a3163cd9e9437aa6a703bbfe41) // QC_33 = (-0x15de5fe9c18215bc855957fc4401c0)
            mstore(add(payload, 0x0fc0), 0x00000000000000000000000000000015004fece71ce1fc3a949cbef9d46e75a2) // QC_34 = 0x15004fece71ce1fc3a949cbef9d46e75a2
            mstore(add(payload, 0x0fe0), 0x73eda753299d7d483339d80809a1d80553ac554af566935b9c1aa523552bfdb6) // QC_35 = (-0x114eb80a97c8a363e55adbaad4024b)
            mstore(add(payload, 0x1000), 0x73eda753299d7d483339d80809a1d80553b7d089b29df3a965ed5db5fcbc87be) // QC_36 = (-0x5d3794d6068559a12a24903437843)
            mstore(add(payload, 0x1020), 0x0000000000000000000000000000003ea612b7902d71081210fa40a6f21a610e) // QC_37 = 0x3ea612b7902d71081210fa40a6f21a610e
            mstore(add(payload, 0x1040), 0x73eda753299d7d483339d80809a1d8055391e7432c7b57d386f54d570777fc80) // QC_38 = (-0x2bbcbfd383042b790ab2a7f8880381)
            mstore(add(payload, 0x1060), 0x0000000000000000000000000000000822918c427d73d833ce395054ca0ac71e) // QC_39 = 0x822918c427d73d833ce395054ca0ac71e
            mstore(add(payload, 0x1080), 0x73eda753299d7d483339d80809a1d805539b0692eacecab838354a4faa581b6b) // QC_40 = (-0x229d70152f9146c7cab5af55a7e496)
            mstore(add(payload, 0x10a0), 0x73eda753299d7d483339d80809a1d80553b1fd10653d8b53cbdabb6cf979232b) // QC_41 = (-0xba6f29ac0d0ab342544920686dcd6)
            mstore(add(payload, 0x10c0), 0x73eda753299d7d483339d80809a1d80553ac4978963cb013c37a9deae3bbfe41) // QC_42 = (-0x115a8a69c1abeb3c8562141c4401c0)
            mstore(add(payload, 0x10e0), 0x73eda753299d7d483339d80809a1d80553af44d2e50e4fd451a3c94f63ccad9e) // QC_43 = (-0xe5f301af00c2aae5c36af9c335263)
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1100), 0x0000000000000000000000000000000014435b208f373cff04163c97f152f92c) // fixed_comms[0].x_hi
            mstore(add(payload, 0x1120), 0xa4dc31d267c6a96b1117e6560b6f4ab52e25160dc25b1e92fbfea42dd4201c4f) // fixed_comms[0].x_lo
            mstore(add(payload, 0x1140), 0x00000000000000000000000000000000108840158f8f0d1510d8b99af091e4b3) // fixed_comms[0].y_hi
            mstore(add(payload, 0x1160), 0xe4c3960c4ab1847779efa24d0848a474968c250a6c11c66139cbeeec112112e4) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1180), 0x000000000000000000000000000000001192f15b17441c15d4e42d5c10efd974) // fixed_comms[1].x_hi
            mstore(add(payload, 0x11a0), 0x2d1cbab32920a9807be61b7dcec14208fd4a17c091657d80015eebd251139d9b) // fixed_comms[1].x_lo
            mstore(add(payload, 0x11c0), 0x0000000000000000000000000000000011869ff5fc706f8ebd9819cfe258a181) // fixed_comms[1].y_hi
            mstore(add(payload, 0x11e0), 0xff1cb774549656c4757c157d1d9870e3235e3fa39aae076f2aa989041fb3b52e) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1200), 0x0000000000000000000000000000000016175f10f1296e2c4d75de8df8eb5f5a) // fixed_comms[2].x_hi
            mstore(add(payload, 0x1220), 0xf6a5c1709997adb7e8d81c3a3f2263741db4f1ff820d0280e20bd1542e1c408e) // fixed_comms[2].x_lo
            mstore(add(payload, 0x1240), 0x000000000000000000000000000000000836f2c79e3f5f9a45cd44e6ec739f3a) // fixed_comms[2].y_hi
            mstore(add(payload, 0x1260), 0x0c1cda67a7994aa5f80f60cbf179131905796f7681f12f311be5e61c652ce624) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1280), 0x00000000000000000000000000000000046692f6d1421814e3665737eca6b699) // fixed_comms[3].x_hi
            mstore(add(payload, 0x12a0), 0x531a464b37e43f08db6adfc9e2b18d7fe79846fb5503d36d4b36e1bdd6cd3cae) // fixed_comms[3].x_lo
            mstore(add(payload, 0x12c0), 0x000000000000000000000000000000001706fc93f58cfacfd8937ee5ca0c825f) // fixed_comms[3].y_hi
            mstore(add(payload, 0x12e0), 0x4d92e1cfdfd51667b32808bb66b554fc6c130b5457ddc60c7b51ceea770fdf80) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1300), 0x0000000000000000000000000000000002147957e478233f0a1cec897ae89a8a) // fixed_comms[4].x_hi
            mstore(add(payload, 0x1320), 0x3dd5148a5198997b7ffbfe311542647a5e5e69539752025842baaf9f4e25fc16) // fixed_comms[4].x_lo
            mstore(add(payload, 0x1340), 0x0000000000000000000000000000000015a2f59a5036293bae71a6c025418235) // fixed_comms[4].y_hi
            mstore(add(payload, 0x1360), 0x878eef967737b42a22ece594cfd1e3d34ffd28fc626202143a2fa3e9f432e214) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1380), 0x0000000000000000000000000000000019617d1c4415cc6155e914049fc8edbf) // fixed_comms[5].x_hi
            mstore(add(payload, 0x13a0), 0x1fa96f894c4f58e211a8de718470f4ec08f70e1095473394de72f5dfe32544b3) // fixed_comms[5].x_lo
            mstore(add(payload, 0x13c0), 0x00000000000000000000000000000000131381f5abf9163766698f3cd1db261f) // fixed_comms[5].y_hi
            mstore(add(payload, 0x13e0), 0x491a12e66223ef55ce408cab79ede7857153629453ce2a40fe4a78f6fc286058) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1400), 0x00000000000000000000000000000000100486a1d11267f038d28bd3e14f0420) // fixed_comms[6].x_hi
            mstore(add(payload, 0x1420), 0x2bedc7f8922df92b8e727b441dcfee4f5e81204827d7695d66cd1ef762772cb4) // fixed_comms[6].x_lo
            mstore(add(payload, 0x1440), 0x000000000000000000000000000000000ad0a88f59c1ddb661839090b100a7e9) // fixed_comms[6].y_hi
            mstore(add(payload, 0x1460), 0x298b314c378ac9baedf944ecc8be954bf77af9a3cbf58f783f0778ca2a21b2e1) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1480), 0x0000000000000000000000000000000011ddb474c8b6a51a109967019baa1622) // fixed_comms[7].x_hi
            mstore(add(payload, 0x14a0), 0x099e227072d5f75334fe9fa1e2ce933dbbb10cd1d08b3df80ea417dd257998d4) // fixed_comms[7].x_lo
            mstore(add(payload, 0x14c0), 0x0000000000000000000000000000000004aa9fbd0dc1ca8e62ebe2764bfb8c8c) // fixed_comms[7].y_hi
            mstore(add(payload, 0x14e0), 0x752975e6b831acf2081ce5d26adc2846d47e054528f27d6f55a83aa6428808bc) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1500), 0x0000000000000000000000000000000003c7a3d2ad713631b0efdad0a0e34d4f) // fixed_comms[8].x_hi
            mstore(add(payload, 0x1520), 0x238d64419553f62b0da258a6788470f20cf07df185580f278737a6c4106999b4) // fixed_comms[8].x_lo
            mstore(add(payload, 0x1540), 0x0000000000000000000000000000000007d11fbc41d4270b2a773f72af3dc7a1) // fixed_comms[8].y_hi
            mstore(add(payload, 0x1560), 0x6799deefcfbaef9365bbe004333d9c22a1ec7a89dc136ffa43a27dc85763af38) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1580), 0x0000000000000000000000000000000006983c6d7ff6e7cedc534b8575ad951e) // fixed_comms[9].x_hi
            mstore(add(payload, 0x15a0), 0xd8d3927685f5ab810e7fbdbeef7eb33cdb1dfa66383229bc821ca4ff6f867458) // fixed_comms[9].x_lo
            mstore(add(payload, 0x15c0), 0x00000000000000000000000000000000073f1e80b7717814a40cf3631df597f3) // fixed_comms[9].y_hi
            mstore(add(payload, 0x15e0), 0x9007d2acd521eb0114f6193118acf6ac20a0305bbefb13d8e77dca4c02b6f468) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1600), 0x000000000000000000000000000000000473451e80e37c991f479a1cd837804b) // fixed_comms[10].x_hi
            mstore(add(payload, 0x1620), 0xccd1efbcd885795c9351ddd5cd260dce490f345b3a31cfdff82d613fb7f0fbe5) // fixed_comms[10].x_lo
            mstore(add(payload, 0x1640), 0x0000000000000000000000000000000003aaee64471f48f76db3f8c757a60d8d) // fixed_comms[10].y_hi
            mstore(add(payload, 0x1660), 0x8e677f5e8d0ae63c308c8ca40190725be0fd826a627f3c157a0b34ce1687064c) // fixed_comms[10].y_lo
            // Fixed-column commitment 11, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1680), 0x00000000000000000000000000000000013bcd071cba83cd656e6afff4e6d7e7) // fixed_comms[11].x_hi
            mstore(add(payload, 0x16a0), 0x1e08b8680ac4d2bd6ad421aad8a1ad77b26d89abb2e1554e8bbdf4d86e17ceb7) // fixed_comms[11].x_lo
            mstore(add(payload, 0x16c0), 0x0000000000000000000000000000000013e2ade0f7a0953bdb3dcf9d207e9236) // fixed_comms[11].y_hi
            mstore(add(payload, 0x16e0), 0xc56b27ca13b39b000c1c09a8394371e1e47c80d7cdc608dda6f8605d553c0027) // fixed_comms[11].y_lo
            // Fixed-column commitment 12, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1700), 0x000000000000000000000000000000000d33977f7ad32a0508f5baf8269ec5c6) // fixed_comms[12].x_hi
            mstore(add(payload, 0x1720), 0x74dced191624eba71f47198425bea8a51bd430ecac512d09f739add579b6007f) // fixed_comms[12].x_lo
            mstore(add(payload, 0x1740), 0x00000000000000000000000000000000134f8acd3f7b1bd4ddf1bbab27309586) // fixed_comms[12].y_hi
            mstore(add(payload, 0x1760), 0xdf883d3dfb664a87a7fddf307eeaa94cb7542e82e0044586d5631dde26ca5488) // fixed_comms[12].y_lo
            // Fixed-column commitment 13, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1780), 0x0000000000000000000000000000000019ac3d54506e35e05840ec18fc1b25e6) // fixed_comms[13].x_hi
            mstore(add(payload, 0x17a0), 0x82bf616b0a1f17999b34c5efbd47d192bc05cc714a5759049757bf178e3c695e) // fixed_comms[13].x_lo
            mstore(add(payload, 0x17c0), 0x00000000000000000000000000000000189bbac7da18bd81338015938f069210) // fixed_comms[13].y_hi
            mstore(add(payload, 0x17e0), 0xf0f7fe0b70e721a71c54f0abd3e050a488d4e6b8f252466de3dfe4af967e8e5a) // fixed_comms[13].y_lo
            // Fixed-column commitment 14, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1800), 0x0000000000000000000000000000000002a8d46f094157cf69a96221dbe117d6) // fixed_comms[14].x_hi
            mstore(add(payload, 0x1820), 0x3149efd101ad68b70f83e951b23dbc41c73115e9093d2ac63ea4ea7a445fd240) // fixed_comms[14].x_lo
            mstore(add(payload, 0x1840), 0x00000000000000000000000000000000112b605d19c47240a10ca8a2bd018713) // fixed_comms[14].y_hi
            mstore(add(payload, 0x1860), 0x783dc9cc38d9d295a591cb54250426c7d28f5d9a37c5d3101498757d5c6a6769) // fixed_comms[14].y_lo
            // Fixed-column commitment 15, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1880), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].x_hi
            mstore(add(payload, 0x18a0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].x_lo
            mstore(add(payload, 0x18c0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].y_hi
            mstore(add(payload, 0x18e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].y_lo
            // Fixed-column commitment 16, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1900), 0x000000000000000000000000000000000fcb852330356b2511c0aa86efb9ae98) // fixed_comms[16].x_hi
            mstore(add(payload, 0x1920), 0xa611110d872cbc65aa54bfb1f7aa7a7b1643f8026d6abc93c63bf3f9300aa3e0) // fixed_comms[16].x_lo
            mstore(add(payload, 0x1940), 0x00000000000000000000000000000000070f0a2f7e1a5603785f49f99cd5bf87) // fixed_comms[16].y_hi
            mstore(add(payload, 0x1960), 0xcce9adca5af042f9298afe7db5a3b024b3f9e89588f1a0ba4a8d725f40054e9c) // fixed_comms[16].y_lo
            // Fixed-column commitment 17, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1980), 0x0000000000000000000000000000000012b4936be456c42228a8006fa4589d5b) // fixed_comms[17].x_hi
            mstore(add(payload, 0x19a0), 0xdae0dec58835916402c5423ec68b47fdbfd44de94cac324c78ae182a26baab99) // fixed_comms[17].x_lo
            mstore(add(payload, 0x19c0), 0x0000000000000000000000000000000016111b9853236b2f0cf84de1284e6d3b) // fixed_comms[17].y_hi
            mstore(add(payload, 0x19e0), 0x5ce89acd6ef0ff23ddc08a9a5210a8e37f0a121d153b3bbef200bf18d18c8731) // fixed_comms[17].y_lo
            // Fixed-column commitment 18, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1a00), 0x000000000000000000000000000000000dd8d952a565148ac67084ddc9fa54dd) // fixed_comms[18].x_hi
            mstore(add(payload, 0x1a20), 0x3dcd074d7a2439acd77d72109eed454bbae4821d2663c365af7db9ecf85be13f) // fixed_comms[18].x_lo
            mstore(add(payload, 0x1a40), 0x0000000000000000000000000000000001b9e0ac861d67a90bdf50aa9c90ab49) // fixed_comms[18].y_hi
            mstore(add(payload, 0x1a60), 0xa8bcf9b4258db284dd4e8e05a6acc9fcc8e31e196e2a0322be5d7cf54fab1fa4) // fixed_comms[18].y_lo
            // Fixed-column commitment 19, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1a80), 0x00000000000000000000000000000000005c8b75e8c6bed72f08fa001d29944e) // fixed_comms[19].x_hi
            mstore(add(payload, 0x1aa0), 0x759cbcc58bd8542c0105f943ed8688d2e9e64f0cf4b0782697dc2b714d67b6ca) // fixed_comms[19].x_lo
            mstore(add(payload, 0x1ac0), 0x0000000000000000000000000000000005d993fd2816b4f7eb188b252609c548) // fixed_comms[19].y_hi
            mstore(add(payload, 0x1ae0), 0xe7a6d2fb750edbcc51cd47cdf82dffacec4dd66bb96a5e81ae54edb2928368de) // fixed_comms[19].y_lo
            // Fixed-column commitment 20, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1b00), 0x000000000000000000000000000000000ce3d187a0947c654103a2a025c58c26) // fixed_comms[20].x_hi
            mstore(add(payload, 0x1b20), 0x26273845108b694a64638eccc567e509f19cf097d5daa7917482e99c93361f47) // fixed_comms[20].x_lo
            mstore(add(payload, 0x1b40), 0x0000000000000000000000000000000004db71eee853c37f7341b198ae200ef0) // fixed_comms[20].y_hi
            mstore(add(payload, 0x1b60), 0x56fdb5a8f2d56d540bf67c4cc8c5bf8e07e38abcb1b1769c2a24bd8dbffdd0b3) // fixed_comms[20].y_lo
            // Fixed-column commitment 21, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1b80), 0x000000000000000000000000000000000c3a88f16a942a6c1dbaaecfb6c1ea1c) // fixed_comms[21].x_hi
            mstore(add(payload, 0x1ba0), 0xe60ff0e38717dd49864f317867ece0a98ae0962c764edc0cfc4e27dc01971813) // fixed_comms[21].x_lo
            mstore(add(payload, 0x1bc0), 0x00000000000000000000000000000000008d62f59723b6cff3a8a582ea14c64c) // fixed_comms[21].y_hi
            mstore(add(payload, 0x1be0), 0xce9729be672817dddd5c5c8be278353bd58ade6987051fe5d3dd72454340b00b) // fixed_comms[21].y_lo
            // Fixed-column commitment 22, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1c00), 0x00000000000000000000000000000000122f34d669a4e170d15eab5413356b41) // fixed_comms[22].x_hi
            mstore(add(payload, 0x1c20), 0x67426d7ae56af2cdda6191b352cefce1c6366f6aa30adb14c0c81175a25d6d2d) // fixed_comms[22].x_lo
            mstore(add(payload, 0x1c40), 0x000000000000000000000000000000001201380432dcd4a823a3ed46fb79af20) // fixed_comms[22].y_hi
            mstore(add(payload, 0x1c60), 0xa977c2590c49842b74386b84f37736a752210962b83c6db337df96a9a2e00b95) // fixed_comms[22].y_lo
            // Fixed-column commitment 23, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1c80), 0x000000000000000000000000000000000cb7216287619391b928542ec6edb65a) // fixed_comms[23].x_hi
            mstore(add(payload, 0x1ca0), 0xe813c253e21de443b81f015eeb2d84c394d6b9889545875fff1f02cdb7ac0fcf) // fixed_comms[23].x_lo
            mstore(add(payload, 0x1cc0), 0x0000000000000000000000000000000004dc6e260a40d269a0ffe03a522a422c) // fixed_comms[23].y_hi
            mstore(add(payload, 0x1ce0), 0x0c32a3eafb7e55af7a271adadb072e7a8bb7b8b83c54e10da8882c931d606d3b) // fixed_comms[23].y_lo
            // Fixed-column commitment 24, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1d00), 0x000000000000000000000000000000000826345f82ada9a3d95428220b2d758c) // fixed_comms[24].x_hi
            mstore(add(payload, 0x1d20), 0x1cacea09802a2d8f071de92c37b84043286b332b6dce9375e5b965b6f8a9204e) // fixed_comms[24].x_lo
            mstore(add(payload, 0x1d40), 0x00000000000000000000000000000000004827a01b6a8bf577c99d1d359647ba) // fixed_comms[24].y_hi
            mstore(add(payload, 0x1d60), 0x1c79828205d8cc08f599a4e835a7ec2099105571909fe64e8dfdff4f2bbf3ebe) // fixed_comms[24].y_lo
            // Fixed-column commitment 25, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1d80), 0x0000000000000000000000000000000000efb8dccc4657ece08a62dff229d423) // fixed_comms[25].x_hi
            mstore(add(payload, 0x1da0), 0x73755b400b5aadd5607f7345a20360f9e5d96e8ab2280fa2e41a7e83a3b7b97d) // fixed_comms[25].x_lo
            mstore(add(payload, 0x1dc0), 0x000000000000000000000000000000000d2b65751c743cc8e7cac24f352eb43c) // fixed_comms[25].y_hi
            mstore(add(payload, 0x1de0), 0x7819f8df47275c5c5f8f57ab0bd8a3c05749cc4d37a2539d38debfba1b2a628c) // fixed_comms[25].y_lo
            // Fixed-column commitment 26, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1e00), 0x0000000000000000000000000000000018ac0754f2ab36120ab3ad9182e2e643) // fixed_comms[26].x_hi
            mstore(add(payload, 0x1e20), 0xfe02f3fd16c3ff9a9ad69951aa52e5af5a769417785d9b5668a2331a475e4398) // fixed_comms[26].x_lo
            mstore(add(payload, 0x1e40), 0x0000000000000000000000000000000005f90d7c62c3e023bfeccd4923a8f155) // fixed_comms[26].y_hi
            mstore(add(payload, 0x1e60), 0x6b15acec06d921e41eb53f6cf01d2fe7f52e43e67ee519fb384dc31adf9d95fc) // fixed_comms[26].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1e80), 0x000000000000000000000000000000001652c5bcc4a9ae7751c0ce8b4cd07b26) // permutation_comms[0].x_hi
            mstore(add(payload, 0x1ea0), 0xd8a0d79574e5dac8774931df5b4e9c8117cfaf549efd720e841a0486049dd383) // permutation_comms[0].x_lo
            mstore(add(payload, 0x1ec0), 0x0000000000000000000000000000000009fb99f5f388788a5707bf5d9ec719e4) // permutation_comms[0].y_hi
            mstore(add(payload, 0x1ee0), 0x280ac06bb159576d36d2e315388f5d8a18e8e7301dc4acc661eb8c7651544556) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1f00), 0x0000000000000000000000000000000011baf7c6f1b329d02d80a6aa6508e73e) // permutation_comms[1].x_hi
            mstore(add(payload, 0x1f20), 0x36dc56d9a66a037c4f5eb05ae293594129d00411d91a40ee3734328da7af5887) // permutation_comms[1].x_lo
            mstore(add(payload, 0x1f40), 0x0000000000000000000000000000000007a14bc15d605e9a5325304b0a2fe5a1) // permutation_comms[1].y_hi
            mstore(add(payload, 0x1f60), 0xe5607457f2744cf8aa2be3bd2bb1ca4e89121f4cfd3e974b19ae642124382126) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1f80), 0x000000000000000000000000000000000d6a394ae54700709c69978f5f28fc4b) // permutation_comms[2].x_hi
            mstore(add(payload, 0x1fa0), 0xb0b651e7526ac5ff1ad77c57fc976b4b066d4bcce73d415c92cff05cd2157359) // permutation_comms[2].x_lo
            mstore(add(payload, 0x1fc0), 0x000000000000000000000000000000000f961b8f144d4ac65141c8d33391e886) // permutation_comms[2].y_hi
            mstore(add(payload, 0x1fe0), 0xd00eecda6fd75dd01e13a38a659caa678a76e388b100a282fa2c51f95cb0fec4) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2000), 0x000000000000000000000000000000001764a92c1be11764a4d62018bf09b30f) // permutation_comms[3].x_hi
            mstore(add(payload, 0x2020), 0x657a1dd992dc56f14a49c4fc4752c08b833750cacb108f11b81a8a1495e2a00a) // permutation_comms[3].x_lo
            mstore(add(payload, 0x2040), 0x0000000000000000000000000000000006d39451b1c198e2df5c7336b4ad4111) // permutation_comms[3].y_hi
            mstore(add(payload, 0x2060), 0x350df67a6fe0e0668000246f6ede4181eff61d09542760bdebdc54824bb8740c) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2080), 0x000000000000000000000000000000001054210ec0d27f1c4ea1a640758eb656) // permutation_comms[4].x_hi
            mstore(add(payload, 0x20a0), 0xc77b770f8e324362c31c150bb71a0142832ae88f862d10081717eaa830d4bed6) // permutation_comms[4].x_lo
            mstore(add(payload, 0x20c0), 0x0000000000000000000000000000000013e950b107a32231e1723f3ed08fc18b) // permutation_comms[4].y_hi
            mstore(add(payload, 0x20e0), 0xa001618f2d3317249a97e5dc7821cbc1dec8110688ca3a0ca70335927d93f62d) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2100), 0x0000000000000000000000000000000019f4dc49ff77ec4752af8a4eb2c62fce) // permutation_comms[5].x_hi
            mstore(add(payload, 0x2120), 0xe65afb3487338999aebfb27e87729f2dc84e953118b90a1fec5967e2f9ed0913) // permutation_comms[5].x_lo
            mstore(add(payload, 0x2140), 0x000000000000000000000000000000000c3bf4113755a985f69dedf4314c8ed0) // permutation_comms[5].y_hi
            mstore(add(payload, 0x2160), 0xf2be20e8de3090a3d71b512367274d708eaedd490a64efbf9524e5f13c647ec5) // permutation_comms[5].y_lo
            // Permutation commitment 6, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2180), 0x00000000000000000000000000000000124eda5fd162904f0dcccbd27758b3a4) // permutation_comms[6].x_hi
            mstore(add(payload, 0x21a0), 0x44665d36c1ca8b89be7b001dfcee9580128f658dd8698847db0776894f671ba5) // permutation_comms[6].x_lo
            mstore(add(payload, 0x21c0), 0x0000000000000000000000000000000006b996c259c4f9a16537008883be9a3f) // permutation_comms[6].y_hi
            mstore(add(payload, 0x21e0), 0x1c751bfd1d83b6757cc6b39cefb188e8e6d86de8f73620d5e4a61ec07ec06d4d) // permutation_comms[6].y_lo
            // Permutation commitment 7, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2200), 0x00000000000000000000000000000000049d9257719f067dc7876e696b7fe614) // permutation_comms[7].x_hi
            mstore(add(payload, 0x2220), 0x9ceff59d2ce5c05a641f8e8afc8bfc1b4ab1a8fb0c52716dbc0b5229b442b997) // permutation_comms[7].x_lo
            mstore(add(payload, 0x2240), 0x0000000000000000000000000000000000c6a912d4a2456ed05f0f041f8a2eae) // permutation_comms[7].y_hi
            mstore(add(payload, 0x2260), 0xa6b517f8bceb427f3a4949c2cfe7514416ae20c44654174d1e8ae24e9e6c7425) // permutation_comms[7].y_lo
            // Permutation commitment 8, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2280), 0x00000000000000000000000000000000125f8400900526eb57da65433ed5a52e) // permutation_comms[8].x_hi
            mstore(add(payload, 0x22a0), 0x7b4bba1d36355402b6086f4b9d2c60a11a4d085304069ef67b68b8913243ba30) // permutation_comms[8].x_lo
            mstore(add(payload, 0x22c0), 0x000000000000000000000000000000001689526162763ec008bebe96bb4593aa) // permutation_comms[8].y_hi
            mstore(add(payload, 0x22e0), 0x8c39347c7b9e09bea581ce936c5975cdf56f605e13b48f9d251b8f7eecda3e3e) // permutation_comms[8].y_lo
            // Permutation commitment 9, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2300), 0x000000000000000000000000000000000f356e22a1812e75782fd971eff6e4b8) // permutation_comms[9].x_hi
            mstore(add(payload, 0x2320), 0xf19ec07a63c3ddc57c95b8e9ea6dfcac9f42d0146d9626b5c68701568e223b14) // permutation_comms[9].x_lo
            mstore(add(payload, 0x2340), 0x0000000000000000000000000000000012a42aa9769475c448735287cf37e99f) // permutation_comms[9].y_hi
            mstore(add(payload, 0x2360), 0x55a44a374e341e0510ccfafa09162ced050f172459d52381f7bc48df380f6b34) // permutation_comms[9].y_lo
            // Permutation commitment 10, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2380), 0x000000000000000000000000000000000774cfe82f597ab68b1849df795ec5bc) // permutation_comms[10].x_hi
            mstore(add(payload, 0x23a0), 0x2181b31105270ca5fec5b952abcda138941391862a649eb55284860ea35fb443) // permutation_comms[10].x_lo
            mstore(add(payload, 0x23c0), 0x000000000000000000000000000000000da477026a915080622f4cbab8e4b56d) // permutation_comms[10].y_hi
            mstore(add(payload, 0x23e0), 0x23ba946f70ca99552a7e5fbdcf6d81c2f36800a9e58ccb6c1d102e253b5edd3b) // permutation_comms[10].y_lo
            // Permutation commitment 11, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2400), 0x00000000000000000000000000000000101ea9ea337774b018f4f2e39c096cb8) // permutation_comms[11].x_hi
            mstore(add(payload, 0x2420), 0x367a0d38b4aba6ff3a6e050471f7af29522f79d7657c3ab7970720448018e755) // permutation_comms[11].x_lo
            mstore(add(payload, 0x2440), 0x0000000000000000000000000000000006f370194f948f3dda1030f5b04e7ff7) // permutation_comms[11].y_hi
            mstore(add(payload, 0x2460), 0x9bed019e1e82100a49f1fa8083e93c86123afda59e481de14cd06b8a6081e5a8) // permutation_comms[11].y_lo
            // Permutation commitment 12, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2480), 0x00000000000000000000000000000000175c1c1ab1c7042c0cc8b4f4b8f96394) // permutation_comms[12].x_hi
            mstore(add(payload, 0x24a0), 0x4628b177d8d3d2d7a1e0a9e1dfdb841cc02c7dd50e9da5a11417825886e8cff7) // permutation_comms[12].x_lo
            mstore(add(payload, 0x24c0), 0x0000000000000000000000000000000015ecec653e154b9c90a18bfa1574137e) // permutation_comms[12].y_hi
            mstore(add(payload, 0x24e0), 0x2b48663abd6abcf8c696d1a364735137902bcf6b49b0e0f0ec831e0a2feba97d) // permutation_comms[12].y_lo
            // Permutation commitment 13, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2500), 0x0000000000000000000000000000000009f54f7486d58a94b5300d16f96b99e1) // permutation_comms[13].x_hi
            mstore(add(payload, 0x2520), 0x14fb91bf0ebdc47688c8a87804298d1fdf4d0f9fd5b4b2bb9c08d8ebde204646) // permutation_comms[13].x_lo
            mstore(add(payload, 0x2540), 0x0000000000000000000000000000000010d2c74d28dbc0cd5551f53e21d309a4) // permutation_comms[13].y_hi
            mstore(add(payload, 0x2560), 0x42741309a56f937f62ec6e3270c04ec1d769e45a53168b183ba2c14868c2b2fe) // permutation_comms[13].y_lo
            // Permutation commitment 14, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2580), 0x00000000000000000000000000000000004b0e64321d3bc0b297b7891fa6a24a) // permutation_comms[14].x_hi
            mstore(add(payload, 0x25a0), 0xbe4ac5e2d6e74892e8129052af3fb704dd2a252a1fb73d1568e9def4a4bf8790) // permutation_comms[14].x_lo
            mstore(add(payload, 0x25c0), 0x000000000000000000000000000000001275a69091f76087f4ad4298cbb52d4e) // permutation_comms[14].y_hi
            mstore(add(payload, 0x25e0), 0x0e2edebc4df0aea6273c663b774f459e68183d116aef123fa7d774e69e3b371b) // permutation_comms[14].y_lo
            // Permutation commitment 15, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2600), 0x000000000000000000000000000000001602526801c9ce1743380a7b873d4416) // permutation_comms[15].x_hi
            mstore(add(payload, 0x2620), 0xfcbf0d46c0a1d607638f1111831bf10419276a99df58694778eb1e9b5b28ee1e) // permutation_comms[15].x_lo
            mstore(add(payload, 0x2640), 0x0000000000000000000000000000000002998a8fb915f05d36c416a2853258d4) // permutation_comms[15].y_hi
            mstore(add(payload, 0x2660), 0xf9503c9cbecf0546d6b56e9dddb6fe242b8da207222ff0bd9f0bd45b37829403) // permutation_comms[15].y_lo
            // Permutation commitment 16, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2680), 0x00000000000000000000000000000000144bf350086fb366482d44ae510b3f05) // permutation_comms[16].x_hi
            mstore(add(payload, 0x26a0), 0x43e7d2dcffcda4f1f5100806568dd74e70eeb5ae876674ece84efa23708d8d58) // permutation_comms[16].x_lo
            mstore(add(payload, 0x26c0), 0x00000000000000000000000000000000036969a05060b4752f19c523bbda3153) // permutation_comms[16].y_hi
            mstore(add(payload, 0x26e0), 0x4987230267df5be47ffaefa1eeb8a44a972d17d3742ea08df2759ad61f3ef822) // permutation_comms[16].y_lo
            // Permutation commitment 17, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2700), 0x000000000000000000000000000000000e4a5fd86ccac550f23dfa2a6f7fc281) // permutation_comms[17].x_hi
            mstore(add(payload, 0x2720), 0x42a3dd4f079c114125822ee7413a8de8c9c90d7331a33a8761956e52d9679412) // permutation_comms[17].x_lo
            mstore(add(payload, 0x2740), 0x000000000000000000000000000000000b01a3dee22996e780b8122eaa446fc1) // permutation_comms[17].y_hi
            mstore(add(payload, 0x2760), 0x693c05363812322e7adbd966730d1dd6542d5b973f2aa963d6ab531fa133ee5a) // permutation_comms[17].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x2781)
        }
    }
}