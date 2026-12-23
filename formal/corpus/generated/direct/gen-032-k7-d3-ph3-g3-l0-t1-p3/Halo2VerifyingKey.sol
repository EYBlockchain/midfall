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
            mstore(add(payload, 0x0000), 0x716507ab90c25620cbdc24cd689ea96158db4950ba9c34c4560e41e1bc492bae) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000008) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000007) // k
            mstore(add(payload, 0x0060), 0x7305cc04834a424da2d36457f98e9455491628baf9fe5f4701ffffff02000001) // n_inv
            mstore(add(payload, 0x0080), 0x6898111413588742b7c68b4d7fdd60d098d0caac87f5713c5130c2c1660125be) // omega
            mstore(add(payload, 0x00a0), 0x60c7efec34093e9a725ce48f79bf9cd60081066e578d78bf6207cd2f20df9d12) // omega_inv
            mstore(add(payload, 0x00c0), 0x3b25b475ab91194b687a73c92f188612fc010d53ccb225425e544cdf4c887948) // omega_inv_to_l
            mstore(add(payload, 0x00e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // has_accumulator
            mstore(add(payload, 0x0100), 0x0000000000000000000000000000000000000000000000000000000000000000) // acc_offset
            mstore(add(payload, 0x0120), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limbs
            mstore(add(payload, 0x0140), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limb_bits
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
            // scalar constants QC_i of the identity trees, by first use
            mstore(add(payload, 0x0400), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000) // QC_0 = (-1)
            mstore(add(payload, 0x0420), 0x17f9890889c17a411493b084f7eac9b13182168b739a69a9dd163c9370754e78) // QC_1 = 0x17f9890889c17a411493b084f7eac9b13182168b739a69a9dd163c9370754e78
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0440), 0x000000000000000000000000000000000f5a0e37d88f891575ff159b0da91e49) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0460), 0x6907dfeb5e751c7e47c503af25476962ce8b0dfe3e23c90eee4016be27553579) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0480), 0x000000000000000000000000000000000b9b012023cb53636d45ed40e47ede0b) // fixed_comms[0].y_hi
            mstore(add(payload, 0x04a0), 0xaf38ae75ed08de19585b9cac4efe6b440cc196487504359490493988d7f8416d) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04c0), 0x00000000000000000000000000000000122b0f8159046ca5b1f26b466b1f7830) // fixed_comms[1].x_hi
            mstore(add(payload, 0x04e0), 0x18ec9128e25eba953748ab91d6af0890e9213f4e404416299b6c5275f8f6bdca) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0500), 0x000000000000000000000000000000001276670ec86f93f2e454b41b555387d5) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0520), 0xf5574fd579d5ceb34e82f4712424c1b02d0f9ecbaf05c40a503fb5470745f40a) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0540), 0x0000000000000000000000000000000011f809e3e97afbc78dacd99b43832a7e) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0560), 0x0c9c61176f1a223895f2d05457e4910d12d46cfa566e264658c6b0543487c949) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0580), 0x000000000000000000000000000000000ef331e2e894001da1ea93b95029379e) // fixed_comms[2].y_hi
            mstore(add(payload, 0x05a0), 0xfc0c88b1f5b7be5ed7e3e9b9cf1b640eb2e4494386a201673711dbefead50bff) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05c0), 0x00000000000000000000000000000000061f63ee4be9bdd3b58e9c06405c4ac6) // fixed_comms[3].x_hi
            mstore(add(payload, 0x05e0), 0x9287632d4aed28245af06745c53fa22808c4b4f482d1d50fb2d9dad07e7a0288) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0600), 0x0000000000000000000000000000000018bdc462b73150b5ee55d105529aaef2) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0620), 0xbafc34e730fc154d24c33a9dffd710bc34f2e7ef332c77edc4400d060b3f9063) // fixed_comms[3].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0640), 0x00000000000000000000000000000000064705d762e892b56fa3cc51db9ad0d8) // permutation_comms[0].x_hi
            mstore(add(payload, 0x0660), 0x4feb0c87ddad65ec4b3172b242fdaa4bb6e4afe628822221dd6edbfcae1cf56d) // permutation_comms[0].x_lo
            mstore(add(payload, 0x0680), 0x000000000000000000000000000000000f66964c459f3407ef6dddc7356a0750) // permutation_comms[0].y_hi
            mstore(add(payload, 0x06a0), 0x39347b08473f65c5b512f0f9ad8987af44da82119dd2121500b9b484caa72d3a) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06c0), 0x000000000000000000000000000000000378da24572d21f3152e0f34f52c4455) // permutation_comms[1].x_hi
            mstore(add(payload, 0x06e0), 0xc3894133c59ecd7ea61b8f8aeb44564eb6fc0e45d897dbc624cf83999fb9a9c5) // permutation_comms[1].x_lo
            mstore(add(payload, 0x0700), 0x000000000000000000000000000000000e4c67ce2e33832933d9792ca893a82e) // permutation_comms[1].y_hi
            mstore(add(payload, 0x0720), 0xde502564cc3f257fe6cb3dd614dd4ffc6a0738381a0f72cae4b40d8f9248e2c7) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0740), 0x000000000000000000000000000000000a54d9abb1c75024bb2d6b9a396ecdd7) // permutation_comms[2].x_hi
            mstore(add(payload, 0x0760), 0x395c67de8c05e907733e2c0ef741b305b19fe7b7844bf02e0b288fe54ac81908) // permutation_comms[2].x_lo
            mstore(add(payload, 0x0780), 0x00000000000000000000000000000000033e6a56ae9b629892c9a9dca711db4e) // permutation_comms[2].y_hi
            mstore(add(payload, 0x07a0), 0xb3f9a38a3d3918d9eec392b23b3e9128b8ddb0b008fa5db220c69a477aba904c) // permutation_comms[2].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x07c1)
        }
    }
}