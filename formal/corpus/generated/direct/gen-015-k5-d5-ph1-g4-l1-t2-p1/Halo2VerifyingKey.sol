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
            mstore(add(payload, 0x0000), 0x069057e133690009a085e11ee5a6454077e329901a233dbeb7b1249f164c0370) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000001) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000005) // k
            mstore(add(payload, 0x0060), 0x704e3a189050915df1a00947c954c945291fb6e2e7fe691f07ffffff08000001) // n_inv
            mstore(add(payload, 0x0080), 0x50e0903a157988bab4bcd40e22f55448bf6e88fb4c38fb8a360c60997369df4e) // omega
            mstore(add(payload, 0x00a0), 0x5e73ed8c432405d0ae25b21df6c52b2a6c7876bf0928e68fae34a81e1cfca2ec) // omega_inv
            mstore(add(payload, 0x00c0), 0x551115b4607e449bd66c91d61832fc60bd43389604eeaf5a7f847ee47dc08d74) // omega_inv_to_l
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
            mstore(add(payload, 0x0420), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffff3e) // QC_1 = (-195)
            mstore(add(payload, 0x0440), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffffbc) // QC_2 = (-69)
            mstore(add(payload, 0x0460), 0x533f9e125f6dabbf61755b2ad62aef95252de073a56b0c0eabf17f58416faa66) // QC_3 = 0x533f9e125f6dabbf61755b2ad62aef95252de073a56b0c0eabf17f58416faa66
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0480), 0x0000000000000000000000000000000008cfbe512e66bf3730b8c6c658ad8162) // fixed_comms[0].x_hi
            mstore(add(payload, 0x04a0), 0x35106626eef01b34fd160628f4f1370e9720d0e0fd5333e62206f93ee353fcb1) // fixed_comms[0].x_lo
            mstore(add(payload, 0x04c0), 0x0000000000000000000000000000000005692cd95c9a7b42a8cb1687123f1fb8) // fixed_comms[0].y_hi
            mstore(add(payload, 0x04e0), 0xb17b704142505da930a6a0d653dbd51d09c432308381b5e86d52fa0843e9367d) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0500), 0x0000000000000000000000000000000013a756e8775dd7f2bc5f699da66a113b) // fixed_comms[1].x_hi
            mstore(add(payload, 0x0520), 0x5855c97526cbbde3893197cfbe543bb89f63e91a63aced3b5add4f0671c0f9c8) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0540), 0x000000000000000000000000000000000260c91d2db670116e3c7182bdffbc03) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0560), 0x2f99998330fd48738c74aa62600afabaab36bf4ff2aa53f11cad2c99a9a2a607) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0580), 0x0000000000000000000000000000000013a756e8775dd7f2bc5f699da66a113b) // fixed_comms[2].x_hi
            mstore(add(payload, 0x05a0), 0x5855c97526cbbde3893197cfbe543bb89f63e91a63aced3b5add4f0671c0f9c8) // fixed_comms[2].x_lo
            mstore(add(payload, 0x05c0), 0x000000000000000000000000000000000260c91d2db670116e3c7182bdffbc03) // fixed_comms[2].y_hi
            mstore(add(payload, 0x05e0), 0x2f99998330fd48738c74aa62600afabaab36bf4ff2aa53f11cad2c99a9a2a607) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0600), 0x00000000000000000000000000000000103814e72b43ebdacec0c4aee23296f4) // fixed_comms[3].x_hi
            mstore(add(payload, 0x0620), 0xa3527f08c959dea834381d4a3a37bff0d3c6a44f5e413f4fc18a3799a1365e4c) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0640), 0x000000000000000000000000000000000b7a7ccceb7e1743ccc516417047eb88) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0660), 0xd69cfe38cc524ea930b049b54d454e1fd0c26a5a09b0fb520f3a86e29bf74c99) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0680), 0x000000000000000000000000000000001490018144c3fa5717de52f26bf326cd) // fixed_comms[4].x_hi
            mstore(add(payload, 0x06a0), 0x84cd256dd73337804dbdfbe9b15bd6f87e9ccb15e4b094f46ec40a584ca22edb) // fixed_comms[4].x_lo
            mstore(add(payload, 0x06c0), 0x0000000000000000000000000000000008506360e1a3febe7cd87dc3a1a93df5) // fixed_comms[4].y_hi
            mstore(add(payload, 0x06e0), 0x19f56f5116bae800179cd68384ed01788d4780a0d76e9de327ea258ee0b2569b) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0700), 0x000000000000000000000000000000000aa5cf031bc041d34971a32660f976d0) // fixed_comms[5].x_hi
            mstore(add(payload, 0x0720), 0xe9a5546f610bc198d52f981463d3c72092592f32dc423d0d3eb16e284cf6826b) // fixed_comms[5].x_lo
            mstore(add(payload, 0x0740), 0x00000000000000000000000000000000071689ecc71ea5af342ee0f6a6b6e9ad) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0760), 0x48668831c5548e90dec6dce7597c5768fa376f9ec488d6ffa97133c7c2cd688a) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0780), 0x000000000000000000000000000000000bcc9a84e07ca95bdb42f2fc9de60987) // fixed_comms[6].x_hi
            mstore(add(payload, 0x07a0), 0x4eb9280a36c65e154f7e133203aa4b58f3ed977682491d861c7043f1cbc4c670) // fixed_comms[6].x_lo
            mstore(add(payload, 0x07c0), 0x000000000000000000000000000000000ca02107c3d4faee0a0a873ea9f37030) // fixed_comms[6].y_hi
            mstore(add(payload, 0x07e0), 0x8782814b2b38e3bbe54162d850d9f8c1a92a942cab2a3588987c0ff8ecdf07cc) // fixed_comms[6].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0800), 0x00000000000000000000000000000000064705d762e892b56fa3cc51db9ad0d8) // permutation_comms[0].x_hi
            mstore(add(payload, 0x0820), 0x4feb0c87ddad65ec4b3172b242fdaa4bb6e4afe628822221dd6edbfcae1cf56d) // permutation_comms[0].x_lo
            mstore(add(payload, 0x0840), 0x000000000000000000000000000000000f66964c459f3407ef6dddc7356a0750) // permutation_comms[0].y_hi
            mstore(add(payload, 0x0860), 0x39347b08473f65c5b512f0f9ad8987af44da82119dd2121500b9b484caa72d3a) // permutation_comms[0].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x0881)
        }
    }
}