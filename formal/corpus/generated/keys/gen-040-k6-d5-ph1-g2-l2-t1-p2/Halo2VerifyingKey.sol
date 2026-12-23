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
            mstore(add(payload, 0x0000), 0x413f8f71f96af776f8e4fa0d9278f692b6825a1c72a3c21cbf7ecece7410668e) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000001) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000006) // k
            mstore(add(payload, 0x0060), 0x721df0b5dcf70753126cf0a7e97b50a53e6ead72f3fe628f03ffffff04000001) // n_inv
            mstore(add(payload, 0x0080), 0x45af6345ec055e4d14a1e27164d8fdbd2d967f4be2f951558140d032f0a9ee53) // omega
            mstore(add(payload, 0x00a0), 0x640d097461a2eeaf4e84b3cd7dc75b61db872ef3dce28e788d28c143168bba2c) // omega_inv
            mstore(add(payload, 0x00c0), 0x6f70f5e67a06fbd88f907adac98af5480e6466930923ab7811a43132b1888c36) // omega_inv_to_l
            mstore(add(payload, 0x00e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // has_accumulator
            mstore(add(payload, 0x0100), 0x0000000000000000000000000000000000000000000000000000000000000000) // acc_offset
            mstore(add(payload, 0x0120), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limbs
            mstore(add(payload, 0x0140), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limb_bits
            mstore(add(payload, 0x0160), 0xb1253cfe5be85b1e3b8a5d88c3cb5e8e66d93cc04ef8b97a07ca5324d112fcaf) // quotient_manifest_hash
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
            mstore(add(payload, 0x0400), 0x191f000000000000000000000000000000000000000000000000000000000000) // quotient_program
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0420), 0x00000000000000000000000000000000039ef304d12151602da012a6c39ec2f4) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0440), 0xa55769424abb6210a7e507124048033175f3b86c23a902708d8c3448f19d1d8b) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0460), 0x000000000000000000000000000000000c216dd5fd4f301b1dd52f8edeacfefa) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0480), 0x432d0b733a01251343c6e743bb755b2a7f73fceccc1d0479cd8f2cf570685882) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04a0), 0x000000000000000000000000000000000defd217177211e31a3ccc92e45c245c) // fixed_comms[1].x_hi
            mstore(add(payload, 0x04c0), 0xd2cb0b700ce8f3c503c2c1a7cf1eb99a429a05e1e37edc2bf0751d2b94af5dcc) // fixed_comms[1].x_lo
            mstore(add(payload, 0x04e0), 0x0000000000000000000000000000000019be209e3e4da8fe8623231345f1f4f9) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0500), 0xb9d2ecc6158519498d25ac96d8522cb7ad81c7668c554297b7909b396b4b4b38) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0520), 0x000000000000000000000000000000000e04cd5ec2276bdef234a457a7024b01) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0540), 0x2a7f789a5d4ffe16de7e6e6104173b740e13e592b41dbcc6f0dc305563b20f99) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0560), 0x000000000000000000000000000000000613c4aa77cadd912cf5959f9a35a0f9) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0580), 0xef4df5c5b61e77c337b81b9775f89da3377232fbc796d9143a2125ab6fa4cf32) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05a0), 0x0000000000000000000000000000000003cf2376f2574b836b335421e28e9cf2) // fixed_comms[3].x_hi
            mstore(add(payload, 0x05c0), 0x2acd6d4a8d680052ca32ec2102b99a286d27663e21dd90d99823e327e7f2190e) // fixed_comms[3].x_lo
            mstore(add(payload, 0x05e0), 0x0000000000000000000000000000000017b75a78d80b6b3c1356b419a3ce1d14) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0600), 0x39eb58d93bbeab399a3a8a700412e8ca13ebc4ba5d0f57dd20ead2924c183892) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0620), 0x000000000000000000000000000000000086c0d9ba5e9791b75ac77c8cec58e3) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0640), 0x9b3295f1b46d42e4e61bc06b0b77ebc1abb9a062cf57e510447ba15f97bb3f4e) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0660), 0x000000000000000000000000000000000938f7c4b3c6fc2be29719cb6560d864) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0680), 0x2aec0f59674a488352a8ed066392cf7f99d8eb65170bdefc2977ca5e43cf4be7) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06a0), 0x000000000000000000000000000000000136b5195d1f709d5c9f844062ba85f6) // fixed_comms[5].x_hi
            mstore(add(payload, 0x06c0), 0xdb510322e9d305300e0893be18e7f6caa8aec9557bf633582689902de327af0f) // fixed_comms[5].x_lo
            mstore(add(payload, 0x06e0), 0x0000000000000000000000000000000013ebd42cabdf547d1df779581a74a9d0) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0700), 0x2826542c6278de80af639a98d77d58dc23d8f09d4590176acc01733b0982d969) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0720), 0x0000000000000000000000000000000010e88c38766a4f2911795700e16d797d) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0740), 0xdf8c8b1110a9a2f384fa195a92d69f74167c9ced2da66cc0b85c198d19427183) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0760), 0x000000000000000000000000000000001696a392504774dc853a971f73dff7a2) // fixed_comms[6].y_hi
            mstore(add(payload, 0x0780), 0x0d2eac0c05e68ed07c81148f7c6c575b05ddc1b557592cc9acada5aa3534ca5f) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07a0), 0x0000000000000000000000000000000012af55fdb056de1c6591781c394cfd01) // fixed_comms[7].x_hi
            mstore(add(payload, 0x07c0), 0x0a3de873569ef5357f61a52963804abbc8ff62c34457f61f60cc1885d006ed30) // fixed_comms[7].x_lo
            mstore(add(payload, 0x07e0), 0x0000000000000000000000000000000018ce898eed9d03e888008474d95cca37) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0800), 0x47defd2a29833e9a2013d79e7feb0ed901dedb5b0457259fb32b8c2170c012af) // fixed_comms[7].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0820), 0x000000000000000000000000000000000d2d4fd9a92eacc4e3541e57e5909727) // permutation_comms[0].x_hi
            mstore(add(payload, 0x0840), 0x670f1f9b738d9a9f3c3c5f4c3461cdbce23b929554293ac5b70c076f20131394) // permutation_comms[0].x_lo
            mstore(add(payload, 0x0860), 0x0000000000000000000000000000000009ac0a98a6cc67fa234300a0096efc7a) // permutation_comms[0].y_hi
            mstore(add(payload, 0x0880), 0x4957a4a6426508c5043903964b8ca6b251196761c7e70ccc2a2ce32a96bb58e7) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08a0), 0x000000000000000000000000000000000378da24572d21f3152e0f34f52c4455) // permutation_comms[1].x_hi
            mstore(add(payload, 0x08c0), 0xc3894133c59ecd7ea61b8f8aeb44564eb6fc0e45d897dbc624cf83999fb9a9c5) // permutation_comms[1].x_lo
            mstore(add(payload, 0x08e0), 0x000000000000000000000000000000000e4c67ce2e33832933d9792ca893a82e) // permutation_comms[1].y_hi
            mstore(add(payload, 0x0900), 0xde502564cc3f257fe6cb3dd614dd4ffc6a0738381a0f72cae4b40d8f9248e2c7) // permutation_comms[1].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x0921)
        }
    }
}