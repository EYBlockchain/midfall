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
            mstore(add(payload, 0x0000), 0x5ed932550c66e39c945e4978b0dbfaf53fe1b79885b4f2f63cba54745f0abc55) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000001) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000007) // k
            mstore(add(payload, 0x0060), 0x7305cc04834a424da2d36457f98e9455491628baf9fe5f4701ffffff02000001) // n_inv
            mstore(add(payload, 0x0080), 0x6898111413588742b7c68b4d7fdd60d098d0caac87f5713c5130c2c1660125be) // omega
            mstore(add(payload, 0x00a0), 0x60c7efec34093e9a725ce48f79bf9cd60081066e578d78bf6207cd2f20df9d12) // omega_inv
            mstore(add(payload, 0x00c0), 0x18780c47d9f8e63309b97ddd04dcc90920b2b183f7ec0b194222925245f4e2fb) // omega_inv_to_l
            mstore(add(payload, 0x00e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // has_accumulator
            mstore(add(payload, 0x0100), 0x0000000000000000000000000000000000000000000000000000000000000000) // acc_offset
            mstore(add(payload, 0x0120), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limbs
            mstore(add(payload, 0x0140), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limb_bits
            mstore(add(payload, 0x0160), 0xea627699e8d51a20f9966674c02fb8e07d3ee7b6501138f5b12534f898a40e44) // quotient_manifest_hash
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
            mstore(add(payload, 0x0400), 0x1f00000000000000000000000000000000000000000000000000000000000000) // quotient_program
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0420), 0x0000000000000000000000000000000008a19eb1aca29f97d0c957319d8d7802) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0440), 0x27f9d93bc8e654f9e1f1d3df811a827e28e0f8c087ee9d7187d2e7a39e2fb370) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0460), 0x00000000000000000000000000000000177f9688c2ffa768b8d49d61962361f6) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0480), 0x414ec93000f5f332e9389df2f857da6977966898a0cabfbf3da6ee8e1e5ad34d) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04a0), 0x000000000000000000000000000000000ba1d58ab57f03a2f0fb34066293e82a) // fixed_comms[1].x_hi
            mstore(add(payload, 0x04c0), 0x92731977065f51dd79b6923efd789e075e10952644d422f14ec7ccadf67530c5) // fixed_comms[1].x_lo
            mstore(add(payload, 0x04e0), 0x000000000000000000000000000000000d7dc8135498def1fa9757d49a4f7b04) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0500), 0xd8ecfeea4d57ca40e5d8044716f39d2ab9d201ddb40dee1d75add2b6411c249b) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0520), 0x00000000000000000000000000000000011d54fe8d4bb182b91ee4e262213ffa) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0540), 0xbb6ee05f3c6d9fca5ac939d45f5151f9ba33e9de76791932bf780fba93c5b39c) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0560), 0x000000000000000000000000000000000776986f697ab7ef5941882e22128506) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0580), 0xa9e2de47da63bc6755e0ff110aa0b353835f4fd8b4d593f32a48a1be266cc20f) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05a0), 0x00000000000000000000000000000000186e29f43c3e56977be0df0d6769b265) // fixed_comms[3].x_hi
            mstore(add(payload, 0x05c0), 0x388ea401bfc56d47869b44c994ea196c7ba2b0e2023a23aac95b5a39751bc5c6) // fixed_comms[3].x_lo
            mstore(add(payload, 0x05e0), 0x0000000000000000000000000000000002007619dc5ba4c8dc6f77ace044b4ef) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0600), 0x4310ef79b9e03be709ddfd75816ad4d02c9691923a35765d03998176ec5acefc) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0620), 0x00000000000000000000000000000000038d9ea743b2bf786e6ad628158bc7bb) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0640), 0x7c3b4cd7738b1386b1a9daad4d4116fa21a3abff66d7bcacc9d64d2dc3b25a3e) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0660), 0x000000000000000000000000000000000ec1baec22d6ea05ab9a5cfe9c3d3c92) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0680), 0x8601bc481ecaa8e1a142986e693ea79646a1c9efa884fb799410c45800bc365e) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06a0), 0x000000000000000000000000000000000863db93f8cdd6d3ad5e4842277306d8) // fixed_comms[5].x_hi
            mstore(add(payload, 0x06c0), 0xf0d858e09135307c0355d26ab75c7c38c7c890f33b21aa5bae601e7ec5a415b7) // fixed_comms[5].x_lo
            mstore(add(payload, 0x06e0), 0x000000000000000000000000000000000d2c5d693f0acaa26957a86b146827b5) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0700), 0x25632a822befe8dad357bb2c71a5ecb6dc015cf3e891f133621c2a9776d87be4) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0720), 0x000000000000000000000000000000000b30b180e8c8a9a996c102501380581e) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0740), 0xe4573bc96be7f4fc6623348e99ca8fa832de442ba1cdf6e0cda2cc4719549232) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0760), 0x0000000000000000000000000000000003e8bc00648f021bd9dbabda300e0cd4) // fixed_comms[6].y_hi
            mstore(add(payload, 0x0780), 0x88d9af37e8ab046b9f1ac4c6952a2f964516062146a781064ddfe0f84c51c5a0) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07a0), 0x0000000000000000000000000000000001eb3678e1c665c11ad3c5be8ed7841c) // fixed_comms[7].x_hi
            mstore(add(payload, 0x07c0), 0x6a673db992ad922d5f0eedef2e33407a1e7bacfd026c1acc580b2ada50c8a539) // fixed_comms[7].x_lo
            mstore(add(payload, 0x07e0), 0x000000000000000000000000000000000a6f3844353c66c3415bae0714ba2ebd) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0800), 0xa7bb55900d0e9ac0b4afdde9001afcc2be93b0215209fcc9f3b38f1b6b4edafd) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0820), 0x00000000000000000000000000000000102dc109e293709b96aefd68024bccec) // fixed_comms[8].x_hi
            mstore(add(payload, 0x0840), 0x47898110ffc2a00b641c76e5e2ff6cd9956909237162fa07f507a98513e7ecb3) // fixed_comms[8].x_lo
            mstore(add(payload, 0x0860), 0x00000000000000000000000000000000129747ed83efdb3f0f3fc0367095fa66) // fixed_comms[8].y_hi
            mstore(add(payload, 0x0880), 0x8a398c14a55831c6c42731f1d1723f57ed0015ea17105fa693bc5d9b32e9c67c) // fixed_comms[8].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x08a1)
        }
    }
}