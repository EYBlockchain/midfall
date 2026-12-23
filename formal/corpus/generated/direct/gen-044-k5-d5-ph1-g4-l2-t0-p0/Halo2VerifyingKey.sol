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
            mstore(add(payload, 0x0000), 0x06bc52bdf12b8cd07bf93bff9007854f93e5fcce644dc46d8b4ff8545dfe0e88) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000003) // num_instances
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
            mstore(add(payload, 0x0420), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffff7c) // QC_1 = (-133)
            mstore(add(payload, 0x0440), 0x364c1993a0f2b18a325289ffc40052e0af4c513f71e0c509b08ae2b133bdfe69) // QC_2 = 0x364c1993a0f2b18a325289ffc40052e0af4c513f71e0c509b08ae2b133bdfe69
            mstore(add(payload, 0x0460), 0x5d6925d97aad617f6c63f1beb7dea09bf28a9c119874458846f52e1416cf36c1) // QC_3 = 0x5d6925d97aad617f6c63f1beb7dea09bf28a9c119874458846f52e1416cf36c1
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0480), 0x00000000000000000000000000000000057fbb6182566b8b96e6346d7beedacd) // fixed_comms[0].x_hi
            mstore(add(payload, 0x04a0), 0xd04136cf20d026498dfda5b3a8ca66bdf38283216a97364e2be2dfe4b62cbe81) // fixed_comms[0].x_lo
            mstore(add(payload, 0x04c0), 0x00000000000000000000000000000000149a1a17e26173a33a025a662144c673) // fixed_comms[0].y_hi
            mstore(add(payload, 0x04e0), 0xa89578e11a629d0bb8e0db81ed351467c01a1969e19005d325dd89e4c98bfba2) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0500), 0x000000000000000000000000000000000af9c3a740a7dc5797bafc0036fc4252) // fixed_comms[1].x_hi
            mstore(add(payload, 0x0520), 0x719ef49506696e9ca3eee07f07b2c189686eafe7b03cef19cd814b3d3625f408) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0540), 0x000000000000000000000000000000000a5cdf821c33f2da5a5d4a713c2ccc1a) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0560), 0xf5a6c9335b1eaf3cc6e697c6be584f69cbf22b580320e4fb3356016950ce2cc9) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0580), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[2].x_hi
            mstore(add(payload, 0x05a0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[2].x_lo
            mstore(add(payload, 0x05c0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[2].y_hi
            mstore(add(payload, 0x05e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0600), 0x000000000000000000000000000000000e4cbaf07a91068a9287833626a9d00c) // fixed_comms[3].x_hi
            mstore(add(payload, 0x0620), 0x6f9e9fb4455c526916f70e32eb5e906ffdee7b749c3a231875bbd37d8b8f582e) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0640), 0x000000000000000000000000000000000311092011599b940e8cf1356b135982) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0660), 0x018296cd416b7766c4e45b02f003af842145a5ce972ffd543f2874134e7b69fe) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0680), 0x000000000000000000000000000000000be050d74e713356c255e71ee19ae65d) // fixed_comms[4].x_hi
            mstore(add(payload, 0x06a0), 0xcaa62d2b76611cb031b9b25731ae5772081b4a7aad6564e645470b90ab8864d2) // fixed_comms[4].x_lo
            mstore(add(payload, 0x06c0), 0x000000000000000000000000000000000d4ef696de13d760d574990b72b2c11a) // fixed_comms[4].y_hi
            mstore(add(payload, 0x06e0), 0xa7872213b6b980ebfa05c6d102b338bc29e367770a2f9d8e789fcc976aebd884) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0700), 0x00000000000000000000000000000000081b5eaaf72e44590fbf59581af2395e) // fixed_comms[5].x_hi
            mstore(add(payload, 0x0720), 0x73098a68767ae215783b55a60e77ca1a28406101163e7529f461584f86f314b2) // fixed_comms[5].x_lo
            mstore(add(payload, 0x0740), 0x000000000000000000000000000000000228721957ec042578462a3ff2097020) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0760), 0xbf7bcb873e76d715fe068b68601475c38cbb08de6a71f2cccd863f175fd65085) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0780), 0x0000000000000000000000000000000011ca76adf9916b27171249c61c8690cf) // fixed_comms[6].x_hi
            mstore(add(payload, 0x07a0), 0x82c43a3d506ea938b4fa195bd37c56fab21bb7251c993fe585dbeae90ea93b17) // fixed_comms[6].x_lo
            mstore(add(payload, 0x07c0), 0x000000000000000000000000000000000a72b4da054bbb63af9e695a9019be4d) // fixed_comms[6].y_hi
            mstore(add(payload, 0x07e0), 0x8a14fd7482553ad6e3e5c5e323cdaecbedf6dd6a26beebcdeca16b942abcff58) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0800), 0x000000000000000000000000000000000c857635ca4aeef3a808fdd935d7dd34) // fixed_comms[7].x_hi
            mstore(add(payload, 0x0820), 0x8c30f5c7fdb314f390dabe1ca9f2df0e5ad7111609e710b77fedd4e4ca7d1fe2) // fixed_comms[7].x_lo
            mstore(add(payload, 0x0840), 0x000000000000000000000000000000000af5efd623ce5457d200b59f0bf51cb9) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0860), 0xbcd81f5a05bf2cbca18ec05de0cebf0d93d53fa524e4c93179cde45b120124b1) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0880), 0x000000000000000000000000000000000dd6664d13b1885c22281fc551c6fc4f) // fixed_comms[8].x_hi
            mstore(add(payload, 0x08a0), 0x5b5609b2931969266cb1a00c515f0adfc4876212557d150b7885a0bc7da94769) // fixed_comms[8].x_lo
            mstore(add(payload, 0x08c0), 0x000000000000000000000000000000000a6d378e1e9effc97d9566a3bf9954a8) // fixed_comms[8].y_hi
            mstore(add(payload, 0x08e0), 0xf3ec91144206089719cb9f0aa83efb44894dd5bd3d64f2fd0431f48f681393b4) // fixed_comms[8].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x0901)
        }
    }
}