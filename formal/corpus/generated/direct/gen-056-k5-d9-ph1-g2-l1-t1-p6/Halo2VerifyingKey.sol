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
            mstore(add(payload, 0x0000), 0x035005d53ca09f5d2af4ce9ed6b47b818a5137294d79b2bc9c7838f6fcec1bb8) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000005) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000005) // k
            mstore(add(payload, 0x0060), 0x704e3a189050915df1a00947c954c945291fb6e2e7fe691f07ffffff08000001) // n_inv
            mstore(add(payload, 0x0080), 0x50e0903a157988bab4bcd40e22f55448bf6e88fb4c38fb8a360c60997369df4e) // omega
            mstore(add(payload, 0x00a0), 0x5e73ed8c432405d0ae25b21df6c52b2a6c7876bf0928e68fae34a81e1cfca2ec) // omega_inv
            mstore(add(payload, 0x00c0), 0x1cfa4b9a3c48cf47ecaed406f9fc1065f116d26dfeb2f7ee7d19743e43af5772) // omega_inv_to_l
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
            mstore(add(payload, 0x0400), 0x1547aacc7abdd34939ba4a0a02ffc44e7a54c579b4d65433d7ea8ae4d3a6a282) // QC_0 = 0x1547aacc7abdd34939ba4a0a02ffc44e7a54c579b4d65433d7ea8ae4d3a6a282
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0420), 0x0000000000000000000000000000000017bd2cc6de01f2eeda07da7e8f3d22a9) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0440), 0xe0a7daf2fe553b62af6886f7456d3bfbeadbb6a3cfe97a83623317804418db0c) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0460), 0x00000000000000000000000000000000012c6aa37184a22d3c457d252a11a3dd) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0480), 0xa8065b5727b61a66358ea4ebc69af96d306b4eb2566594de3c729f87b7c661bb) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04a0), 0x000000000000000000000000000000000d137822b50d6e85ac730ade797d74e7) // fixed_comms[1].x_hi
            mstore(add(payload, 0x04c0), 0x1f9b1072af64dd075204db56ff2e20e8b46442f5dd417fd22168fa22c2c70c7e) // fixed_comms[1].x_lo
            mstore(add(payload, 0x04e0), 0x00000000000000000000000000000000103f64f935bb9d78ee6f79fabf15927d) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0500), 0xdf63a54197e4fded764b45704b87be50615ceda0dac1c6a2546eb131972399dc) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0520), 0x000000000000000000000000000000000fa84e30e1ae41f246a94df35e6a00bc) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0540), 0xc9cb5c621beec40a7bc333785e6d1047848d3e428df216b240a4c4e99b877857) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0560), 0x00000000000000000000000000000000083054710df7c5475d6d23cb2a6c2d88) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0580), 0x78c57953fb2ffb0116ba889711835d772943c6de2f2bf9873ddec994369f5f49) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05a0), 0x00000000000000000000000000000000013dc00ef7924a6e9bf611759736ab50) // fixed_comms[3].x_hi
            mstore(add(payload, 0x05c0), 0x3bb8cc918fa343a6feee7564fa48751d190f9db0d777d5788701672ee612f266) // fixed_comms[3].x_lo
            mstore(add(payload, 0x05e0), 0x0000000000000000000000000000000007687360f5f1e82b604539ace7bf8135) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0600), 0xce5ac6e58d54dca55622a61ff7feb60ba457b0387544f2db4db2a92f5cd9a89f) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0620), 0x00000000000000000000000000000000114c5f779a1ba7c64addf6e91aaf1469) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0640), 0xfd1f0582c9ad2e9104795959c5a65de22cd205eeb61daaded9f2036bed1e6b21) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0660), 0x000000000000000000000000000000000fc8650951963683df914cb583391e7f) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0680), 0x9ff798808eab7c8b8ca069ef2def2fe0c50b5e7539ff7c077185cd50275c2e8c) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000000013c6bc439239f3f7b5e8d3e706df93dd) // fixed_comms[5].x_hi
            mstore(add(payload, 0x06c0), 0x39a9ffefa0987a63fc377ad8ea2c1d5fdb1fc13a7a71f0c69249dab3bedaadac) // fixed_comms[5].x_lo
            mstore(add(payload, 0x06e0), 0x00000000000000000000000000000000047bfb6637ac9e09a6f6dbba7b228637) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0700), 0x6b1dedc9a4a202cea8686e56a6b2b6c95f1fcf826d14f535706d13781f8723bd) // fixed_comms[5].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0720), 0x000000000000000000000000000000000b3290c9289a82f9663aa0cd0cdfbbef) // permutation_comms[0].x_hi
            mstore(add(payload, 0x0740), 0xddcde5d822cda7947cd9fdf00f03ef8adfe44fe3c2c205a8b8cf47cfe84e79f7) // permutation_comms[0].x_lo
            mstore(add(payload, 0x0760), 0x000000000000000000000000000000000c4f690690f2ad276bf260cf48f7f250) // permutation_comms[0].y_hi
            mstore(add(payload, 0x0780), 0x88e5f26e4b3afa1a761b96fedfe4acdc41ee51acb55726e37ec493296d1296a2) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07a0), 0x000000000000000000000000000000000378da24572d21f3152e0f34f52c4455) // permutation_comms[1].x_hi
            mstore(add(payload, 0x07c0), 0xc3894133c59ecd7ea61b8f8aeb44564eb6fc0e45d897dbc624cf83999fb9a9c5) // permutation_comms[1].x_lo
            mstore(add(payload, 0x07e0), 0x000000000000000000000000000000000e4c67ce2e33832933d9792ca893a82e) // permutation_comms[1].y_hi
            mstore(add(payload, 0x0800), 0xde502564cc3f257fe6cb3dd614dd4ffc6a0738381a0f72cae4b40d8f9248e2c7) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0820), 0x000000000000000000000000000000000a54d9abb1c75024bb2d6b9a396ecdd7) // permutation_comms[2].x_hi
            mstore(add(payload, 0x0840), 0x395c67de8c05e907733e2c0ef741b305b19fe7b7844bf02e0b288fe54ac81908) // permutation_comms[2].x_lo
            mstore(add(payload, 0x0860), 0x00000000000000000000000000000000033e6a56ae9b629892c9a9dca711db4e) // permutation_comms[2].y_hi
            mstore(add(payload, 0x0880), 0xb3f9a38a3d3918d9eec392b23b3e9128b8ddb0b008fa5db220c69a477aba904c) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08a0), 0x00000000000000000000000000000000071ac31b78c9dd88056fb717dca91c7b) // permutation_comms[3].x_hi
            mstore(add(payload, 0x08c0), 0xa73f7acf0e504ab041ca508fc0486ae49f6a80603a66b58007c0accdf0ab718c) // permutation_comms[3].x_lo
            mstore(add(payload, 0x08e0), 0x00000000000000000000000000000000040dde272bf4d3f6530561ca2722e375) // permutation_comms[3].y_hi
            mstore(add(payload, 0x0900), 0x387b5d365f33a972d93353f37a3fabd8c8b4075048be8b1cde2fab2414595fdb) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0920), 0x00000000000000000000000000000000152a3e9ed90cc7f0e343e78acf6c0f76) // permutation_comms[4].x_hi
            mstore(add(payload, 0x0940), 0xc98e36dff438360edad8ab209987c891978d4f74832089cf9c1c2bfacfb74a8d) // permutation_comms[4].x_lo
            mstore(add(payload, 0x0960), 0x0000000000000000000000000000000019b3f4266ef9b157e5ab2edd9271b69b) // permutation_comms[4].y_hi
            mstore(add(payload, 0x0980), 0xaf98123456870db38e4660433dd6f224c8f9f9cc81fc0d51c5753cc57ed2ede0) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x09a0), 0x00000000000000000000000000000000027307c194a502759a38d86d92b7fd77) // permutation_comms[5].x_hi
            mstore(add(payload, 0x09c0), 0x0dc04ba5f33b87b8577a515c03a2268c57cde6634eecd908191e079eddd179cb) // permutation_comms[5].x_lo
            mstore(add(payload, 0x09e0), 0x00000000000000000000000000000000101101ed7ebf3e7a07fd67134ac9ee87) // permutation_comms[5].y_hi
            mstore(add(payload, 0x0a00), 0x5590f71fdb8d889321b9cb449e4b2d1ce0435986a3ab199a563f974173b6dd92) // permutation_comms[5].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x0a21)
        }
    }
}