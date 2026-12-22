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
            mstore(add(payload, 0x0000), 0x50c31cef87471bec9634c5a5615605b95ae043487c64d3bc6ad74a2199d25af5) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000016) // num_instances
            mstore(add(payload, 0x0040), 0x000000000000000000000000000000000000000000000000000000000000000c) // k
            mstore(add(payload, 0x0060), 0x73e66878b46ae3705eb6a46a89213de7d3686828bfce5c19400fffff00100001) // n_inv
            mstore(add(payload, 0x0080), 0x564c0a11a0f704f4fc3e8acfe0f8245f0ad1347b378fbf96e206da11a5d36306) // omega
            mstore(add(payload, 0x00a0), 0x391b2856c609b4784ae25ffab9dc59865046d17864183203961a252dd8543362) // omega_inv
            mstore(add(payload, 0x00c0), 0x6a61dbd781fc6d1c881dab49e15d37277dd34dc48b542a7916654b4e3193f385) // omega_inv_to_l
            mstore(add(payload, 0x00e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // has_accumulator
            mstore(add(payload, 0x0100), 0x0000000000000000000000000000000000000000000000000000000000000000) // acc_offset
            mstore(add(payload, 0x0120), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limbs
            mstore(add(payload, 0x0140), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limb_bits
            mstore(add(payload, 0x0160), 0x8baa453992537b5b46f776ace7ee145265dc8bc6654caa671fea38fe14347752) // quotient_manifest_hash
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
            mstore(add(payload, 0x0400), 0x1b0000191f000000000000000000000000000000000000000000000000000000) // quotient_program
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0420), 0x0000000000000000000000000000000014588cf673b4f0368344a5e9042bc24f) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0440), 0xea85a36d4bbbf21728fa6e6cd6fa413b42ed2edccaac224fd27af56e4367c435) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0460), 0x000000000000000000000000000000000bd4df0cbb471cdc9bc410a5b97bebfe) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0480), 0x68d456aafe7e4105c508d62db0dbbfb83a93916897b6bbcc24d21a216dfc2d1f) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04a0), 0x000000000000000000000000000000000aa91834ad6546cfa2c5e7312d633d36) // fixed_comms[1].x_hi
            mstore(add(payload, 0x04c0), 0x28f705d76326e872a3a3b2da3e44e01d4a31645263aa324b66d882a0605334af) // fixed_comms[1].x_lo
            mstore(add(payload, 0x04e0), 0x000000000000000000000000000000000b81e475989bed9f7c655f97d94b47d0) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0500), 0xb07a31dc55de4680d52dc4f5d061a6011923b4b0102dd4f557fc7a719dc24114) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0520), 0x000000000000000000000000000000001496e7792b846f8a4c0d12046d08d89e) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0540), 0x5f6dd97aca89462619feafc0dbf93a3ac10a65437cecac96a089a8cad99c3d52) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0560), 0x0000000000000000000000000000000010e442b17b8efae6e11477b615ee1953) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0580), 0xad73f55b02c661d8eeb8d5b52b5cfc9a0d96cffc3c942e93e9b17d38135de0de) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05a0), 0x00000000000000000000000000000000064f6e83f63eade73a11e04916453235) // fixed_comms[3].x_hi
            mstore(add(payload, 0x05c0), 0x4477de464bc09d779f9df908e6e8cef112534b09b299d316fd1d5c63c747ed1c) // fixed_comms[3].x_lo
            mstore(add(payload, 0x05e0), 0x000000000000000000000000000000001673da0f3042ab649246a6f2742eb4f5) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0600), 0xec1a77ca00748c4209cde9625d49d8fea91272f8c1de0cedabc7bf604bafe08b) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0620), 0x000000000000000000000000000000000e954b6962fe3a084ca3feec893cd1af) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0640), 0x83e2783848b529a2c7260c88c798585dfadaf75ef52a9b27d54a8c7577432603) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0660), 0x0000000000000000000000000000000013fced0a9500f1c9751a51b2f1f46104) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0680), 0x108a388cb5068bb63f10876fc2ef5d959671a5199aa8da80a7f86e8013ce2a00) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000000015db5942a970f17c777b69a2145bcb02) // fixed_comms[5].x_hi
            mstore(add(payload, 0x06c0), 0xbe56fe9d8ba7107aa31ac75cf6f6f1218f02003bd4449fdfac8ed1a6c336eb2b) // fixed_comms[5].x_lo
            mstore(add(payload, 0x06e0), 0x000000000000000000000000000000000aa5aec96e03d130b8f8f96b3f5958c8) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0700), 0x557c204db999d013a3f4f655c19d14081b026d84e677ef9f0df5a38bd25eb624) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0720), 0x000000000000000000000000000000000fb805e9fa4dfa49ed9f4c3f82a65ae0) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0740), 0xaae37924cd7ef538db475db7f08aabd8c698b1c3ce7848b03298d12f290bd463) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0760), 0x00000000000000000000000000000000144b061347caf3b1666a1eaa43d17644) // fixed_comms[6].y_hi
            mstore(add(payload, 0x0780), 0xb4b3cd091eea0eda908263f65f68aa3e943c867a28f5ec6e71923e9f2ce2ac68) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07a0), 0x000000000000000000000000000000000c0c79d35ae25319f0524049898fa11c) // fixed_comms[7].x_hi
            mstore(add(payload, 0x07c0), 0x86c6a5f2ae61dfe1c526757b599a3c3942afdd654ef561ffde2f4bae5dd2368a) // fixed_comms[7].x_lo
            mstore(add(payload, 0x07e0), 0x00000000000000000000000000000000197704f03a1c7895fb857d1b7329f643) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0800), 0xd2b2eae80a9f4d370c68643b6df17f8eae9890e24d2c7d9ae87c6a527ec5dd57) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0820), 0x00000000000000000000000000000000192b010c36dd85d9c6dace0b94fc74b5) // fixed_comms[8].x_hi
            mstore(add(payload, 0x0840), 0xbe73a941b821d12af5d208838d0ff667d01f80ab1a017fe7c1377a7031bf5de6) // fixed_comms[8].x_lo
            mstore(add(payload, 0x0860), 0x0000000000000000000000000000000013aa4eecaee842b4de1685d75c96ac92) // fixed_comms[8].y_hi
            mstore(add(payload, 0x0880), 0x2731c1eb30e47839bec316e256b644ffae6dbde522752c39f7c499bd3dea7ac9) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08a0), 0x00000000000000000000000000000000194e38aa422aab8e066a103d27443d47) // fixed_comms[9].x_hi
            mstore(add(payload, 0x08c0), 0xde2dcec271df9c32ecf1464108021f0644facf9e3de4baad6c366fd2f42ba742) // fixed_comms[9].x_lo
            mstore(add(payload, 0x08e0), 0x0000000000000000000000000000000016d35d8ea780af249fb62d5190e8f125) // fixed_comms[9].y_hi
            mstore(add(payload, 0x0900), 0x0b0bc0bd4fc41bd00504f5eff066958b29d8cb6203bf8ba4a14d65c8047b751b) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0920), 0x0000000000000000000000000000000000b26a65ed997b39453ffc9aa6707e48) // fixed_comms[10].x_hi
            mstore(add(payload, 0x0940), 0xebf1b5369b6275e5e7cc06a6205ce8f2f22ec8cccba3548dad7998d655493944) // fixed_comms[10].x_lo
            mstore(add(payload, 0x0960), 0x0000000000000000000000000000000015f9187a108e9f25fb29b2552f2b29ef) // fixed_comms[10].y_hi
            mstore(add(payload, 0x0980), 0x79b058fb9e8d0ab99dbaa421549ff46aa05645e41f284fef72a3b6da0f2d98a7) // fixed_comms[10].y_lo
            // Fixed-column commitment 11, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x09a0), 0x00000000000000000000000000000000017ec228da1b5bf9fcea3d8922ef3d81) // fixed_comms[11].x_hi
            mstore(add(payload, 0x09c0), 0xbefbcc3eedae6faa9493e93ac6b5c62e9ca43d3f418dfc49e79f7dbbffda0c32) // fixed_comms[11].x_lo
            mstore(add(payload, 0x09e0), 0x000000000000000000000000000000000459e1f501d1b4f1d8907b9e29a81584) // fixed_comms[11].y_hi
            mstore(add(payload, 0x0a00), 0xf0ad1d2984fd2cf7364624ec0c391bc6f640d5c6b38b26b14344b0cd31c2a73f) // fixed_comms[11].y_lo
            // Fixed-column commitment 12, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0a20), 0x0000000000000000000000000000000009a1b5a70a9a9623d1871547c2a60810) // fixed_comms[12].x_hi
            mstore(add(payload, 0x0a40), 0x4fa4dedc3c1b407536a5743f5c9e9152d5845ca99fe983628be1166756638e63) // fixed_comms[12].x_lo
            mstore(add(payload, 0x0a60), 0x0000000000000000000000000000000006f6931998ad6112db5880d098fe8cd0) // fixed_comms[12].y_hi
            mstore(add(payload, 0x0a80), 0x704718df4066d502c8c86680eeae320db6eaf0748dc3f7cea26f25d69524ef26) // fixed_comms[12].y_lo
            // Fixed-column commitment 13, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0aa0), 0x0000000000000000000000000000000016a7ead3baa808692f87a3f13dc652e5) // fixed_comms[13].x_hi
            mstore(add(payload, 0x0ac0), 0x6ee42f64854d7e20f38602bc40504c4295ceb2df9f410c546704f96682760a1f) // fixed_comms[13].x_lo
            mstore(add(payload, 0x0ae0), 0x0000000000000000000000000000000006c3647ad7a3007e7cdb2db7edfa0ac2) // fixed_comms[13].y_hi
            mstore(add(payload, 0x0b00), 0xf37feac4659e3d9825ddda566b8ad5994f5b3c79d8218286fe15d779962e2f98) // fixed_comms[13].y_lo
            // Fixed-column commitment 14, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0b20), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].x_hi
            mstore(add(payload, 0x0b40), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].x_lo
            mstore(add(payload, 0x0b60), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].y_hi
            mstore(add(payload, 0x0b80), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].y_lo
            // Fixed-column commitment 15, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ba0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].x_hi
            mstore(add(payload, 0x0bc0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].x_lo
            mstore(add(payload, 0x0be0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].y_hi
            mstore(add(payload, 0x0c00), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].y_lo
            // Fixed-column commitment 16, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0c20), 0x0000000000000000000000000000000017f0389a729507e928ab99970635b8d4) // fixed_comms[16].x_hi
            mstore(add(payload, 0x0c40), 0x0ccf0209eb634686b1975fc34ce27bbe9f27bc42cd2c894fd5e3b726595995b4) // fixed_comms[16].x_lo
            mstore(add(payload, 0x0c60), 0x0000000000000000000000000000000002c5c462e39dbb9d8eb01b657daa2eaa) // fixed_comms[16].y_hi
            mstore(add(payload, 0x0c80), 0x606a69349cdfed2a7b19174e0930d3c4689c3a5e2689e63a39e2dd3dced1fc40) // fixed_comms[16].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ca0), 0x00000000000000000000000000000000126d0997b48ff82091ac675ea4cbeaa1) // permutation_comms[0].x_hi
            mstore(add(payload, 0x0cc0), 0xae1b9df9f4ab1ed6ca8970d8c86a4d5542355b7a7bbd2f2664a32f17fa99577c) // permutation_comms[0].x_lo
            mstore(add(payload, 0x0ce0), 0x000000000000000000000000000000000767be831169ff7b712fa34abdc88655) // permutation_comms[0].y_hi
            mstore(add(payload, 0x0d00), 0xc8a3afcefce0efe8c0657f93dfe11eaacd522989442310774a0ee38bf21f353d) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0d20), 0x000000000000000000000000000000000f626be3b1b16f64d5cac703ff2c246d) // permutation_comms[1].x_hi
            mstore(add(payload, 0x0d40), 0x46359d5d330efd50fda2f6166c169e4ed01f45fb10048aa8c3675bcb5872cab8) // permutation_comms[1].x_lo
            mstore(add(payload, 0x0d60), 0x0000000000000000000000000000000003568c4c411bf103624c182ed94854cd) // permutation_comms[1].y_hi
            mstore(add(payload, 0x0d80), 0x432dd28d4a5e5112656d88069cfd89b560ebc7ec5ddff9854b78eacf1afd5685) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0da0), 0x0000000000000000000000000000000011368613b43097c63b96984b534b22e7) // permutation_comms[2].x_hi
            mstore(add(payload, 0x0dc0), 0x2bcc490e46dfbf43521a4a311d73b645cd19b1e88c62370d8366e2f4a7630d0b) // permutation_comms[2].x_lo
            mstore(add(payload, 0x0de0), 0x0000000000000000000000000000000015b6d229b1e49a3c9a5c36114dd9e166) // permutation_comms[2].y_hi
            mstore(add(payload, 0x0e00), 0x4b78e8fc53d8b7dfd101c4217f7676cfb14bbb558192322823ffbd248c1144e6) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0e20), 0x000000000000000000000000000000001800289fe34acfaad0681e8452cb39e3) // permutation_comms[3].x_hi
            mstore(add(payload, 0x0e40), 0xf26890d60b023ea38adf6ed7e41a1c488c73799c11db1fa385fa20ad08ccad5a) // permutation_comms[3].x_lo
            mstore(add(payload, 0x0e60), 0x0000000000000000000000000000000014644cd1ac2557a1b2e31b73bf9b4f87) // permutation_comms[3].y_hi
            mstore(add(payload, 0x0e80), 0xc02da39c3ffceabd79d7b74121e921ad168e2c40156381cee9e43410a3a12326) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ea0), 0x000000000000000000000000000000000dae5b3b3443accfbabd375202a39cea) // permutation_comms[4].x_hi
            mstore(add(payload, 0x0ec0), 0xeed3ce6064550f6c9905bf663e4db0926c5e5b9dc2c0e9fe4601b830f8f15bd6) // permutation_comms[4].x_lo
            mstore(add(payload, 0x0ee0), 0x0000000000000000000000000000000001c430312fbfc7a83244bb6d6a62de5b) // permutation_comms[4].y_hi
            mstore(add(payload, 0x0f00), 0x04f4f0c4291ef2226e7dafa7b3ccbe6698475465c9bddf2570c3c9ad99d19bef) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0f20), 0x000000000000000000000000000000000beba3a4a84ee68a44426f2f05a54d7a) // permutation_comms[5].x_hi
            mstore(add(payload, 0x0f40), 0xd17aa440b83d5f6267306ee2e6a58bcb10215891185c6b9f951d7adf1a387f77) // permutation_comms[5].x_lo
            mstore(add(payload, 0x0f60), 0x00000000000000000000000000000000063783c860c57b4b03d003ee4a2926c5) // permutation_comms[5].y_hi
            mstore(add(payload, 0x0f80), 0xd32fbd57fe825968987eb0d99166f841ab26d5d9ee9a1ff601ef8f729b27a1ed) // permutation_comms[5].y_lo
            // Permutation commitment 6, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0fa0), 0x00000000000000000000000000000000124eda5fd162904f0dcccbd27758b3a4) // permutation_comms[6].x_hi
            mstore(add(payload, 0x0fc0), 0x44665d36c1ca8b89be7b001dfcee9580128f658dd8698847db0776894f671ba5) // permutation_comms[6].x_lo
            mstore(add(payload, 0x0fe0), 0x0000000000000000000000000000000006b996c259c4f9a16537008883be9a3f) // permutation_comms[6].y_hi
            mstore(add(payload, 0x1000), 0x1c751bfd1d83b6757cc6b39cefb188e8e6d86de8f73620d5e4a61ec07ec06d4d) // permutation_comms[6].y_lo
            // Permutation commitment 7, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1020), 0x0000000000000000000000000000000015150e246195c2285cc8345b73b5b6d7) // permutation_comms[7].x_hi
            mstore(add(payload, 0x1040), 0xcebf46a488b25d556d34ef1475ea79af68d79a1fb27e105829e967492489bb2b) // permutation_comms[7].x_lo
            mstore(add(payload, 0x1060), 0x00000000000000000000000000000000167a70f9edb9e16f336098afaf14ee3d) // permutation_comms[7].y_hi
            mstore(add(payload, 0x1080), 0xe1a93fee21398107a5cfb3d4029e59dc50e13751a15c81186f3d0596c884df0d) // permutation_comms[7].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x10a1)
        }
    }
}