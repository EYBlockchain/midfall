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
            mstore(add(payload, 0x0000), 0x2988f1cf58dd2c1ab7047c8d84b5021e6f295274983a6cacf8d91ecf3175733a) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000001) // num_instances
            mstore(add(payload, 0x0040), 0x000000000000000000000000000000000000000000000000000000000000000d) // k
            mstore(add(payload, 0x0060), 0x73ea07e5ef04305c48f83e3949618af693930615dfe65c0c2007ffff00080001) // n_inv
            mstore(add(payload, 0x0080), 0x485d512737b1da3d2ccddea2972e89ed146b58bc434906ac6fdd00bfc78c8967) // omega
            mstore(add(payload, 0x00a0), 0x57e6990d4981b177d548fda262008419204f9476cecef2df68946aad325251ed) // omega_inv
            mstore(add(payload, 0x00c0), 0x482ec10c0dfb6cca3d4067ca08e2b3a4aca02a3a8f443648361e8ea8ae06b126) // omega_inv_to_l
            mstore(add(payload, 0x00e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // has_accumulator
            mstore(add(payload, 0x0100), 0x0000000000000000000000000000000000000000000000000000000000000000) // acc_offset
            mstore(add(payload, 0x0120), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limbs
            mstore(add(payload, 0x0140), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limb_bits
            mstore(add(payload, 0x0160), 0xac8067d9042879f8e775d97522858c0acd7c62d941369a10fb101c0a0aba940c) // quotient_manifest_hash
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
            mstore(add(payload, 0x0400), 0x0000000000000000000000000000000000000000000000000000000000000001) // quotient_const
            mstore(add(payload, 0x0420), 0x0000000000000000000000000000000000000000000000000000040000000000) // quotient_const
            mstore(add(payload, 0x0440), 0x0000000000000000000000000000000000000000000000000000000000100000) // quotient_const
            mstore(add(payload, 0x0460), 0x0000000000000000000000000000000000000000000000000000000000000002) // quotient_const
            mstore(add(payload, 0x0480), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffefff00001) // quotient_const
            mstore(add(payload, 0x04a0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffe00001) // quotient_const
            mstore(add(payload, 0x04c0), 0x0000000000000000000000000000000000000000000000000000000040400001) // quotient_const
            mstore(add(payload, 0x04e0), 0x0000000000000000000000000000000000000000000000004000000010100000) // quotient_const
            mstore(add(payload, 0x0500), 0x0000000000000000000000000000000000000000000000000001000000004040) // quotient_const
            mstore(add(payload, 0x0520), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000) // quotient_const
            mstore(add(payload, 0x0540), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffffff) // quotient_const
            mstore(add(payload, 0x0560), 0x0000000000000000000000000000000000000000000000000000040000000101) // quotient_const
            mstore(add(payload, 0x0580), 0x0000000000000000000000000000000000000000000000000000000404000010) // quotient_const
            mstore(add(payload, 0x05a0), 0x0000000000000000000000000000000000000000000000000000000101000004) // quotient_const
            mstore(add(payload, 0x05c0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffbff00000001) // quotient_const
            mstore(add(payload, 0x05e0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffff7ff00000001) // quotient_const
            mstore(add(payload, 0x0600), 0x0000000000000000000000000000000000000000000000000100000400000001) // quotient_const
            mstore(add(payload, 0x0620), 0x0000000000000000000000000000000000000000000000000004000010000000) // quotient_const
            mstore(add(payload, 0x0640), 0x0000000000000000000000000000000000000000000000004000000000010004) // quotient_const
            mstore(add(payload, 0x0660), 0x0000000000000000000000000000000000000000000000001000000000004001) // quotient_const
            mstore(add(payload, 0x0680), 0x0000000000000000000000000000000000000000000000000004400000000001) // quotient_const
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000000000000000000000000000110000000000) // quotient_const
            mstore(add(payload, 0x06c0), 0x0000000000000000000000000000000000000000000000000000000000100044) // quotient_const
            mstore(add(payload, 0x06e0), 0x0000000000000000000000000000000000000000000000000000000000040011) // quotient_const
            mstore(add(payload, 0x0700), 0x0000000000000000000000000000000000000000000000000000001100000000) // quotient_const
            mstore(add(payload, 0x0720), 0x0000000000000000000000000000000000000000000000000000000044000000) // quotient_const
            mstore(add(payload, 0x0740), 0x0000000000000000000000000000000000000000000000000000000000200000) // quotient_const
            mstore(add(payload, 0x0760), 0x0000000000000000000000000000000000000000000000000000000000000400) // quotient_const
            mstore(add(payload, 0x0780), 0x0000000000000000000000000000000000000000000000000000000000400000) // quotient_const
            mstore(add(payload, 0x07a0), 0x0000000000000000000000000000000000000000000000000000000000002000) // quotient_const
            mstore(add(payload, 0x07c0), 0x0000000000000000000000000000000000000000000000000000000000000004) // quotient_const
            mstore(add(payload, 0x07e0), 0x0000000000000000000000000000000000000000000000000000100000000000) // quotient_const
            mstore(add(payload, 0x0800), 0x0000000000000000000000000000000000000000000000000000000004000000) // quotient_const
            mstore(add(payload, 0x0820), 0x0000000000000000000000000000000000000000000000000000000000000010) // quotient_const
            mstore(add(payload, 0x0840), 0x0000000000000000000000000000000000000000000000000000000002000000) // quotient_const
            mstore(add(payload, 0x0860), 0x0000000000000000000000000000000000000000000000000000000000000800) // quotient_const
            mstore(add(payload, 0x0880), 0x0000000000000000000000000000000000000000000000000000000000000040) // quotient_const
            mstore(add(payload, 0x08a0), 0x0000000000000000000000000000000000000000000000000004000000000000) // quotient_const
            mstore(add(payload, 0x08c0), 0x0000000000000000000000000000000000000000000000000000000000001000) // quotient_const
            mstore(add(payload, 0x08e0), 0x0000000000000000000000000000000000000000000000000000000000040000) // quotient_const
            mstore(add(payload, 0x0900), 0x0000000000000000000000000000000000000000000000000000000000000080) // quotient_const
            mstore(add(payload, 0x0920), 0x0000000000000000000000000000000000000000000000000000000000000008) // quotient_const
            mstore(add(payload, 0x0940), 0x0000000000000000000000000000000000000000000000000000000000080000) // quotient_const
            mstore(add(payload, 0x0960), 0x0000000000000000000000000000000000000000000000000000000000020000) // quotient_const
            mstore(add(payload, 0x0980), 0x0000000000000000000000000000000000000000000000000000000100000000) // quotient_const
            mstore(add(payload, 0x09a0), 0x5e1d3dbecda6214343e24a47f45c5d033197ad01b65a730af95dc57e90c49140) // quotient_const
            mstore(add(payload, 0x09c0), 0x6bd72f9cfc53af9d931896e77ea5c61244cb6d5fae8954f37dc7b9002f5aa78a) // quotient_const
            mstore(add(payload, 0x09e0), 0x4997c5aa3a5fa07bcaf880a9054bef831effbd9cd58e46d9bb4fb88ef99de0db) // quotient_const
            mstore(add(payload, 0x0a00), 0x055ba0105ec0055c4008060d000b020001055cc0105ce0105bc00901115d2013) // quotient_program
            mstore(add(payload, 0x0a20), 0x5b8002105c200901115d00135b6002105c000d030608060d000b030000055cc0) // quotient_program
            mstore(add(payload, 0x0a40), 0x105ce00901115d20135b8002105c200901115d00135b6002105c000d03060806) // quotient_program
            mstore(add(payload, 0x0a60), 0x0d000b040000055ba0105bc0055be008060d000b0400011b00001b0001210001) // quotient_program
            mstore(add(payload, 0x0a80), 0x00000700045b60055b80065ba0075bc0085be0095c000a5c200b5c400c5cc00d) // quotient_program
            mstore(add(payload, 0x0aa0), 0x5ce00e5d000f5d20105d40115d600b07000021000100000700045b60055b8012) // quotient_program
            mstore(add(payload, 0x0ac0), 0x5ba0135bc0145be0095c000a5c20155c40165cc0175ce00e5d000f5d20185d40) // quotient_program
            mstore(add(payload, 0x0ae0), 0x195d600b080000091a115d80135c801b105da0055dc008060d000b090000091c) // quotient_program
            mstore(add(payload, 0x0b00), 0x115d80135de01d135c801e105ca0055dc008060d000b0a0000091f115d00135d) // quotient_program
            mstore(add(payload, 0x0b20), 0x2020135b6021105b80055ba008060d000b0a00010922115d80135de01d135c80) // quotient_program
            mstore(add(payload, 0x0b40), 0x23135ca024105da0055dc008060d000b0b00000925115d00135d2020135b601c) // quotient_program
            mstore(add(payload, 0x0b60), 0x135b8026105c00055ba008060d000b0b00011c275c60285c80295ca0025d801b) // quotient_program
            mstore(add(payload, 0x0b80), 0x5de02a5e002b5e20105da0055dc008060d000b0c0000090008105e00115e000d) // quotient_program
            mstore(add(payload, 0x0ba0), 0x000b0c0001090008105c60115c600d000b0c0001090008105e20115e200d000b) // quotient_program
            mstore(add(payload, 0x0bc0), 0x0c00011c005bc0005be0005c40005cc0005ce0005d40005d60055dc0135e402c) // quotient_program
            mstore(add(payload, 0x0be0), 0x08060d000b0d0000055b60115b60115b60055bc008060d000b0e0000055b8011) // quotient_program
            mstore(add(payload, 0x0c00), 0x5b80115b80055be008060d000b0e0001055ba0115ba0115ba0055c6008060d00) // quotient_program
            mstore(add(payload, 0x0c20), 0x0b0e00011b00021b0003055c4008105f60055b60115b60115bc00d2d06055b80) // quotient_program
            mstore(add(payload, 0x0c40), 0x115b80115be00d2e06055ba0115ba0115c600d2f060d000b0e0001191f000000) // quotient_program
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0c60), 0x000000000000000000000000000000000dcfc965e7937279091bcd27ed24c1b7) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0c80), 0x1b345c2ed2fac993be12a1a8904830c63963b3fdddd33af090b0a208cc59bae7) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0ca0), 0x0000000000000000000000000000000010bea10a7170778faf04e2bf6e735e26) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0cc0), 0x13ef9ca57d6c8c058e91de32845a6d917e8f4894ff5432e393fb62ab37580b2f) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ce0), 0x000000000000000000000000000000000e61da82e6cdbe835add6fb2a1c49643) // fixed_comms[1].x_hi
            mstore(add(payload, 0x0d00), 0xdc2d88f6f1e80b1b0b8fea8419866269412a8de7e14a611de6b8fbe835208f0b) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0d20), 0x00000000000000000000000000000000087a479415baed38e3bd35ce8523b8e9) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0d40), 0xcd1d62c7004911428da64f30eb277652742a002e174202cc8714b1d514240544) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0d60), 0x0000000000000000000000000000000016774bcc561bea637ccc502f4b18d2e7) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0d80), 0x8285b8214a66f5a66ca35c6d0e4f08f51f4f87416b8763fd928a27aafcfbbf7f) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0da0), 0x0000000000000000000000000000000000c7b900aad31fec3a8a74c95ec33f1d) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0dc0), 0x6f969a40f67c9e72ee5a7516c4f7604ee2c6bf9f7baf74f3305ca4cb39413c11) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0de0), 0x00000000000000000000000000000000073d7931f066277b4994d1a30e21f636) // fixed_comms[3].x_hi
            mstore(add(payload, 0x0e00), 0x19583649f1ae1be29416f1425bf96700dd68386a9d4ffda82bdbc1bb3091edbf) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0e20), 0x00000000000000000000000000000000177c890684d0eb1c01c94fbd3de64fd7) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0e40), 0xa5bec029996721bcf13d36de0b7ee6ce41fc42a5d4efb7a9d34047ef10162568) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0e60), 0x000000000000000000000000000000000a352b7f386ba592febd904ed63ea714) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0e80), 0x9eb48d6c8b1988f31760989af80c85d26bc854b2f192fbfb9c71200b9fa435c1) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0ea0), 0x000000000000000000000000000000000910fdf61a62005ce7e4911e38f49237) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0ec0), 0xcca78e74e1ff93ac743127e12f7102ad81b85d100c3ed5d711c1dc01e1887a39) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ee0), 0x000000000000000000000000000000000c9103583125232b0527b95ce27746a4) // fixed_comms[5].x_hi
            mstore(add(payload, 0x0f00), 0x23e85d52bf0fcd817d44edd7983b4f75db258b4ea3c66598a2d70599de17b0cd) // fixed_comms[5].x_lo
            mstore(add(payload, 0x0f20), 0x0000000000000000000000000000000000e984057b227502c0eefc34f1981df0) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0f40), 0x57598657607c39d99044bdf4da0158e2b1099689bbcbbfa7ba5e53aded97defa) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0f60), 0x000000000000000000000000000000000b3dbbc6fab68803230d88ee80ece4ca) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0f80), 0xcbe1ba4cdf073cd4e0bb7ea9864ea59f42f07903e323cdb23c3785701d118cc5) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0fa0), 0x000000000000000000000000000000000cc58b0df16e5106e3d2c7aac40d64f7) // fixed_comms[6].y_hi
            mstore(add(payload, 0x0fc0), 0xfe37f126da6c68c1dd0706ed9a68eff82c7a9e5e419ffdb5af86a4f4e9db8458) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0fe0), 0x0000000000000000000000000000000001e81972199a2bf32b44cb876df9026a) // fixed_comms[7].x_hi
            mstore(add(payload, 0x1000), 0xdf8f48b34c5a0e3dc203d5f09aaaa306b04643882da419d36d39b94701de8f95) // fixed_comms[7].x_lo
            mstore(add(payload, 0x1020), 0x000000000000000000000000000000000149980891d69fe0a65720893a4bc128) // fixed_comms[7].y_hi
            mstore(add(payload, 0x1040), 0xf7a04814d8fa3f7f065abd33943116d53d3ee614aa59946bbb8ab7e13fded753) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1060), 0x0000000000000000000000000000000013b5e7119d6a9b3b05fec262b9a10dad) // fixed_comms[8].x_hi
            mstore(add(payload, 0x1080), 0xb2cff2c9eb1612b5761a2775f695fa588d8e921b13f39766d4f7304eae53c4d4) // fixed_comms[8].x_lo
            mstore(add(payload, 0x10a0), 0x00000000000000000000000000000000107ffed039a1665e253699dbebfd5873) // fixed_comms[8].y_hi
            mstore(add(payload, 0x10c0), 0x55193bff0395d4311283b10a5a07d735bf5c37b9d630dbd29cabe083cb189dbd) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x10e0), 0x000000000000000000000000000000000a24457b554a8adeb843393b78b8654e) // fixed_comms[9].x_hi
            mstore(add(payload, 0x1100), 0x920507d824bac780f63c18bd30a3848db93bcc573ae37605d6d4950f5bfbf514) // fixed_comms[9].x_lo
            mstore(add(payload, 0x1120), 0x0000000000000000000000000000000014a69632f7d17a594186ccaecf822d0a) // fixed_comms[9].y_hi
            mstore(add(payload, 0x1140), 0x83cdfbb638fca9241fb39e9875fbf3cc62bc315c90aba8126ec08eba6afe9499) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1160), 0x00000000000000000000000000000000112acc65ef9219490706885c572e8782) // fixed_comms[10].x_hi
            mstore(add(payload, 0x1180), 0x571bdb1585a651c25a6d329e43c4943b836016457808fd23f6cb3b9850b1bc67) // fixed_comms[10].x_lo
            mstore(add(payload, 0x11a0), 0x000000000000000000000000000000000a19c6db39bd916500368779220eae74) // fixed_comms[10].y_hi
            mstore(add(payload, 0x11c0), 0xb10bce1bee09f3aec2ae3098272057d9168929bf40493f721552c7bfeaf3bbec) // fixed_comms[10].y_lo
            // Fixed-column commitment 11, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x11e0), 0x000000000000000000000000000000001741ba72ca8c6ea9c3444cbf032df856) // fixed_comms[11].x_hi
            mstore(add(payload, 0x1200), 0x0dbb6486486101b74a0de6d6dd0f78f2de49398f902124eb0e6ada5c95d8419b) // fixed_comms[11].x_lo
            mstore(add(payload, 0x1220), 0x0000000000000000000000000000000017daffb7642379363ab727eda51fa359) // fixed_comms[11].y_hi
            mstore(add(payload, 0x1240), 0x6c468ff3b164458f19145a99f5a83fad4f6290519403e6a79b5190a5fff9198f) // fixed_comms[11].y_lo
            // Fixed-column commitment 12, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1260), 0x000000000000000000000000000000000371fb859d188e3746c480b78ac95c3c) // fixed_comms[12].x_hi
            mstore(add(payload, 0x1280), 0x715daad68b5dfcc4460cd526921a91011affacfbb883ff9b187d0e51c870cff1) // fixed_comms[12].x_lo
            mstore(add(payload, 0x12a0), 0x00000000000000000000000000000000140e50ef3a1984a65080daf0282a2b20) // fixed_comms[12].y_hi
            mstore(add(payload, 0x12c0), 0x50291ce9f0becef0cd33e661c4cc6ba45a18e9f87507eff5730d8c15a8311f84) // fixed_comms[12].y_lo
            // Fixed-column commitment 13, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x12e0), 0x0000000000000000000000000000000007ba2a01b942b8649706aecf42ed03f0) // fixed_comms[13].x_hi
            mstore(add(payload, 0x1300), 0x945713e39519a1fd96eb48d67b5a8a2164a90fdec5b64e95c0cf196fa9677185) // fixed_comms[13].x_lo
            mstore(add(payload, 0x1320), 0x00000000000000000000000000000000009d8e97a6415405e008225a57fe6786) // fixed_comms[13].y_hi
            mstore(add(payload, 0x1340), 0x8202dbfd2438ea832369147bb7db3efaf57afac852abf2d2732c993c89342c35) // fixed_comms[13].y_lo
            // Fixed-column commitment 14, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1360), 0x00000000000000000000000000000000032af76d08c0b68f7a32a0e6008e8c64) // fixed_comms[14].x_hi
            mstore(add(payload, 0x1380), 0xb45368631df7f1a31bce25c55845d5b65e07bfd69bcfaaddaede4e5d387ce87e) // fixed_comms[14].x_lo
            mstore(add(payload, 0x13a0), 0x0000000000000000000000000000000005e5198a8c5c18c28d084ffdc54c9dd2) // fixed_comms[14].y_hi
            mstore(add(payload, 0x13c0), 0x944b70cc61651e9be88b08d0044f41b9e6f2993c5993e782c656a692b9085fbd) // fixed_comms[14].y_lo
            // Fixed-column commitment 15, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x13e0), 0x000000000000000000000000000000000e9040784be0b852ffa2b7fcac8e6f71) // fixed_comms[15].x_hi
            mstore(add(payload, 0x1400), 0x9c4fafcb7797abb2526e0c097a569cf8e012b666adb1b1500328e83b59a8a065) // fixed_comms[15].x_lo
            mstore(add(payload, 0x1420), 0x000000000000000000000000000000000f4e54012f37346a2adc47a96453d936) // fixed_comms[15].y_hi
            mstore(add(payload, 0x1440), 0xd1cbba19ffd293fd54c79d410bc5d48a7743009ee26fc6a0e4190b48dec20551) // fixed_comms[15].y_lo
            // Fixed-column commitment 16, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1460), 0x0000000000000000000000000000000006181d072dec5f92a5e7ef6a91cba7f7) // fixed_comms[16].x_hi
            mstore(add(payload, 0x1480), 0x9852cea9a24450668e0f8aa54301e3fd05c25c8e82b92bb4ee3ec83a2a56e981) // fixed_comms[16].x_lo
            mstore(add(payload, 0x14a0), 0x000000000000000000000000000000000282909bf33a65f7abda2e427f39568f) // fixed_comms[16].y_hi
            mstore(add(payload, 0x14c0), 0x7371c8a92d338b65a1930f3971202e51c0ab6bc06ee39be121739d42bed70596) // fixed_comms[16].y_lo
            // Fixed-column commitment 17, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x14e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[17].x_hi
            mstore(add(payload, 0x1500), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[17].x_lo
            mstore(add(payload, 0x1520), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[17].y_hi
            mstore(add(payload, 0x1540), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[17].y_lo
            // Fixed-column commitment 18, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1560), 0x000000000000000000000000000000000f0d711660044563ba3331b0c3be0536) // fixed_comms[18].x_hi
            mstore(add(payload, 0x1580), 0x4f076b1a8dda766cc37e53f772693bf95e64fdfd28b68f8b123468c0fa9fc17c) // fixed_comms[18].x_lo
            mstore(add(payload, 0x15a0), 0x00000000000000000000000000000000185e3cf3e9f542c97931324888e1c39c) // fixed_comms[18].y_hi
            mstore(add(payload, 0x15c0), 0x33569c6bf71e0bb11002cbc31208bade10aff770c2d0b6b706f2fa3dc72ce697) // fixed_comms[18].y_lo
            // Fixed-column commitment 19, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x15e0), 0x0000000000000000000000000000000007515dc0859030717f7a66d155b63c2a) // fixed_comms[19].x_hi
            mstore(add(payload, 0x1600), 0x0a5f2138a2b70478687e4e9cc1bd62ef08fe106094c8af9ebab494b110a2d5dd) // fixed_comms[19].x_lo
            mstore(add(payload, 0x1620), 0x000000000000000000000000000000001058cf8d90481c803ef1dd767c79c463) // fixed_comms[19].y_hi
            mstore(add(payload, 0x1640), 0x73159f853c0f0dddf0eb52f9ea62a054a4e4c84b7cc96c537b98743d6f03e28a) // fixed_comms[19].y_lo
            // Fixed-column commitment 20, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1660), 0x0000000000000000000000000000000000fffa3de9d28c277bd2c0dfbacd0b42) // fixed_comms[20].x_hi
            mstore(add(payload, 0x1680), 0x8471c292f9fe1ceff1efe40fd9e268f10de3770a69d8f438444476c8797ba9da) // fixed_comms[20].x_lo
            mstore(add(payload, 0x16a0), 0x00000000000000000000000000000000163b1d317f32a625ef6f1e21d997bdf0) // fixed_comms[20].y_hi
            mstore(add(payload, 0x16c0), 0xa41448e6c5b01bd8c57782f8fad6c96a475e77bdf4820d9d9341fe6d6787ed36) // fixed_comms[20].y_lo
            // Fixed-column commitment 21, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x16e0), 0x0000000000000000000000000000000003e7d524b3de5cc256f355358874346e) // fixed_comms[21].x_hi
            mstore(add(payload, 0x1700), 0xe7610c585d47c19edaf322fbc8a0938553cc8ee3a3669a6cfddebcd1ea39eb7a) // fixed_comms[21].x_lo
            mstore(add(payload, 0x1720), 0x000000000000000000000000000000000bd84addf2644c297d865a6d4698bca0) // fixed_comms[21].y_hi
            mstore(add(payload, 0x1740), 0xa9c56f604d53f8273854f56d4f82fd76fe2f9aa92cfa7a1a96569ddbf4ad17c3) // fixed_comms[21].y_lo
            // Fixed-column commitment 22, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1760), 0x000000000000000000000000000000000f4adf2813cf4483fa3bd37af8064ae8) // fixed_comms[22].x_hi
            mstore(add(payload, 0x1780), 0x6cc18d2f638d0dd294acd6d43e69673e61cbb737395b8e3c0a1a7781a449a5be) // fixed_comms[22].x_lo
            mstore(add(payload, 0x17a0), 0x000000000000000000000000000000001381c03f8e349e39c64fd83a7d2d4ed7) // fixed_comms[22].y_hi
            mstore(add(payload, 0x17c0), 0xdd226990405836ada6dd1f4a394fbe381fc88b292b4d594710e5ed0065a03727) // fixed_comms[22].y_lo
            // Fixed-column commitment 23, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x17e0), 0x000000000000000000000000000000000a9b2a94614521a8afc9d1125e118bf1) // fixed_comms[23].x_hi
            mstore(add(payload, 0x1800), 0x594afe347aff428348ebca789fe921624f745dc715a8554a6929df4f80a66d7e) // fixed_comms[23].x_lo
            mstore(add(payload, 0x1820), 0x000000000000000000000000000000001780c4b8e57bd1c03e961bc384ea17be) // fixed_comms[23].y_hi
            mstore(add(payload, 0x1840), 0xcfe5343ae1e00948cfb2358490fa0f5d5b22175f3970e0807f22006b4aed96a9) // fixed_comms[23].y_lo
            // Fixed-column commitment 24, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1860), 0x0000000000000000000000000000000013a5ab746b7659ad0c6bedaf0cfbf296) // fixed_comms[24].x_hi
            mstore(add(payload, 0x1880), 0x671f2edb07fa0829d91e2b47cae3b4155261241a68514675a26f45146dd2f2bc) // fixed_comms[24].x_lo
            mstore(add(payload, 0x18a0), 0x000000000000000000000000000000000ad96946c5271d6a61337775cb840e7a) // fixed_comms[24].y_hi
            mstore(add(payload, 0x18c0), 0xfc962633e75a3caf2cb50fda6d862898efc117c4ecf372684f04c8f145d3a8ed) // fixed_comms[24].y_lo
            // Fixed-column commitment 25, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x18e0), 0x0000000000000000000000000000000006cdd80ac5ed39dcd5ccbc15dcd1bb34) // fixed_comms[25].x_hi
            mstore(add(payload, 0x1900), 0x3bf74541867cb923a5ca22c7d356194a4922a8034f4f356d781b4bdee8a46d4a) // fixed_comms[25].x_lo
            mstore(add(payload, 0x1920), 0x0000000000000000000000000000000009cf264ac4799de0cda2920c73eb8847) // fixed_comms[25].y_hi
            mstore(add(payload, 0x1940), 0x161c94f06fefe2afe3ae859480c50e13a3c3eca0d6b23649ec55d8cb3c3875d4) // fixed_comms[25].y_lo
            // Fixed-column commitment 26, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1960), 0x0000000000000000000000000000000009001464acc01bca52a9d0e4ee4e0737) // fixed_comms[26].x_hi
            mstore(add(payload, 0x1980), 0x36dcf031f364ac75f4c866d565dc77eff52fd2661535b0218a7d644d001be1ae) // fixed_comms[26].x_lo
            mstore(add(payload, 0x19a0), 0x0000000000000000000000000000000017375a69d5c3c4c63e6e039ea4326c55) // fixed_comms[26].y_hi
            mstore(add(payload, 0x19c0), 0x387c36dc18907273c7905b60e9d24c4e60077be3f31e7d553478f3bda9ee586f) // fixed_comms[26].y_lo
            // Fixed-column commitment 27, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x19e0), 0x00000000000000000000000000000000025ec09a7f72088c77e3d153901c4657) // fixed_comms[27].x_hi
            mstore(add(payload, 0x1a00), 0x1d3dcb0587e8f6331b3be6ded7e26e9dedb9d2dd57d2d3ff2aaf4320e10fdea0) // fixed_comms[27].x_lo
            mstore(add(payload, 0x1a20), 0x0000000000000000000000000000000007be839c5b168b957eee46f48b4330d9) // fixed_comms[27].y_hi
            mstore(add(payload, 0x1a40), 0x09c867ebba1f6aa7d045dba407b052475458a3a91d851ce935ab273614a6e1c7) // fixed_comms[27].y_lo
            // Fixed-column commitment 28, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1a60), 0x0000000000000000000000000000000014823a9c9261e5a4bd2e09ee21e020ca) // fixed_comms[28].x_hi
            mstore(add(payload, 0x1a80), 0x46d0ddd150334fd69e699b599baf7ef91a1631b55f81ba9241ac4a2865762349) // fixed_comms[28].x_lo
            mstore(add(payload, 0x1aa0), 0x000000000000000000000000000000000fbf02122a4d07e5acd2136074a764c5) // fixed_comms[28].y_hi
            mstore(add(payload, 0x1ac0), 0xd9829f42199c551d1981993921fbdf6734fd52c93d74ea41aff900f28b421f7f) // fixed_comms[28].y_lo
            // Fixed-column commitment 29, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1ae0), 0x000000000000000000000000000000000911a428acd9ccfb84b06cb9262cfc45) // fixed_comms[29].x_hi
            mstore(add(payload, 0x1b00), 0x72a5a03f8b5a64a4f49f5f1bfd1055edeb720538d3cb84987bd68743155746cf) // fixed_comms[29].x_lo
            mstore(add(payload, 0x1b20), 0x0000000000000000000000000000000006a9b4cc6298158d0a8778b42a10636a) // fixed_comms[29].y_hi
            mstore(add(payload, 0x1b40), 0xe1bec9d1e4ae7cbd9ab550187edeb0e69e2fda48a631aba4c95d5f8af266931e) // fixed_comms[29].y_lo
            // Fixed-column commitment 30, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1b60), 0x000000000000000000000000000000000b11f136e78dc85baad0632cab2bcca3) // fixed_comms[30].x_hi
            mstore(add(payload, 0x1b80), 0x7e8eb71138bf35a4699742bc688c53f0da2cc4cf38c6f6195623f855ce8fb085) // fixed_comms[30].x_lo
            mstore(add(payload, 0x1ba0), 0x00000000000000000000000000000000120ace22b86fae81b8bf4ddb9879a8f5) // fixed_comms[30].y_hi
            mstore(add(payload, 0x1bc0), 0x7bac22c1c4c3334bd746ba2207f152fb0ef3f2c78155053b7bdf854b99224f59) // fixed_comms[30].y_lo
            // Fixed-column commitment 31, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1be0), 0x0000000000000000000000000000000000642fd2d989e0204166a9f2b88ce582) // fixed_comms[31].x_hi
            mstore(add(payload, 0x1c00), 0xd1d1027225970a5a16f4cd7379be2fba9b9fda57b314add5399cad9f3741a1bd) // fixed_comms[31].x_lo
            mstore(add(payload, 0x1c20), 0x0000000000000000000000000000000005bcccbac7d2b50604f69ebb8b6e18a7) // fixed_comms[31].y_hi
            mstore(add(payload, 0x1c40), 0x9156c1d8a2e050ecfd27452f9949d6c02e2df47797b280c634de738d65ae955f) // fixed_comms[31].y_lo
            // Fixed-column commitment 32, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1c60), 0x0000000000000000000000000000000006c201a513c7923796f901e7642d2ece) // fixed_comms[32].x_hi
            mstore(add(payload, 0x1c80), 0x7787bcd9babdc7d5466c582a68f70086ce17b770437d9761dfa88350aec2ae99) // fixed_comms[32].x_lo
            mstore(add(payload, 0x1ca0), 0x000000000000000000000000000000001353aad149178bf14d7fca9d20cda95f) // fixed_comms[32].y_hi
            mstore(add(payload, 0x1cc0), 0x438ee23c877930d6f030274aec66093e5d51f6040d41b015509adde68de3a8c4) // fixed_comms[32].y_lo
            // Fixed-column commitment 33, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1ce0), 0x000000000000000000000000000000000f94234cb3e58680903f77f2dbe3304a) // fixed_comms[33].x_hi
            mstore(add(payload, 0x1d00), 0x156370047611c0f940473d338e1e9eb42f5ab07e2223cc966b081a50097fb9a1) // fixed_comms[33].x_lo
            mstore(add(payload, 0x1d20), 0x0000000000000000000000000000000016dc6266810985c4484abecd130f723d) // fixed_comms[33].y_hi
            mstore(add(payload, 0x1d40), 0xa46f66170a28d1f1a58d609e0c88bf64fa4c44bb369c25ae1a5518b7803fce71) // fixed_comms[33].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1d60), 0x0000000000000000000000000000000004c86f70caf7fee8a2fcdbf1ec0d3816) // permutation_comms[0].x_hi
            mstore(add(payload, 0x1d80), 0x9295135c902dc911c6e9707802702ebe9eaea9477837e3dfe6716f2881ae2915) // permutation_comms[0].x_lo
            mstore(add(payload, 0x1da0), 0x00000000000000000000000000000000183e3f41f2cf46c61a8601d103bbb58d) // permutation_comms[0].y_hi
            mstore(add(payload, 0x1dc0), 0x492de4fa28e9913e9cd27720618ac1dfd8acf48eec372e9e4b9f34c92b61165f) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1de0), 0x000000000000000000000000000000000fd4e9d91f073e8cee522648aa833adc) // permutation_comms[1].x_hi
            mstore(add(payload, 0x1e00), 0x9e37a59bf55db5954697d4d2c74f195a640cca7bd9739bdaede4ca5e47a8ad8f) // permutation_comms[1].x_lo
            mstore(add(payload, 0x1e20), 0x0000000000000000000000000000000009c2865dab09612c232174c3ae1c75f3) // permutation_comms[1].y_hi
            mstore(add(payload, 0x1e40), 0x3afcd76219dc526127fa2932a01d0d3fa2fd64e4cdf51d0d4b2a2c805796f9c1) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1e60), 0x0000000000000000000000000000000009b860a4cfa9dece860a67ef6f932d9e) // permutation_comms[2].x_hi
            mstore(add(payload, 0x1e80), 0x02063c7fd6bad8e7118d0f7231d02d57f6981d121405a4ce4f12a67e48103c94) // permutation_comms[2].x_lo
            mstore(add(payload, 0x1ea0), 0x00000000000000000000000000000000058ce66dea24f44860be8d84ada2a1b0) // permutation_comms[2].y_hi
            mstore(add(payload, 0x1ec0), 0xa91ea0949ad550d013372a33cf91c5d8e56dffe6b9d82e930a9568d2cc675ca2) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1ee0), 0x00000000000000000000000000000000045578fe017a32f70cdc7c712c9069d7) // permutation_comms[3].x_hi
            mstore(add(payload, 0x1f00), 0xc1bf3860e618c9912a3cd20061d6abe059cd1362798a30abd36d38bd6400039a) // permutation_comms[3].x_lo
            mstore(add(payload, 0x1f20), 0x0000000000000000000000000000000007169efe0685b6e9589454410b868eb2) // permutation_comms[3].y_hi
            mstore(add(payload, 0x1f40), 0x2edce0b5021e3355ecfa8b9d29991755788f33cafd94e8438c26bac0fe4ed2fd) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1f60), 0x000000000000000000000000000000000313cc721dec571452e371b7b3d00e55) // permutation_comms[4].x_hi
            mstore(add(payload, 0x1f80), 0x6851243940a0d6c9201f0fdf9d6fb126eb50bdec020efe52030c2fb7db4684a1) // permutation_comms[4].x_lo
            mstore(add(payload, 0x1fa0), 0x000000000000000000000000000000000f430d37565d4c01042d5137162c4bf6) // permutation_comms[4].y_hi
            mstore(add(payload, 0x1fc0), 0x4d226373e89c6a1741b4e41e9961cba6d39df51576e41e0de473276a766d185b) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1fe0), 0x0000000000000000000000000000000009eda4a3b1f6ff70f1ebbd9f02cc1a39) // permutation_comms[5].x_hi
            mstore(add(payload, 0x2000), 0x6fa5191dcf5c8e27df19783dc67f8607d86525e8883bd1e53f28986edc589e4a) // permutation_comms[5].x_lo
            mstore(add(payload, 0x2020), 0x0000000000000000000000000000000010bb7fe9fb34830b269000a315658015) // permutation_comms[5].y_hi
            mstore(add(payload, 0x2040), 0x8663ab959d2b3d984d37f5dae763b04c5221a7ae42f2bfee2764efdc5b2aecf3) // permutation_comms[5].y_lo
            // Permutation commitment 6, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2060), 0x00000000000000000000000000000000124eda5fd162904f0dcccbd27758b3a4) // permutation_comms[6].x_hi
            mstore(add(payload, 0x2080), 0x44665d36c1ca8b89be7b001dfcee9580128f658dd8698847db0776894f671ba5) // permutation_comms[6].x_lo
            mstore(add(payload, 0x20a0), 0x0000000000000000000000000000000006b996c259c4f9a16537008883be9a3f) // permutation_comms[6].y_hi
            mstore(add(payload, 0x20c0), 0x1c751bfd1d83b6757cc6b39cefb188e8e6d86de8f73620d5e4a61ec07ec06d4d) // permutation_comms[6].y_lo
            // Permutation commitment 7, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x20e0), 0x00000000000000000000000000000000091f11083aad947dfbd44900baa9efdc) // permutation_comms[7].x_hi
            mstore(add(payload, 0x2100), 0x9fcd2a8fc8c7208cbfe9d265f9a44cd2afabca2d0c303d33ec5ffe42d146a590) // permutation_comms[7].x_lo
            mstore(add(payload, 0x2120), 0x00000000000000000000000000000000065f787b4b4b53cd6f15d26d2865d48c) // permutation_comms[7].y_hi
            mstore(add(payload, 0x2140), 0x5e0626478258a76b98cf431650662a25b3e6434f1131dc7238dc548cf5143fdd) // permutation_comms[7].y_lo
            // Permutation commitment 8, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2160), 0x0000000000000000000000000000000001fb165e7c01bff27431c71af2d3246e) // permutation_comms[8].x_hi
            mstore(add(payload, 0x2180), 0xfc5a2c8fec159676d5052208b6be067e936f0a474e6840d467bf549982c78753) // permutation_comms[8].x_lo
            mstore(add(payload, 0x21a0), 0x0000000000000000000000000000000002f45abe602bd190603ab9ca0a1ae254) // permutation_comms[8].y_hi
            mstore(add(payload, 0x21c0), 0xdfb4541c1a7053ed437c3881620497d67c0b4dab076675a848e87ef97bd39f88) // permutation_comms[8].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x21e1)
        }
    }
}