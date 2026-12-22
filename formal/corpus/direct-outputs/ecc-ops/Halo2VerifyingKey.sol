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
            mstore(add(payload, 0x0000), 0x1e3ef36b62dda2e46c2c48507891c016b57f25e09879b82fc3000d9e62808a8e) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000002) // num_instances
            mstore(add(payload, 0x0040), 0x000000000000000000000000000000000000000000000000000000000000000b) // k
            mstore(add(payload, 0x0060), 0x73df299e3f3849988a3370cd08a0a3ca53132c4e7f9e5c33801fffff00200001) // n_inv
            mstore(add(payload, 0x0080), 0x6d031f1b5c49c83409f1ca610a08f16655ea6811be9c622d4a838b5d59cd79e5) // omega
            mstore(add(payload, 0x00a0), 0x55612c879036d62fae65b5bdd485b39aa954d02ff707ac89dc982deab639eb06) // omega_inv
            mstore(add(payload, 0x00c0), 0x33dc2a0011d0128b4df1c0100c05fb20e58a365beaee9aa1222a95355823a93a) // omega_inv_to_l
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
            mstore(add(payload, 0x0400), 0x2a9318e74bfa2b48f5fd9207e6bd7fd4292d7f6d37579d2601065fd6d6343eb1) // QC_0 = 0x2a9318e74bfa2b48f5fd9207e6bd7fd4292d7f6d37579d2601065fd6d6343eb1
            mstore(add(payload, 0x0420), 0x1b8114c381b922fd5d6d241210e2d8a68ad5744053ba9e776118de4107b51ace) // QC_1 = 0x1b8114c381b922fd5d6d241210e2d8a68ad5744053ba9e776118de4107b51ace
            mstore(add(payload, 0x0440), 0x3df32e4cc4cb2ed20e5d21899cf5331775990ccaec4c09b4e3717213fcc0d763) // QC_2 = 0x3df32e4cc4cb2ed20e5d21899cf5331775990ccaec4c09b4e3717213fcc0d763
            mstore(add(payload, 0x0460), 0x3f05c4df7a6664dabe258779bf548eb4007f33601591080b3ecd34aea0e1edc1) // QC_3 = 0x3f05c4df7a6664dabe258779bf548eb4007f33601591080b3ecd34aea0e1edc1
            mstore(add(payload, 0x0480), 0x404d21073985d14e432a4ad76d3fae06ca74314b950fe7b1d7f501cd31a8b374) // QC_4 = 0x404d21073985d14e432a4ad76d3fae06ca74314b950fe7b1d7f501cd31a8b374
            mstore(add(payload, 0x04a0), 0x0b2cc8704264c6bd81bc620e9e524d4b73e9b2317679422ff7fa1603955649f1) // QC_5 = 0xb2cc8704264c6bd81bc620e9e524d4b73e9b2317679422ff7fa1603955649f1
            mstore(add(payload, 0x04c0), 0x0fdf664da55059fa5a9388c641035d496d0bb519834348b4e2a8fc8c637f1a1f) // QC_6 = 0xfdf664da55059fa5a9388c641035d496d0bb519834348b4e2a8fc8c637f1a1f
            mstore(add(payload, 0x04e0), 0x5e1d3dbecda6214343e24a47f45c5d033197ad01b65a730af95dc57e90c49140) // QC_7 = 0x5e1d3dbecda6214343e24a47f45c5d033197ad01b65a730af95dc57e90c49140
            mstore(add(payload, 0x0500), 0x6bd72f9cfc53af9d931896e77ea5c61244cb6d5fae8954f37dc7b9002f5aa78a) // QC_8 = 0x6bd72f9cfc53af9d931896e77ea5c61244cb6d5fae8954f37dc7b9002f5aa78a
            mstore(add(payload, 0x0520), 0x4997c5aa3a5fa07bcaf880a9054bef831effbd9cd58e46d9bb4fb88ef99de0db) // QC_9 = 0x4997c5aa3a5fa07bcaf880a9054bef831effbd9cd58e46d9bb4fb88ef99de0db
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0540), 0x000000000000000000000000000000000caf3e3a061c9275ffb128d8a75319cf) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0560), 0x983d736ce40279e5a9d62258d02f48aa8e5846fcc173932b0c4d3d2c06e1b2eb) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0580), 0x0000000000000000000000000000000016ec03fcf0ff793c9afecac7adc902c5) // fixed_comms[0].y_hi
            mstore(add(payload, 0x05a0), 0x761812d299db744655ff88a817e7327234c3ba5174e2014212e9a955068afbb6) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05c0), 0x000000000000000000000000000000000b541dd829c7f3f7fd0c74000e4aa441) // fixed_comms[1].x_hi
            mstore(add(payload, 0x05e0), 0x9a41cc88bdfa57905d31c5a0033fbcf9bc5664b522137b00ff7291ba3d821bcc) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0600), 0x000000000000000000000000000000000a97aee54a69c23d45471505c2b6e3d5) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0620), 0x8ebc1775f970d7c7518e9a67ae9c27389668303343642e7940075d2bb593d083) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0640), 0x000000000000000000000000000000000168c0a80394873bfe31fe3c6adb4d6d) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0660), 0x1bebabb8f10e5dea2917c52c7d35000136b62b2d1e2262277c4edb8db90abe81) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0680), 0x00000000000000000000000000000000026ed516156d10bca992e9cd25ad7117) // fixed_comms[2].y_hi
            mstore(add(payload, 0x06a0), 0x7fbbb5ba3c14f7b131ff4784fa2a44d3099bd5d14760aa60be1fc6ee3da0cf19) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06c0), 0x000000000000000000000000000000001692a01b4396e0642009abfd37bc38a7) // fixed_comms[3].x_hi
            mstore(add(payload, 0x06e0), 0xaa45f2c108387c3022a51fb21fc829753f375e7b1a1e17683526a837636885f8) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0700), 0x000000000000000000000000000000000bd167a64d66a52a66d3f89d82c04170) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0720), 0xb33cd13820a59d8c9c0240685b6f675b9263771df83298cd34891c9693fb99b8) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0740), 0x0000000000000000000000000000000008bf1dab23cdc8cfe43b3d22638860d5) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0760), 0xf73332b767b0bbed8821632411532519c19af9c022871d36cad0a17647f54cb0) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0780), 0x0000000000000000000000000000000017040803b0cf9e639032e854f39ee81c) // fixed_comms[4].y_hi
            mstore(add(payload, 0x07a0), 0xc225c4bcad8a6761e6cea35d475224887135f893cfe6613b5e58fa88cdcaa933) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07c0), 0x000000000000000000000000000000000f2af30c2911a5289774af50c64337ca) // fixed_comms[5].x_hi
            mstore(add(payload, 0x07e0), 0x4930d3b2165e1ec967682edb3c7e5d28f4d13f6258e0f5c227bbdf20125a48e3) // fixed_comms[5].x_lo
            mstore(add(payload, 0x0800), 0x000000000000000000000000000000000b6fab3c7d3b7b9b2af619db6a621a32) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0820), 0x581c22e3d43308cf446e8d176d2da267bd76a8ad733fc26ffa9ae5a8c802d654) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0840), 0x0000000000000000000000000000000013d585f1afbf135ca834257f9f2b1a51) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0860), 0x51683c4e5ed368a28a4ea10c3ebfb34915613233777b9f65fd2c8ac4a209fa74) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0880), 0x000000000000000000000000000000001076dbd311ed7488f6d6119d4390b244) // fixed_comms[6].y_hi
            mstore(add(payload, 0x08a0), 0x54c11edb897ab766ee7d9dc88b81bce7ee4e9f62f99bc4479c0f83e5a9bc21c1) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08c0), 0x00000000000000000000000000000000177ac0d97e6f95a1b9696a5f175bd670) // fixed_comms[7].x_hi
            mstore(add(payload, 0x08e0), 0x4be0000d633af15689191a462e15c34abb25a3986dda5bf7e7f02c9bc954fd34) // fixed_comms[7].x_lo
            mstore(add(payload, 0x0900), 0x000000000000000000000000000000001934cb7c38d656ec484b25bf22809d25) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0920), 0x019f6325461b4d520283a9339ecd4b8e25083c08cb04781b5c3e5ce75551d012) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0940), 0x0000000000000000000000000000000002e9fcba23ae5bd0062072229c62e0f8) // fixed_comms[8].x_hi
            mstore(add(payload, 0x0960), 0x616fca6fb0b360bd397f759697e99e6f2919fb75c28679d7651747985f43db76) // fixed_comms[8].x_lo
            mstore(add(payload, 0x0980), 0x0000000000000000000000000000000019d0fb454949980b39a588c7ebd3092a) // fixed_comms[8].y_hi
            mstore(add(payload, 0x09a0), 0xa2e5a612fbad13b047c6abe53117779f945c8b2a9c39ab70457ed041fb832760) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x09c0), 0x0000000000000000000000000000000008fa2b1a53fe3b0b0aef4bd2e14dccf0) // fixed_comms[9].x_hi
            mstore(add(payload, 0x09e0), 0xe98d0fb9b1a77e11beac67c4e6648d0f0a26491d70975d7b75713d6d54aec93b) // fixed_comms[9].x_lo
            mstore(add(payload, 0x0a00), 0x0000000000000000000000000000000013b9679caffda04ade12390b2f4f85f4) // fixed_comms[9].y_hi
            mstore(add(payload, 0x0a20), 0xb5a53248599263d6207319c06b326d682367cf94f240c7ce60da077f9e854051) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0a40), 0x00000000000000000000000000000000060941ced6882dcbca2eb6da36bbccf4) // fixed_comms[10].x_hi
            mstore(add(payload, 0x0a60), 0x49707394089b0776055af60bc018335577c4970e8fb2f8cc41450fa7b2ce5411) // fixed_comms[10].x_lo
            mstore(add(payload, 0x0a80), 0x00000000000000000000000000000000198e1569b7a9630b1380ef2d2d23c548) // fixed_comms[10].y_hi
            mstore(add(payload, 0x0aa0), 0x1e83ad011eef9436ad74cb7d81c0e86f45759271c0141425148ab50d02242c49) // fixed_comms[10].y_lo
            // Fixed-column commitment 11, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ac0), 0x00000000000000000000000000000000117403345bb98ecfa62f3b199fb5c673) // fixed_comms[11].x_hi
            mstore(add(payload, 0x0ae0), 0xde0a3c90446a51903a10b7c669399d0c9478806075f61b4c3812cc9e048c441a) // fixed_comms[11].x_lo
            mstore(add(payload, 0x0b00), 0x0000000000000000000000000000000008ba92558316483c8e86bbc9e193571e) // fixed_comms[11].y_hi
            mstore(add(payload, 0x0b20), 0x62b23f4c1cc05aec1ec528157079cc954ddf105cfd0e47dc916faf04467d1741) // fixed_comms[11].y_lo
            // Fixed-column commitment 12, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0b40), 0x000000000000000000000000000000000295ec9c96cfd43e92bfd4b4f0f2ae7c) // fixed_comms[12].x_hi
            mstore(add(payload, 0x0b60), 0x704fbcfb25bdc2dfba9004b99b557988c7606ecfde0c95b6f958277ea1c63cbf) // fixed_comms[12].x_lo
            mstore(add(payload, 0x0b80), 0x0000000000000000000000000000000006143ea4aedc1e4d27e30f0a2346f318) // fixed_comms[12].y_hi
            mstore(add(payload, 0x0ba0), 0x177287fc921762dc4840b539c1c24db8b74fb68156e4e66ceb3319762d878395) // fixed_comms[12].y_lo
            // Fixed-column commitment 13, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0bc0), 0x0000000000000000000000000000000019c3ec383bc04d3422c347d696251833) // fixed_comms[13].x_hi
            mstore(add(payload, 0x0be0), 0x9cc60d032b941ba7ebf006ea744a167a05dd15cf2c97742267c72241fc4c3e50) // fixed_comms[13].x_lo
            mstore(add(payload, 0x0c00), 0x0000000000000000000000000000000007bfbf5e03085b20f6222e5dfa24ec8e) // fixed_comms[13].y_hi
            mstore(add(payload, 0x0c20), 0x1d05d0a5f1c3010ff4ceb349352099d0604709e7ab4a11dd425636c82dfa4888) // fixed_comms[13].y_lo
            // Fixed-column commitment 14, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0c40), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].x_hi
            mstore(add(payload, 0x0c60), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].x_lo
            mstore(add(payload, 0x0c80), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].y_hi
            mstore(add(payload, 0x0ca0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].y_lo
            // Fixed-column commitment 15, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0cc0), 0x0000000000000000000000000000000001b2c62a9d8a3e7f67e0cfbcf259e815) // fixed_comms[15].x_hi
            mstore(add(payload, 0x0ce0), 0x057879c3b5b6e4ab16bb1eaf9706cd7e6622a208238696a49a3efaabcb45a6ef) // fixed_comms[15].x_lo
            mstore(add(payload, 0x0d00), 0x00000000000000000000000000000000045da263290bd4a529e1cb3d87bfd1b5) // fixed_comms[15].y_hi
            mstore(add(payload, 0x0d20), 0xf49be8bc6186dc012401c21d6623789f9c86eb815b02c28347e759272da1d232) // fixed_comms[15].y_lo
            // Fixed-column commitment 16, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0d40), 0x0000000000000000000000000000000012f94a4ef38c8b61383fc097e90638e1) // fixed_comms[16].x_hi
            mstore(add(payload, 0x0d60), 0x113b92fc3b8dde0dc9f350bc56672aaac06b597571c180f0e1bcedd1479e553a) // fixed_comms[16].x_lo
            mstore(add(payload, 0x0d80), 0x000000000000000000000000000000000819c16dbbf1e6cc5d14e191cd777478) // fixed_comms[16].y_hi
            mstore(add(payload, 0x0da0), 0xdb92c69680ad53914674022782241e5837f18297a28464d57068633e2c3b5e20) // fixed_comms[16].y_lo
            // Fixed-column commitment 17, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0dc0), 0x000000000000000000000000000000001769e9366f949a4b44449bcb7ec412c1) // fixed_comms[17].x_hi
            mstore(add(payload, 0x0de0), 0x27b276b9f4eee75008dcda3920268984705ece41bb6cd2daed029579f4209236) // fixed_comms[17].x_lo
            mstore(add(payload, 0x0e00), 0x0000000000000000000000000000000001fdda5e434dae33872a7ff843cd326d) // fixed_comms[17].y_hi
            mstore(add(payload, 0x0e20), 0xd1d0780e277b894f887127b64e2c7bf95af967187f12116120713ddbdf5658b6) // fixed_comms[17].y_lo
            // Fixed-column commitment 18, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0e40), 0x00000000000000000000000000000000052cefff9dccf033ecf7844215b02e7b) // fixed_comms[18].x_hi
            mstore(add(payload, 0x0e60), 0x950115dc11d83c8cf2d908145b538ea7bb004ae955e80e8356390ba89b7ff267) // fixed_comms[18].x_lo
            mstore(add(payload, 0x0e80), 0x000000000000000000000000000000000311bcbb522d3deeba46136d94312242) // fixed_comms[18].y_hi
            mstore(add(payload, 0x0ea0), 0xb07bccb203de71f36126156ec0e5d7bddf4e1f66cff0ca09d13fa2952078b04c) // fixed_comms[18].y_lo
            // Fixed-column commitment 19, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ec0), 0x0000000000000000000000000000000008f7583e902e9334632e95bb86a69c8a) // fixed_comms[19].x_hi
            mstore(add(payload, 0x0ee0), 0x1a30ad9b9813e4373fbfac3e2ad79635c1a665dd03d46215e4624544110a4780) // fixed_comms[19].x_lo
            mstore(add(payload, 0x0f00), 0x00000000000000000000000000000000067ca5ebe8bbdea60b9af2be469b5243) // fixed_comms[19].y_hi
            mstore(add(payload, 0x0f20), 0x5dc91bc38ad675ed4233882ec972b1fef761c0d6e9a5bdadf6bc6963769566ab) // fixed_comms[19].y_lo
            // Fixed-column commitment 20, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0f40), 0x0000000000000000000000000000000002a36e45e3ed2021ba45089f60228f4d) // fixed_comms[20].x_hi
            mstore(add(payload, 0x0f60), 0xdd58be82cc04dbe8f1e69ba133f14afda4f47817ba00e60fc0647d7755d07291) // fixed_comms[20].x_lo
            mstore(add(payload, 0x0f80), 0x0000000000000000000000000000000012ae2c6e7b8246227c36fd75d57f18c2) // fixed_comms[20].y_hi
            mstore(add(payload, 0x0fa0), 0xbfc96493f9955a77dec2d81ab1eb3d0227f238189839f8075112a767a51f00e1) // fixed_comms[20].y_lo
            // Fixed-column commitment 21, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0fc0), 0x00000000000000000000000000000000095b9800076246d427bd1639e5548d6b) // fixed_comms[21].x_hi
            mstore(add(payload, 0x0fe0), 0x1b51e52a4ecc69914251a37eb512e6771b1943eee910ede5e0762deef85c838e) // fixed_comms[21].x_lo
            mstore(add(payload, 0x1000), 0x00000000000000000000000000000000079313101788fe3a905d86d38d0730dc) // fixed_comms[21].y_hi
            mstore(add(payload, 0x1020), 0x38da98bca9de1012b6684de12228ec11309e0a575580901f78167961ff212ace) // fixed_comms[21].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1040), 0x000000000000000000000000000000000a3f9442e95e24394fff876691878edf) // permutation_comms[0].x_hi
            mstore(add(payload, 0x1060), 0xabb582863b8e7ee01f5a7fb0e444b0b8590f329300988f47cbd5f71948f8be40) // permutation_comms[0].x_lo
            mstore(add(payload, 0x1080), 0x000000000000000000000000000000000525ab62c6f04a8e07ddf5db894872d7) // permutation_comms[0].y_hi
            mstore(add(payload, 0x10a0), 0xe94cec85e240e43973e06059bebc4b2473d3aaa0e051561ea70ca2159a596ab1) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x10c0), 0x0000000000000000000000000000000001f40dfff47f4bade85e5dace1e3dcf0) // permutation_comms[1].x_hi
            mstore(add(payload, 0x10e0), 0xcdb09af5e8280ca879d49dbcc66814f2c825d822a98321d0faceecf3f96b58e8) // permutation_comms[1].x_lo
            mstore(add(payload, 0x1100), 0x000000000000000000000000000000001067256c00b528a1ae39ff8107fbf283) // permutation_comms[1].y_hi
            mstore(add(payload, 0x1120), 0x7f64aca51e76034b4ee4df1166d4d1e7ca847c03b0c7939e6e7f3ab77fd71969) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1140), 0x00000000000000000000000000000000130b7371f717e71a7cf7d75ba323aa9d) // permutation_comms[2].x_hi
            mstore(add(payload, 0x1160), 0x3c3984432a04f45042caec0d348f3b0dec582451746fd4cad63ec1d257c8202d) // permutation_comms[2].x_lo
            mstore(add(payload, 0x1180), 0x0000000000000000000000000000000017e96a110eba754f4e5d334794fe18c6) // permutation_comms[2].y_hi
            mstore(add(payload, 0x11a0), 0xa47dd1b88d0a41fd535610d331bc1bd222390904de053a373e1feb17d83e9dca) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x11c0), 0x0000000000000000000000000000000014d4350ecb7626ab5eeff2d475e857d4) // permutation_comms[3].x_hi
            mstore(add(payload, 0x11e0), 0xe85de242ca9c07eb4d55d0108034ab00e6fb79e81aca406913d5c0a6771d9be6) // permutation_comms[3].x_lo
            mstore(add(payload, 0x1200), 0x0000000000000000000000000000000010bf6d9ad6b9179972faae3607498cd6) // permutation_comms[3].y_hi
            mstore(add(payload, 0x1220), 0xf35b560c7b76575b16a40e7994641e3a4d98eb2b6c7bdfd3f2259899e63b59dc) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1240), 0x0000000000000000000000000000000017b9758df59547feeaa5a47e7540b23d) // permutation_comms[4].x_hi
            mstore(add(payload, 0x1260), 0x56bbfe3a18593e9a5a0d1ad5cb36e84d557f35a3a8e4d51721cb4e620df9ac07) // permutation_comms[4].x_lo
            mstore(add(payload, 0x1280), 0x00000000000000000000000000000000093cf38175982acdc1f62930b636b6b7) // permutation_comms[4].y_hi
            mstore(add(payload, 0x12a0), 0xa7f119854c59ff9fc5595d5a9c35fb168c4c81f47bbcc72c7d6e561a5518b0ed) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x12c0), 0x0000000000000000000000000000000017fe30dea22920d555273d9c35b0e2fd) // permutation_comms[5].x_hi
            mstore(add(payload, 0x12e0), 0x87ea482cd97d8f8a5987dff87d74f726fe35d310703cc455a055cc0433c79dc4) // permutation_comms[5].x_lo
            mstore(add(payload, 0x1300), 0x000000000000000000000000000000001976d8336ac02d9baf4725fa8d7ae31c) // permutation_comms[5].y_hi
            mstore(add(payload, 0x1320), 0xda00b8b6513dc529cd1b02c0ae76442eff93afaaebcc87bbe095dbc28002abf6) // permutation_comms[5].y_lo
            // Permutation commitment 6, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1340), 0x00000000000000000000000000000000124eda5fd162904f0dcccbd27758b3a4) // permutation_comms[6].x_hi
            mstore(add(payload, 0x1360), 0x44665d36c1ca8b89be7b001dfcee9580128f658dd8698847db0776894f671ba5) // permutation_comms[6].x_lo
            mstore(add(payload, 0x1380), 0x0000000000000000000000000000000006b996c259c4f9a16537008883be9a3f) // permutation_comms[6].y_hi
            mstore(add(payload, 0x13a0), 0x1c751bfd1d83b6757cc6b39cefb188e8e6d86de8f73620d5e4a61ec07ec06d4d) // permutation_comms[6].y_lo
            // Permutation commitment 7, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x13c0), 0x00000000000000000000000000000000176e5bc64ba0824f08c68d2d9375276e) // permutation_comms[7].x_hi
            mstore(add(payload, 0x13e0), 0xee3387b235eb9cc0b789e00f0fcf617bbe0650d7ae83151bc03f5292d4af104b) // permutation_comms[7].x_lo
            mstore(add(payload, 0x1400), 0x0000000000000000000000000000000013e284dcdd8776554478246493138212) // permutation_comms[7].y_hi
            mstore(add(payload, 0x1420), 0x9962cb5e21d483b5c933f27bd0a503ebfd618a4ac2c05978c7a77da8b9b162a0) // permutation_comms[7].y_lo
            // Permutation commitment 8, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1440), 0x000000000000000000000000000000000af2a8f055e40edfa29c095b2b5544b3) // permutation_comms[8].x_hi
            mstore(add(payload, 0x1460), 0x7bb3a25af324f9f64e1a116088b7f46e99ddce7834046a2dd4a78d03d0c671c9) // permutation_comms[8].x_lo
            mstore(add(payload, 0x1480), 0x000000000000000000000000000000001247d6c9cbfd7a78daf386d550274c63) // permutation_comms[8].y_hi
            mstore(add(payload, 0x14a0), 0x980bfe2ea1494c265a24e665bc9b17cb9a007f2a9b6fb74022384a5f9362ec57) // permutation_comms[8].y_lo
            // Permutation commitment 9, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x14c0), 0x0000000000000000000000000000000000455365208bea7d029e90c804d0a46f) // permutation_comms[9].x_hi
            mstore(add(payload, 0x14e0), 0x85390bfe8c69669857745b171397ae32f899b2e79dac1350add11edbbea7c092) // permutation_comms[9].x_lo
            mstore(add(payload, 0x1500), 0x0000000000000000000000000000000009fdc1b508b62c2634ea9ad98a484901) // permutation_comms[9].y_hi
            mstore(add(payload, 0x1520), 0xa03eb99980c0ceda7b030ac6f3f49ab81d4f245b3d2eeb5c8049873ce09dd14f) // permutation_comms[9].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x1541)
        }
    }
}