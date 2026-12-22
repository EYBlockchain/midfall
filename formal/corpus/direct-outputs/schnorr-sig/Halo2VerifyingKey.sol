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
            mstore(add(payload, 0x0000), 0x13f137cc2c2e7463c3b6a3d8450c49b81290f99b15c34cf9f3bc3b78dcaac084) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000003) // num_instances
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
            mstore(add(payload, 0x0540), 0x000000000000000000000000000000001647e32a62c56f6be9874e8e02357e05) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0560), 0x9212d533ee2ecda7487d891b0f5f5c5700fac28c2649302f3fd07216a7be48a5) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0580), 0x00000000000000000000000000000000157a3cc3dde6b1e91cbf04bc7b7b732a) // fixed_comms[0].y_hi
            mstore(add(payload, 0x05a0), 0xf250477064b949b2b97a5d2899f272c938fd4336f1fa6b86ef74a604f8878c03) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05c0), 0x0000000000000000000000000000000006074941d853bab91655650d1e8ddfe0) // fixed_comms[1].x_hi
            mstore(add(payload, 0x05e0), 0xa9695b3e513726348d9f21603d1f7f95d1c84815ff80b6bb58aafd4143a794a7) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0600), 0x0000000000000000000000000000000014f21e670890b7af123ac772e0bad534) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0620), 0xa0217cf0ac0104641ad62e26b7e8f0725b148d74c645d72d20537e4b763cee45) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0640), 0x00000000000000000000000000000000180ec8a1366fc7985de66c1dd0b1b4eb) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0660), 0xf5687c19a0cffb55de18dc9f610bf239f53e4fe02407a8ddbf7c28bdbfbd60d1) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0680), 0x00000000000000000000000000000000132f9b8f6734d87d005750b71d94f7f1) // fixed_comms[2].y_hi
            mstore(add(payload, 0x06a0), 0xa6d9968a2328711f256e3d83d4f578496794ca3e19c03d2683330a6df90dcb78) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06c0), 0x0000000000000000000000000000000000d5d055de96f9e2beb6bb9189853bc9) // fixed_comms[3].x_hi
            mstore(add(payload, 0x06e0), 0xcb309544f6c925eb780a61235714eb5b8f0f2940373e4bf2039cf55a4399f509) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0700), 0x00000000000000000000000000000000077e4fb8b5b0d2c8058ce1ca6cfd6f81) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0720), 0x734f51488175d48a8e0b3ee2f8501d83d8294d6205b62d5f332c4c0c922c8bde) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0740), 0x0000000000000000000000000000000017d9121c7f58beaa119543c2049ed3c2) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0760), 0xb93832bd5bd0569b18f14d1a6cc7029847069febc661fc68754f8728f12bddc3) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0780), 0x00000000000000000000000000000000094dae9a88d004d2a2e3184bff6f030a) // fixed_comms[4].y_hi
            mstore(add(payload, 0x07a0), 0x0f11f08c1fa69d31cf5e5a96a7446626c6438ec029b9c4222c7c8610e2e15fe2) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07c0), 0x00000000000000000000000000000000113fed13bb8ebaafe81f92f972aef3d5) // fixed_comms[5].x_hi
            mstore(add(payload, 0x07e0), 0xd190aad43f3444dd2a1499eb91007e8a6ce5047038be2da1d17f28069567a0c5) // fixed_comms[5].x_lo
            mstore(add(payload, 0x0800), 0x00000000000000000000000000000000071fa247a7af3674d75587b6c94fc94f) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0820), 0x8861234ed4af52c976bddffaa496c32c1a0516a153975747ec73f9d2aa2dd4c6) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0840), 0x00000000000000000000000000000000082eebd9508a1328f559c75fe171a1c9) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0860), 0xe130e64b2068e40d377c69c3f588cd4511a9df80c9022fd3a05421425f35dc1d) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0880), 0x00000000000000000000000000000000022adac8e8b324e96a5ed3778662d627) // fixed_comms[6].y_hi
            mstore(add(payload, 0x08a0), 0xdc286102619ae632c77be29367989b6bb09f7679ff28d1483915fef2aa5c5689) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08c0), 0x000000000000000000000000000000000b8177b10fbbedc70ed2cd70539dd6c5) // fixed_comms[7].x_hi
            mstore(add(payload, 0x08e0), 0xbd1c7d8f6870a6541610dc4bc28bbb712e1b28fca1b1c7b3639888fb18316c38) // fixed_comms[7].x_lo
            mstore(add(payload, 0x0900), 0x000000000000000000000000000000000b47e4efbc23c93e03039c4a4fd0f189) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0920), 0x49c8eef2fc2d2396f63ac2b7970ae12417d5bd64531493e886c7de15bb1be667) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0940), 0x000000000000000000000000000000000325ba553465a5cdb1bd2d5ab2a2de2a) // fixed_comms[8].x_hi
            mstore(add(payload, 0x0960), 0xbc09dc5fdf72f3e378e44f3f3ed8863dfa2c7a330f6edf80bf2e14a8c9c88c3c) // fixed_comms[8].x_lo
            mstore(add(payload, 0x0980), 0x000000000000000000000000000000000ce8ec6ca957aa5d1541a956c87de782) // fixed_comms[8].y_hi
            mstore(add(payload, 0x09a0), 0xb325556e45e39c1abfce23af9648c46e5288b91764f386333ef1d5d6dd6670ea) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x09c0), 0x0000000000000000000000000000000012153fa998fc9586db0df342059cffd7) // fixed_comms[9].x_hi
            mstore(add(payload, 0x09e0), 0xbb570a0850dce58223458b7ff84763e372e09cacdee743cb06cb7bec6105c24b) // fixed_comms[9].x_lo
            mstore(add(payload, 0x0a00), 0x000000000000000000000000000000000cddd5fb957261e2fbfd434493358c2f) // fixed_comms[9].y_hi
            mstore(add(payload, 0x0a20), 0xbd106010adb27ad97988dbc3f6dabb7eb6dfab8c17a20ae92a223bc711487e2d) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0a40), 0x00000000000000000000000000000000013f97e87b23c33233c446e196268e8b) // fixed_comms[10].x_hi
            mstore(add(payload, 0x0a60), 0x21c5ff44fe1f2c1c9e0b3bf27b835a183ad84faa72b2d4759fea141a6f654447) // fixed_comms[10].x_lo
            mstore(add(payload, 0x0a80), 0x00000000000000000000000000000000078f2ddaa17a62e8c1df9df5502591fb) // fixed_comms[10].y_hi
            mstore(add(payload, 0x0aa0), 0x0f3ce205de040c546d3689dfe337eb8a9ea75ea68b50813fc2ec72adb5a861bd) // fixed_comms[10].y_lo
            // Fixed-column commitment 11, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ac0), 0x00000000000000000000000000000000169882b27c7f2e0f61abefd3158c18d2) // fixed_comms[11].x_hi
            mstore(add(payload, 0x0ae0), 0x23754c62ea614b817b608c2e2fde51bb4bea7a80f59b20acd8f6071094cc0bb2) // fixed_comms[11].x_lo
            mstore(add(payload, 0x0b00), 0x00000000000000000000000000000000063d728795df1153f4e25139f5dc84ee) // fixed_comms[11].y_hi
            mstore(add(payload, 0x0b20), 0xfbcc051cb59c892273862cdd390b61c40ddbff77af9e5dd9bf2b141ba3766485) // fixed_comms[11].y_lo
            // Fixed-column commitment 12, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0b40), 0x0000000000000000000000000000000012f50c7c02e5a4403c0370f9b48c22d4) // fixed_comms[12].x_hi
            mstore(add(payload, 0x0b60), 0xbd78bafa192d4708ff7967e12264aa086a3c759b44e9040b47265cc892514fbb) // fixed_comms[12].x_lo
            mstore(add(payload, 0x0b80), 0x0000000000000000000000000000000001274cd764eff2968c2d2100ce8956ea) // fixed_comms[12].y_hi
            mstore(add(payload, 0x0ba0), 0xb003de5650ca315b5596a827b62e5e134fca32ffc7ef979c3553f48adf99cdf3) // fixed_comms[12].y_lo
            // Fixed-column commitment 13, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0bc0), 0x000000000000000000000000000000000aa6d318b97c4c4dd80c42eb76731824) // fixed_comms[13].x_hi
            mstore(add(payload, 0x0be0), 0x4a22b4145d0f2c3b3a58a1b27b374608b5bd563f2197c42cbe02dc1472375383) // fixed_comms[13].x_lo
            mstore(add(payload, 0x0c00), 0x0000000000000000000000000000000017661f63a22cc309d34b528850444591) // fixed_comms[13].y_hi
            mstore(add(payload, 0x0c20), 0x2bb7414f7acce45cd2cd12d36a3cbbd150ec703757941c30bb0f7dd14a06323e) // fixed_comms[13].y_lo
            // Fixed-column commitment 14, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0c40), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].x_hi
            mstore(add(payload, 0x0c60), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].x_lo
            mstore(add(payload, 0x0c80), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].y_hi
            mstore(add(payload, 0x0ca0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].y_lo
            // Fixed-column commitment 15, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0cc0), 0x000000000000000000000000000000000fafb8377296e77dcb162143d12ed254) // fixed_comms[15].x_hi
            mstore(add(payload, 0x0ce0), 0x55b2ff31a6507bd2b62bd4784362586b7b161f01cc2fcd65829ad22d97777217) // fixed_comms[15].x_lo
            mstore(add(payload, 0x0d00), 0x000000000000000000000000000000000ee84ed3b77f877cfc9d5d0c5e814ef0) // fixed_comms[15].y_hi
            mstore(add(payload, 0x0d20), 0xc4d567c76a8c73b0f1f5390eec903b696d6b3fc9df215607031661f7bc9e5057) // fixed_comms[15].y_lo
            // Fixed-column commitment 16, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0d40), 0x000000000000000000000000000000000c0ee9910ee660f6ad061b0abfed36ba) // fixed_comms[16].x_hi
            mstore(add(payload, 0x0d60), 0xcced5a7d2106f2fd17f41033408acd831bb333074793d46f80af993835c63e57) // fixed_comms[16].x_lo
            mstore(add(payload, 0x0d80), 0x000000000000000000000000000000000e70e623692e70a4c5a170c765844c7f) // fixed_comms[16].y_hi
            mstore(add(payload, 0x0da0), 0x713b165b4923bd3fe57af3e4ed96d122a9a01ced078a6a2145ffb8bb0b0582f2) // fixed_comms[16].y_lo
            // Fixed-column commitment 17, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0dc0), 0x0000000000000000000000000000000014aeaa79d258b9cd1deafc8bba4f0c8b) // fixed_comms[17].x_hi
            mstore(add(payload, 0x0de0), 0xb2d5c86acc0523d37d7666fc45a1cfb4856dac2f6aa10ac6b7656193e63be931) // fixed_comms[17].x_lo
            mstore(add(payload, 0x0e00), 0x00000000000000000000000000000000026ded2e8a30d5a3521857aefe3983d6) // fixed_comms[17].y_hi
            mstore(add(payload, 0x0e20), 0x4a9ceaafed6c97e895ddf6243e3f3df503e67b3b8f288edf10073241595b151c) // fixed_comms[17].y_lo
            // Fixed-column commitment 18, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0e40), 0x00000000000000000000000000000000070993650599693f500f4538e8e030a4) // fixed_comms[18].x_hi
            mstore(add(payload, 0x0e60), 0x82a4fd0817821f3ba310906115de3e62564ec0c67cc792f21323fb9070ff5d45) // fixed_comms[18].x_lo
            mstore(add(payload, 0x0e80), 0x0000000000000000000000000000000006e9337d9f0fca1b7c71053a8b9b31b7) // fixed_comms[18].y_hi
            mstore(add(payload, 0x0ea0), 0x58a44bc49ae46d12e9ea13e573b50532d7549c9fa2853637b9580e2275d3aefe) // fixed_comms[18].y_lo
            // Fixed-column commitment 19, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ec0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[19].x_hi
            mstore(add(payload, 0x0ee0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[19].x_lo
            mstore(add(payload, 0x0f00), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[19].y_hi
            mstore(add(payload, 0x0f20), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[19].y_lo
            // Fixed-column commitment 20, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0f40), 0x000000000000000000000000000000000608fe5f61a9421b768487918258158c) // fixed_comms[20].x_hi
            mstore(add(payload, 0x0f60), 0x9c44caa64236114274813d059dab244c421acbc197809ca6701d28ae76cacb3d) // fixed_comms[20].x_lo
            mstore(add(payload, 0x0f80), 0x00000000000000000000000000000000011a749c35fe26207211e744332065f1) // fixed_comms[20].y_hi
            mstore(add(payload, 0x0fa0), 0x1344086505d3b8189d2ef0e22a1175dcaeaf301d467280617a0acb7cb96f144c) // fixed_comms[20].y_lo
            // Fixed-column commitment 21, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0fc0), 0x0000000000000000000000000000000004633d99145097d8722d1d88cab4d819) // fixed_comms[21].x_hi
            mstore(add(payload, 0x0fe0), 0x2999af3ef2a4e720a904f65eaa93fb5b1d9e3023170b35f0a90864c1e266e99e) // fixed_comms[21].x_lo
            mstore(add(payload, 0x1000), 0x000000000000000000000000000000000994570721630adf7f9d9fdd9e323bf3) // fixed_comms[21].y_hi
            mstore(add(payload, 0x1020), 0x4268ca9048ce8b026f1335d1811aea1fd26234cbcaa608a666967426fe309a22) // fixed_comms[21].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1040), 0x00000000000000000000000000000000124bb6524282ef7daa5fb2a6c694b589) // permutation_comms[0].x_hi
            mstore(add(payload, 0x1060), 0x057617037c2baa78723fb3b69e33aebc0546ad2672263c3e3f16eba164918a0c) // permutation_comms[0].x_lo
            mstore(add(payload, 0x1080), 0x00000000000000000000000000000000020509e841d87fd257cc233d302e0b25) // permutation_comms[0].y_hi
            mstore(add(payload, 0x10a0), 0x84cf1ae7c670506275144104d2706fcd6f7bca80c011d971ebf43be433ef8984) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x10c0), 0x000000000000000000000000000000000d9044e0c81d14c08c814b4867e287e0) // permutation_comms[1].x_hi
            mstore(add(payload, 0x10e0), 0x2c253b35c92830dd228292fb89dbb45996d5d40d7053fb1dd36fed2dd2ab8cd3) // permutation_comms[1].x_lo
            mstore(add(payload, 0x1100), 0x000000000000000000000000000000000088a4ada5a0364b2e212ff9e67e4f55) // permutation_comms[1].y_hi
            mstore(add(payload, 0x1120), 0x24516175639d85700aa9dec118077d03bed30e3ce647d6f50e8a1c1338587bdf) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1140), 0x00000000000000000000000000000000152bf113d6a84d23ee8bbfc6ba3de6ef) // permutation_comms[2].x_hi
            mstore(add(payload, 0x1160), 0xaccd7330652ab00baf22d1f17cb55dce298598827a76e335f6213b35fedfe08a) // permutation_comms[2].x_lo
            mstore(add(payload, 0x1180), 0x0000000000000000000000000000000017400e101a38e2de0a86acae48b06dbf) // permutation_comms[2].y_hi
            mstore(add(payload, 0x11a0), 0x8fea3ac86c88b0681f12b5e9e543419f1fdbf51e571e7791b09695a683b913a6) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x11c0), 0x00000000000000000000000000000000066866d358d9b22123334a587637709f) // permutation_comms[3].x_hi
            mstore(add(payload, 0x11e0), 0x18c1d89e2d2dd820017dc2d00b948a5ccc179375de490927e7b45a2078d22492) // permutation_comms[3].x_lo
            mstore(add(payload, 0x1200), 0x000000000000000000000000000000000630ba032291b583c885b551590a2736) // permutation_comms[3].y_hi
            mstore(add(payload, 0x1220), 0x6e3ec9f35acf422529e120aec2dfbba16dc3d8dce2510a6782efdf6acc5a1e92) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1240), 0x000000000000000000000000000000000f1bfb33a5179caba8808a6a6b58eccf) // permutation_comms[4].x_hi
            mstore(add(payload, 0x1260), 0x9f833280bbde2c7c6e9f6a4fa2bd9906cfa54b4389b6fba41750968d4e5e66c1) // permutation_comms[4].x_lo
            mstore(add(payload, 0x1280), 0x000000000000000000000000000000000b3b1a4329c0cf28d433b7b035221acf) // permutation_comms[4].y_hi
            mstore(add(payload, 0x12a0), 0x77659383ec1b8d5c87d634dd4d5065173763aaca7358840edce659cd8569fc0f) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x12c0), 0x000000000000000000000000000000001966b5a2669004ca5c89427306aba320) // permutation_comms[5].x_hi
            mstore(add(payload, 0x12e0), 0xa63fe1228fe41743335606bc2e6797977f9b2b391254983b8494bcb58964e656) // permutation_comms[5].x_lo
            mstore(add(payload, 0x1300), 0x000000000000000000000000000000000d6267b607190db9ede19dfa24ac18f0) // permutation_comms[5].y_hi
            mstore(add(payload, 0x1320), 0xb7f6d8d485d1c19dca42f7aaf4fa1de3e64725781908a3660edfa5ffad738d87) // permutation_comms[5].y_lo
            // Permutation commitment 6, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1340), 0x00000000000000000000000000000000124eda5fd162904f0dcccbd27758b3a4) // permutation_comms[6].x_hi
            mstore(add(payload, 0x1360), 0x44665d36c1ca8b89be7b001dfcee9580128f658dd8698847db0776894f671ba5) // permutation_comms[6].x_lo
            mstore(add(payload, 0x1380), 0x0000000000000000000000000000000006b996c259c4f9a16537008883be9a3f) // permutation_comms[6].y_hi
            mstore(add(payload, 0x13a0), 0x1c751bfd1d83b6757cc6b39cefb188e8e6d86de8f73620d5e4a61ec07ec06d4d) // permutation_comms[6].y_lo
            // Permutation commitment 7, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x13c0), 0x00000000000000000000000000000000031af063f7b995553a2072d171fb84b5) // permutation_comms[7].x_hi
            mstore(add(payload, 0x13e0), 0xb92b6edbb3de5a23b39d309dcff2824763ff5e2235eea762bc74a594c1597052) // permutation_comms[7].x_lo
            mstore(add(payload, 0x1400), 0x0000000000000000000000000000000011a49cf2165b1ac77d48927c03daedbd) // permutation_comms[7].y_hi
            mstore(add(payload, 0x1420), 0xd6efb17cbe05e3da75904d78782f1d165d7914bfa34a6bfaa7f2c3a30f0ea50c) // permutation_comms[7].y_lo
            // Permutation commitment 8, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1440), 0x0000000000000000000000000000000000bd45803eb70d75004060e679196377) // permutation_comms[8].x_hi
            mstore(add(payload, 0x1460), 0x20b29bf7e4bf5b6dea4e0273b3f79033d150c19f18412a4c1ab0ca63f7ea87ec) // permutation_comms[8].x_lo
            mstore(add(payload, 0x1480), 0x00000000000000000000000000000000078fd02c314ac8d1657eddd8b441b18e) // permutation_comms[8].y_hi
            mstore(add(payload, 0x14a0), 0x917f54fe5a42778dad01ef227a7393167050ee25c0305e6581ee8c84e74bf5ee) // permutation_comms[8].y_lo
            // Permutation commitment 9, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x14c0), 0x00000000000000000000000000000000133dc4146faf8af84150887b52de21fd) // permutation_comms[9].x_hi
            mstore(add(payload, 0x14e0), 0x8464331f0ba7dfbde6d0ec361e0b3613cc4cc3d2f9477ddb83c6c30895529f4b) // permutation_comms[9].x_lo
            mstore(add(payload, 0x1500), 0x00000000000000000000000000000000158ab8b905f3173d7c2d83f41b1698ae) // permutation_comms[9].y_hi
            mstore(add(payload, 0x1520), 0x872094181eb52c19ecf8edf7ab43ff82b6eca54c671ddb0cdcdb08d739b670e5) // permutation_comms[9].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x1541)
        }
    }
}