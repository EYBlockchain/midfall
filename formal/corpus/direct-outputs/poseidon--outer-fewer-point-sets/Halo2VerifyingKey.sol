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
            mstore(add(payload, 0x0000), 0x3e5bdd926c70c3ff442e60d11c7078accdb9a37dc6ba50b3cb0b37d344d1b780) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000001) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000006) // k
            mstore(add(payload, 0x0060), 0x721df0b5dcf70753126cf0a7e97b50a53e6ead72f3fe628f03ffffff04000001) // n_inv
            mstore(add(payload, 0x0080), 0x45af6345ec055e4d14a1e27164d8fdbd2d967f4be2f951558140d032f0a9ee53) // omega
            mstore(add(payload, 0x00a0), 0x640d097461a2eeaf4e84b3cd7dc75b61db872ef3dce28e788d28c143168bba2c) // omega_inv
            mstore(add(payload, 0x00c0), 0x68f0ba2461933c32412d801131c542d24eb73f5d9958580573ea3fa3e6fe310f) // omega_inv_to_l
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
            mstore(add(payload, 0x0400), 0x1b8114c381b922fd5d6d241210e2d8a68ad5744053ba9e776118de4107b51ace) // QC_0 = 0x1b8114c381b922fd5d6d241210e2d8a68ad5744053ba9e776118de4107b51ace
            mstore(add(payload, 0x0420), 0x3df32e4cc4cb2ed20e5d21899cf5331775990ccaec4c09b4e3717213fcc0d763) // QC_1 = 0x3df32e4cc4cb2ed20e5d21899cf5331775990ccaec4c09b4e3717213fcc0d763
            mstore(add(payload, 0x0440), 0x3f05c4df7a6664dabe258779bf548eb4007f33601591080b3ecd34aea0e1edc1) // QC_2 = 0x3f05c4df7a6664dabe258779bf548eb4007f33601591080b3ecd34aea0e1edc1
            mstore(add(payload, 0x0460), 0x404d21073985d14e432a4ad76d3fae06ca74314b950fe7b1d7f501cd31a8b374) // QC_3 = 0x404d21073985d14e432a4ad76d3fae06ca74314b950fe7b1d7f501cd31a8b374
            mstore(add(payload, 0x0480), 0x0b2cc8704264c6bd81bc620e9e524d4b73e9b2317679422ff7fa1603955649f1) // QC_4 = 0xb2cc8704264c6bd81bc620e9e524d4b73e9b2317679422ff7fa1603955649f1
            mstore(add(payload, 0x04a0), 0x0fdf664da55059fa5a9388c641035d496d0bb519834348b4e2a8fc8c637f1a1f) // QC_5 = 0xfdf664da55059fa5a9388c641035d496d0bb519834348b4e2a8fc8c637f1a1f
            mstore(add(payload, 0x04c0), 0x5e1d3dbecda6214343e24a47f45c5d033197ad01b65a730af95dc57e90c49140) // QC_6 = 0x5e1d3dbecda6214343e24a47f45c5d033197ad01b65a730af95dc57e90c49140
            mstore(add(payload, 0x04e0), 0x6bd72f9cfc53af9d931896e77ea5c61244cb6d5fae8954f37dc7b9002f5aa78a) // QC_7 = 0x6bd72f9cfc53af9d931896e77ea5c61244cb6d5fae8954f37dc7b9002f5aa78a
            mstore(add(payload, 0x0500), 0x4997c5aa3a5fa07bcaf880a9054bef831effbd9cd58e46d9bb4fb88ef99de0db) // QC_8 = 0x4997c5aa3a5fa07bcaf880a9054bef831effbd9cd58e46d9bb4fb88ef99de0db
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0520), 0x00000000000000000000000000000000120cca6567a33af711bc781cc9b1c0f9) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0540), 0x68e3519d155bfae5ac48d5a1f1148cdf43b52e4c54ef9f78bda9793d5220e03a) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0560), 0x00000000000000000000000000000000002dc383a5e8577b64df41fb09fb304b) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0580), 0xb2f2a8493fc87719ca01ee09862419286769b1d9d6e99068776aeab6b25679a1) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05a0), 0x0000000000000000000000000000000002f6c5aa933b480b0e8b1e5bd06d61f4) // fixed_comms[1].x_hi
            mstore(add(payload, 0x05c0), 0x4d5821ce2cfaaf858e42dd2c4dc7bc4aea4d19c5c4e99752f4d7436bc948cb05) // fixed_comms[1].x_lo
            mstore(add(payload, 0x05e0), 0x0000000000000000000000000000000011bb91ce84e32be476d6c34c1559f6fc) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0600), 0xb9fc6619b69ba1b43629e85ff20e4754d36513fcc031dc24468f6a4f39c8b2ae) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0620), 0x000000000000000000000000000000000b64f73e813c2f633f591c1962873d29) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0640), 0xfebe017f3122b37bef2504c6e6e5779d434fc50d1879794b034529589d88176d) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0660), 0x00000000000000000000000000000000188d39bbdc9cd11dcb91a225bc521543) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0680), 0x44e7a5d4e440ede46bafc6a2171bb9bcc506fe1c20eb7cffe0d9571c39eca704) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000000008a580dc8f3f6f89c57168e5a67d0336) // fixed_comms[3].x_hi
            mstore(add(payload, 0x06c0), 0x65ac9deed9653b6868d2a29cfaf41782b7b2fa92addf4908835a04c5223a3c3c) // fixed_comms[3].x_lo
            mstore(add(payload, 0x06e0), 0x00000000000000000000000000000000026ee796c7cf17e20fcd6944681ef8b9) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0700), 0x64c6389bb0f161de1bcb56bf436c8f21c49c8c103b45cbdefecde94258cabc24) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0720), 0x000000000000000000000000000000000c58680b90f51526c0cf6fe44472edf8) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0740), 0xdf85dc2336c43d2d87f129a375098582fba4b5fd00fbcc80855ef0c38679753f) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0760), 0x000000000000000000000000000000000ba55b5629c6bf7d3a764bb75f212a6f) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0780), 0x040f70f2c5a5d1708c03eab6e0b36bf4cc58d0a4d57c1d7ebfeaadc6e29070c1) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07a0), 0x00000000000000000000000000000000041f80dd6a6dd4147062076e507d9c55) // fixed_comms[5].x_hi
            mstore(add(payload, 0x07c0), 0x401cf6e18e310fbc71d13c7d5bf422bb1dcf7e89704fb999688a92e30bdfde04) // fixed_comms[5].x_lo
            mstore(add(payload, 0x07e0), 0x00000000000000000000000000000000014be9af2d8abd0ee3d3ec89d44c7901) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0800), 0x6dfd22e5130f13e0e3738087aecf9c293804224573ef417c32b9e250b2e24c34) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0820), 0x000000000000000000000000000000000dbb3c847c8179e558ef34ee2dba7123) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0840), 0x94b406223d20aede1f22746025ed1b27517a48b1bdf1e4ce702a91d0758815d1) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0860), 0x000000000000000000000000000000000c246070f189f4ad16b9d3392b922c4f) // fixed_comms[6].y_hi
            mstore(add(payload, 0x0880), 0x6cda740e2798a44fc1f7937a70a940043acdf861ec5efcd49738b65060de1a34) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08a0), 0x0000000000000000000000000000000008e9545f121a38a63a32735d1aed392e) // fixed_comms[7].x_hi
            mstore(add(payload, 0x08c0), 0x25f2a70aea117d23934b77fc75cff91ba9ce1fb74c8219d3f5ace3a47f9f974f) // fixed_comms[7].x_lo
            mstore(add(payload, 0x08e0), 0x00000000000000000000000000000000191247eba171143356cb5ba2a69ee8e0) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0900), 0xc9d87c5982dc9e591e4814cd3f8d84e8b7b06c55717e907fa72c9448fefd4f68) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0920), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[8].x_hi
            mstore(add(payload, 0x0940), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[8].x_lo
            mstore(add(payload, 0x0960), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[8].y_hi
            mstore(add(payload, 0x0980), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x09a0), 0x00000000000000000000000000000000187b0f376a4725fcce502378ba7bc5f9) // fixed_comms[9].x_hi
            mstore(add(payload, 0x09c0), 0xc4e8bc4f2d11c54ecbf2461ff963b6eb98b4c0c31a98c15d6d47624f79ec93fb) // fixed_comms[9].x_lo
            mstore(add(payload, 0x09e0), 0x0000000000000000000000000000000010c2281b5b75a07b8df016b11f64f084) // fixed_comms[9].y_hi
            mstore(add(payload, 0x0a00), 0x21d97fece052fe11d84e175d65fbba40d9bca016469ca8a598905ba08285f165) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0a20), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[10].x_hi
            mstore(add(payload, 0x0a40), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[10].x_lo
            mstore(add(payload, 0x0a60), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[10].y_hi
            mstore(add(payload, 0x0a80), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[10].y_lo
            // Fixed-column commitment 11, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0aa0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[11].x_hi
            mstore(add(payload, 0x0ac0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[11].x_lo
            mstore(add(payload, 0x0ae0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[11].y_hi
            mstore(add(payload, 0x0b00), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[11].y_lo
            // Fixed-column commitment 12, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0b20), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[12].x_hi
            mstore(add(payload, 0x0b40), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[12].x_lo
            mstore(add(payload, 0x0b60), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[12].y_hi
            mstore(add(payload, 0x0b80), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[12].y_lo
            // Fixed-column commitment 13, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ba0), 0x000000000000000000000000000000000150dd51d8166e8d4975042c7bb7dc44) // fixed_comms[13].x_hi
            mstore(add(payload, 0x0bc0), 0x1754a153ccbf0722d61ce497b906503745404ac3fc022f7af9dc69ac6a3575ec) // fixed_comms[13].x_lo
            mstore(add(payload, 0x0be0), 0x000000000000000000000000000000000bc866e1490767bc5b4528c2a6fa5ed0) // fixed_comms[13].y_hi
            mstore(add(payload, 0x0c00), 0xe177ccaef2a9159008f3a7f3e62462ae23fdc898675b085b7538789ffa7d4d0a) // fixed_comms[13].y_lo
            // Fixed-column commitment 14, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0c20), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].x_hi
            mstore(add(payload, 0x0c40), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].x_lo
            mstore(add(payload, 0x0c60), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].y_hi
            mstore(add(payload, 0x0c80), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].y_lo
            // Fixed-column commitment 15, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ca0), 0x0000000000000000000000000000000010c108675e9bed5d8726e5fcf48fe0ac) // fixed_comms[15].x_hi
            mstore(add(payload, 0x0cc0), 0x356be9df8b266324dcd8a8b4ee2618df45d180537fdc21ad5265999e69d22aa0) // fixed_comms[15].x_lo
            mstore(add(payload, 0x0ce0), 0x0000000000000000000000000000000008785061b06d7e068d4a895da9596909) // fixed_comms[15].y_hi
            mstore(add(payload, 0x0d00), 0xcf3fecd90f8a8e8019ee07f1fa409bacc80271917b05a8ae53d7370ac2777476) // fixed_comms[15].y_lo
            // Fixed-column commitment 16, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0d20), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[16].x_hi
            mstore(add(payload, 0x0d40), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[16].x_lo
            mstore(add(payload, 0x0d60), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[16].y_hi
            mstore(add(payload, 0x0d80), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[16].y_lo
            // Fixed-column commitment 17, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0da0), 0x00000000000000000000000000000000080536781f2e9920108cd01263ec09fb) // fixed_comms[17].x_hi
            mstore(add(payload, 0x0dc0), 0x870f2467ecd3b62f94ccd6525131454a9f3ee911d1c57792387c044d2dbc8db8) // fixed_comms[17].x_lo
            mstore(add(payload, 0x0de0), 0x000000000000000000000000000000000461e4d4161ede7772176df0661f2034) // fixed_comms[17].y_hi
            mstore(add(payload, 0x0e00), 0x05be190a3a827b412c5b258466ffbf5811984edd05296707c1dc2d842676933b) // fixed_comms[17].y_lo
            // Fixed-column commitment 18, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0e20), 0x00000000000000000000000000000000057c9b7948d6cd6d97dd7099f4d4e078) // fixed_comms[18].x_hi
            mstore(add(payload, 0x0e40), 0x814312a5b727b9abcdfb64ce1b0e02f9796fee197f027660df3622ef0d6f7dd1) // fixed_comms[18].x_lo
            mstore(add(payload, 0x0e60), 0x00000000000000000000000000000000022d8722b6b5d81c1ee05199fd083611) // fixed_comms[18].y_hi
            mstore(add(payload, 0x0e80), 0x0983cf6ff02409cddf7d042858e1e38f6d95813a9d98dea5e4afd6d5ba81937c) // fixed_comms[18].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ea0), 0x0000000000000000000000000000000017aa8c561e26ee1ecb12d284edd45474) // permutation_comms[0].x_hi
            mstore(add(payload, 0x0ec0), 0xb2eebb514d16b66f58b550340146d88e123994caef371df9d26b43dbfec7672a) // permutation_comms[0].x_lo
            mstore(add(payload, 0x0ee0), 0x000000000000000000000000000000000c086b611658ba45f94ae8b5fe996821) // permutation_comms[0].y_hi
            mstore(add(payload, 0x0f00), 0x70f988581e653b706a7158533ee127eb3bc6a061ddae9abc36fd0a1caed4d090) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0f20), 0x0000000000000000000000000000000007ba6df7767efe6e317ce6c0caff1207) // permutation_comms[1].x_hi
            mstore(add(payload, 0x0f40), 0x53aaebd101ce2ac61bf87b59512c5304de50e7081accb7a48ce72a8181098859) // permutation_comms[1].x_lo
            mstore(add(payload, 0x0f60), 0x000000000000000000000000000000000aa97f1ff63007cad120ed8e0c429f92) // permutation_comms[1].y_hi
            mstore(add(payload, 0x0f80), 0xb52a08b636f9d2cb45ef68fdb807c722d84d08f949b4ebc196827e482f04ffab) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0fa0), 0x00000000000000000000000000000000094a1e7f037b58f8ad06fe2c74e7739d) // permutation_comms[2].x_hi
            mstore(add(payload, 0x0fc0), 0xf8179f59e775aa945d084ceaf0b458c5fe9ff2dadaef40fc42034d4076b399e0) // permutation_comms[2].x_lo
            mstore(add(payload, 0x0fe0), 0x0000000000000000000000000000000003cd5c54958eaaf76eb867a739460b37) // permutation_comms[2].y_hi
            mstore(add(payload, 0x1000), 0x4476264a61434eb598fce9fed31a6fda2f1f656569962235a7650e23855b671a) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1020), 0x0000000000000000000000000000000016b9ffdff8b45b7bdb6cb00e363ad768) // permutation_comms[3].x_hi
            mstore(add(payload, 0x1040), 0xb7a42d1f1ecc9763cc25bacf9d5c7c12cc26e1ec398845b7ee66e7fca64c5915) // permutation_comms[3].x_lo
            mstore(add(payload, 0x1060), 0x000000000000000000000000000000000a98ed35bead43567520c9eb753ca82c) // permutation_comms[3].y_hi
            mstore(add(payload, 0x1080), 0xc886178fcb46effab1d6447c68d97257a44d135cb902540b553e6b6bdb94e0cb) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x10a0), 0x000000000000000000000000000000000dd75943b228fb75e92eed847d9cc8b3) // permutation_comms[4].x_hi
            mstore(add(payload, 0x10c0), 0x82798fb946eeacac21043ac5104d704f1b38a7978f05bc7aa5cca10ada534f69) // permutation_comms[4].x_lo
            mstore(add(payload, 0x10e0), 0x000000000000000000000000000000000c237cf813c0191cd3a01cb99492c1d6) // permutation_comms[4].y_hi
            mstore(add(payload, 0x1100), 0x86e1bcd1391c67961f0f0651aa21e792be5f7deb646a37371b0625a2e7f7c0b0) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1120), 0x00000000000000000000000000000000027307c194a502759a38d86d92b7fd77) // permutation_comms[5].x_hi
            mstore(add(payload, 0x1140), 0x0dc04ba5f33b87b8577a515c03a2268c57cde6634eecd908191e079eddd179cb) // permutation_comms[5].x_lo
            mstore(add(payload, 0x1160), 0x00000000000000000000000000000000101101ed7ebf3e7a07fd67134ac9ee87) // permutation_comms[5].y_hi
            mstore(add(payload, 0x1180), 0x5590f71fdb8d889321b9cb449e4b2d1ce0435986a3ab199a563f974173b6dd92) // permutation_comms[5].y_lo
            // Permutation commitment 6, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x11a0), 0x00000000000000000000000000000000124eda5fd162904f0dcccbd27758b3a4) // permutation_comms[6].x_hi
            mstore(add(payload, 0x11c0), 0x44665d36c1ca8b89be7b001dfcee9580128f658dd8698847db0776894f671ba5) // permutation_comms[6].x_lo
            mstore(add(payload, 0x11e0), 0x0000000000000000000000000000000006b996c259c4f9a16537008883be9a3f) // permutation_comms[6].y_hi
            mstore(add(payload, 0x1200), 0x1c751bfd1d83b6757cc6b39cefb188e8e6d86de8f73620d5e4a61ec07ec06d4d) // permutation_comms[6].y_lo
            // Permutation commitment 7, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1220), 0x000000000000000000000000000000000e6f1393baea8e806d7874ca0591e269) // permutation_comms[7].x_hi
            mstore(add(payload, 0x1240), 0xc998540a5bf7bedfabc249bc759cfa9d3564411566711e9cab1c5bdabec2f795) // permutation_comms[7].x_lo
            mstore(add(payload, 0x1260), 0x0000000000000000000000000000000018006725d09ea63245dd8c255618e2f7) // permutation_comms[7].y_hi
            mstore(add(payload, 0x1280), 0xadeebf2b42fcefb3568e787236efa45e89c2ff5930b490d42ff69df8c04eb52f) // permutation_comms[7].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x12a1)
        }
    }
}