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
            mstore(add(payload, 0x0000), 0x01a6f5e88ff12ab66d42da3169d827151e88ed4d0de3e3de41d250d2575d52b0) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000002) // num_instances
            mstore(add(payload, 0x0040), 0x000000000000000000000000000000000000000000000000000000000000000e) // k
            mstore(add(payload, 0x0060), 0x73ebd79c8c50d6d23e190b20a981b17df3a8550c6ff25c059003ffff00040001) // n_inv
            mstore(add(payload, 0x0080), 0x56624634b500a166dc86b01c0d477fa6ae4622f6a9152435034d2ff22a5ad9e1) // omega
            mstore(add(payload, 0x00a0), 0x281f74790b85a216fd013df1f683bf99a14c38253fdb838cd7a1f5bc8f529599) // omega_inv
            mstore(add(payload, 0x00c0), 0x3a6c33e8efd8b95da2d86db8afc95d4e0dd40664f85a9b4135eed31c51e22084) // omega_inv_to_l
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
            mstore(add(payload, 0x0520), 0x0000000000000000000000000000000009da2584fdb534c76abc26a76d2728ec) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0540), 0x397259e1289a8ff2e4ccf7156672c1c1a37bbce0372a0ffb02a059a3a3f35488) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0560), 0x00000000000000000000000000000000182e628900b54e7e20df7fed7d76e5e8) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0580), 0x5433d81151a776cd02c92b1627d52c1d201827b94c6bd53e8a45b34eef97d913) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05a0), 0x0000000000000000000000000000000013aae1040f95ba3240940b9796376b10) // fixed_comms[1].x_hi
            mstore(add(payload, 0x05c0), 0x49b99a9732d658f897c07899527051369ed947793787a47946ea39e14d2e4a62) // fixed_comms[1].x_lo
            mstore(add(payload, 0x05e0), 0x00000000000000000000000000000000128516ff110e41d23fa7e9f0f931128f) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0600), 0x19625dac09b3927082d517f9e365d3b9559cb0c42b35358471dc8c1ea81d40de) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0620), 0x000000000000000000000000000000000694a776227c26975c02a453a227f5a5) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0640), 0x71871277e5f1866b3d290d17aaa1ad4adcc87b13f937d554aa35d3ff366cb324) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0660), 0x00000000000000000000000000000000092f3ad0400cf98942612d7ff8a317b4) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0680), 0x8ccd1b022751bfdf7fff66cc5bae52bbd3b1ff4a5feba36566e4f80b13042699) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000000013cb2dc2797e8fa7edfaf5d1899013b5) // fixed_comms[3].x_hi
            mstore(add(payload, 0x06c0), 0x7cc30a77d6cf435dbf505a56bc3542783959f7d48fc9d9b6469bf6b5bdeb73b8) // fixed_comms[3].x_lo
            mstore(add(payload, 0x06e0), 0x000000000000000000000000000000000df3a32e7af7d9365cbaa06ae699ad05) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0700), 0x58ed3dd833eb0de6c7a29e92a6ec9827c2f3abcc178407c66e7fe28ce6169a3c) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0720), 0x00000000000000000000000000000000046d5d1c8dd72fa327b1ff3910dc33ec) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0740), 0x3e975c48d271336e113dbdbc985349ccb4353b2811589cf04b00ad4aa56e48e8) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0760), 0x000000000000000000000000000000000a49a38d8c5d8eb008257144e51eb795) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0780), 0xc0c1c88c9baeed55e6be0919e262feaf422026873e75c35350d12827faaf8bb2) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07a0), 0x00000000000000000000000000000000158233c43f53cb4e822b9b78cfaa75f5) // fixed_comms[5].x_hi
            mstore(add(payload, 0x07c0), 0x374332e5306cd686d2ccc5c3bbd8597d898c5b8900c85afa5a3b02564b258654) // fixed_comms[5].x_lo
            mstore(add(payload, 0x07e0), 0x000000000000000000000000000000000e4640cf54b8ccf674347e73da445c08) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0800), 0xbfa2078ce4ca8fa33505efbd93c80205b3cc217ba85cae6270e63c9ac6b816ed) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0820), 0x000000000000000000000000000000000f2a1672accead63e8b5e821e1eff0b5) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0840), 0xe8558f786e393591ce78e026368c00ec3fdb40cd647675cc3207a80b9f6ad127) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0860), 0x0000000000000000000000000000000014ef4b651b9aefbfd56d759eb20b5a35) // fixed_comms[6].y_hi
            mstore(add(payload, 0x0880), 0x95852a8bf17f19f3bd6a9ba33fe655d294d0938abd6a3109572426cc87b9c16a) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08a0), 0x00000000000000000000000000000000038b12749f138f92ad9629035eead947) // fixed_comms[7].x_hi
            mstore(add(payload, 0x08c0), 0x4795cfa98b2d34c52fbcb553668869bfd2275103b72f29ffeb17ac4daae52ec9) // fixed_comms[7].x_lo
            mstore(add(payload, 0x08e0), 0x000000000000000000000000000000000857542164431c4443d78205e42ba59e) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0900), 0xeae7860bf66315926e84bd55509f7da80a8e6c01d1228a9d9c7a05814364d51a) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0920), 0x00000000000000000000000000000000062f289e17935bf545521287687a03d4) // fixed_comms[8].x_hi
            mstore(add(payload, 0x0940), 0x1c545eb6182b7abe804528b00667c2174bc1f1c8f0ed3b25934d81202eafb3fc) // fixed_comms[8].x_lo
            mstore(add(payload, 0x0960), 0x0000000000000000000000000000000006753be271be7a014a069e8d40e87e6b) // fixed_comms[8].y_hi
            mstore(add(payload, 0x0980), 0xc16f4cabbe88a4e43a272f929699ad30745958304bbd1e3b9fa271614b2d673a) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x09a0), 0x0000000000000000000000000000000004f6e496897982b64034f329e80f35a2) // fixed_comms[9].x_hi
            mstore(add(payload, 0x09c0), 0xc682c6b6692beff942aa645f988b9058589f529fd003e4e534172a8737f59203) // fixed_comms[9].x_lo
            mstore(add(payload, 0x09e0), 0x0000000000000000000000000000000014ece1821035396983e8d42e9b334738) // fixed_comms[9].y_hi
            mstore(add(payload, 0x0a00), 0x802da79180059d72a00166fc72b704d3a708f1c62161f2f1416e225dca855984) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0a20), 0x00000000000000000000000000000000064d86c03774297b039bfc276a3317d9) // fixed_comms[10].x_hi
            mstore(add(payload, 0x0a40), 0x79cf833f4bd46810b4d5cb5bb0251d689b7b4b73475e5250edec5bd0d4c88998) // fixed_comms[10].x_lo
            mstore(add(payload, 0x0a60), 0x000000000000000000000000000000000f995417cc623a515262fba3e7dd045c) // fixed_comms[10].y_hi
            mstore(add(payload, 0x0a80), 0xcfde3c82a41df49ff24a72e342a2bd9ebf0492f871f01d607e5ef07504504dca) // fixed_comms[10].y_lo
            // Fixed-column commitment 11, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0aa0), 0x000000000000000000000000000000001466a871f7f266fc45eb51c787475c48) // fixed_comms[11].x_hi
            mstore(add(payload, 0x0ac0), 0x8c70ec3647eba3b734f35f617e9bab8526cd57d5adc6cc7e103e60682f338f7e) // fixed_comms[11].x_lo
            mstore(add(payload, 0x0ae0), 0x000000000000000000000000000000001760aef5cee95d5276373dab27052a76) // fixed_comms[11].y_hi
            mstore(add(payload, 0x0b00), 0x150195b48646b86dacdc7151ef12a5e22ffad272e23f0acc9d741ed672f226cd) // fixed_comms[11].y_lo
            // Fixed-column commitment 12, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0b20), 0x00000000000000000000000000000000026604689f851abbb9ca688db1c5e974) // fixed_comms[12].x_hi
            mstore(add(payload, 0x0b40), 0x9a44a89845f2959eb0075f3ec0a14037d5ab7ba107e315ba408cf564c01d1019) // fixed_comms[12].x_lo
            mstore(add(payload, 0x0b60), 0x000000000000000000000000000000000a25722461f0ade474ff200f98b7b565) // fixed_comms[12].y_hi
            mstore(add(payload, 0x0b80), 0xb6e4e813d9487486a0e02c32816f8f72d0537e672b08ccbb74b4a5f54f65a2bb) // fixed_comms[12].y_lo
            // Fixed-column commitment 13, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ba0), 0x0000000000000000000000000000000012da42a559d91b9d5d7707f579c8376b) // fixed_comms[13].x_hi
            mstore(add(payload, 0x0bc0), 0x13b429940c8e3030ead7aed1da04e3d75039de005a47c0957eee92a6018f60bf) // fixed_comms[13].x_lo
            mstore(add(payload, 0x0be0), 0x000000000000000000000000000000000b989e6e1fe4585abde16a815eaa7f6a) // fixed_comms[13].y_hi
            mstore(add(payload, 0x0c00), 0x2297e3fa5a316c8e53778613c3ccce41c683fe17f685d728bb4cd07b716653eb) // fixed_comms[13].y_lo
            // Fixed-column commitment 14, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0c20), 0x0000000000000000000000000000000007bbc55c82789d8adaf385a7ed2d71b0) // fixed_comms[14].x_hi
            mstore(add(payload, 0x0c40), 0xf0f017896450fe071ab3a39a73f6d2cbbf3a7eb08a18e6219d165432c4e5b63b) // fixed_comms[14].x_lo
            mstore(add(payload, 0x0c60), 0x000000000000000000000000000000000263b35fd866ef82f812b081ef8c8c17) // fixed_comms[14].y_hi
            mstore(add(payload, 0x0c80), 0x43067ce34362f95ac5a07d436fce581eb1dedf9d41af95c0da9ee270c43497b9) // fixed_comms[14].y_lo
            // Fixed-column commitment 15, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ca0), 0x00000000000000000000000000000000027a771cfb0ae60adbb7029f22e2fcd5) // fixed_comms[15].x_hi
            mstore(add(payload, 0x0cc0), 0x100033d7cf45010eec401001ee3a1a9bd96aaa1941031e3a1372b4b345e74039) // fixed_comms[15].x_lo
            mstore(add(payload, 0x0ce0), 0x000000000000000000000000000000001497d15b3be65a4e9ea0014c4506d96c) // fixed_comms[15].y_hi
            mstore(add(payload, 0x0d00), 0xbea086421c413f66722fefa48ab058d3d51a9efc209f13430b832241d13708c5) // fixed_comms[15].y_lo
            // Fixed-column commitment 16, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0d20), 0x000000000000000000000000000000001671e9ab6a8a3ff359279d62a5f72e89) // fixed_comms[16].x_hi
            mstore(add(payload, 0x0d40), 0xd120f2df027f9a21ebd4c045217ccbef7d8c2397da9992f3de82815d441dca7f) // fixed_comms[16].x_lo
            mstore(add(payload, 0x0d60), 0x000000000000000000000000000000000cdafbcb91b76121fa656197309b4cc7) // fixed_comms[16].y_hi
            mstore(add(payload, 0x0d80), 0x01d83c7e0eb3be11b32e20f2e2e391ea0c51c834f8511474092bb49dcf56f221) // fixed_comms[16].y_lo
            // Fixed-column commitment 17, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0da0), 0x00000000000000000000000000000000034ac5013767e1eb8968b0ee06178864) // fixed_comms[17].x_hi
            mstore(add(payload, 0x0dc0), 0x01c565a04e4319050f8b9d8207746b6bfa4aef413b057a5ff025486d60ed1ede) // fixed_comms[17].x_lo
            mstore(add(payload, 0x0de0), 0x000000000000000000000000000000000a90f14f71833db421040e12a7b8db68) // fixed_comms[17].y_hi
            mstore(add(payload, 0x0e00), 0x3695c958435751caad0c83ba0e11bbab33c55787be57fb1d595923a11cac144d) // fixed_comms[17].y_lo
            // Fixed-column commitment 18, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0e20), 0x000000000000000000000000000000000a17e835552fbe928f4f044b664cde43) // fixed_comms[18].x_hi
            mstore(add(payload, 0x0e40), 0x223f34ddbdb001ae35dddb741ae68819a9d9d3918300c4ae69bc58b772648c4a) // fixed_comms[18].x_lo
            mstore(add(payload, 0x0e60), 0x000000000000000000000000000000000f3325d514ece391e8b1fab3313d644b) // fixed_comms[18].y_hi
            mstore(add(payload, 0x0e80), 0x10bd8245da0ef658a8dbdef610fa4da312b7d0948d03b8c68b30457b58cbede2) // fixed_comms[18].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ea0), 0x000000000000000000000000000000000847c5c12e5e4955bddc8255ec18427a) // permutation_comms[0].x_hi
            mstore(add(payload, 0x0ec0), 0x5f417d770dcc845ed217d42b5bd3c04f328b82695165a79ef2ea04131d49c5ce) // permutation_comms[0].x_lo
            mstore(add(payload, 0x0ee0), 0x0000000000000000000000000000000007cb6e5b08fdba0ef7a276e301627ad5) // permutation_comms[0].y_hi
            mstore(add(payload, 0x0f00), 0xa338aaa2078c96c5a995636a64451fa2c891dac5e52d818760604ea38d7b4f03) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0f20), 0x0000000000000000000000000000000007759d46f4bc99dbc2d94eab912cd4f6) // permutation_comms[1].x_hi
            mstore(add(payload, 0x0f40), 0x8a85a40918a54176a614e9aad73e69e4cb05e3de9abc4deb6be9c2e31a1bac41) // permutation_comms[1].x_lo
            mstore(add(payload, 0x0f60), 0x0000000000000000000000000000000004949bc687ab62f11da0130b657c4185) // permutation_comms[1].y_hi
            mstore(add(payload, 0x0f80), 0x353eaf1a8ec401418e7b90b48f08edd1c97c5be59d08469034badb22f7551d69) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0fa0), 0x00000000000000000000000000000000035d65333540561e4e657e6cef11b910) // permutation_comms[2].x_hi
            mstore(add(payload, 0x0fc0), 0x557a4122c6fec70eafa00e2e0a84199a02abd9ec2a86f4346f705b93052b7c62) // permutation_comms[2].x_lo
            mstore(add(payload, 0x0fe0), 0x0000000000000000000000000000000011b077cb5c64c54a362c50171c2c5b08) // permutation_comms[2].y_hi
            mstore(add(payload, 0x1000), 0xe9bbd30080bfc03b0f83c56f294935e8b659d3439eaccc4af7c733a706d17fe2) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1020), 0x00000000000000000000000000000000087114b64ecfba11525b824728d9c064) // permutation_comms[3].x_hi
            mstore(add(payload, 0x1040), 0xe3875b4be470774f996d08dedcc84be6a178ad296cacc4f4b9e4c7c2f9646f69) // permutation_comms[3].x_lo
            mstore(add(payload, 0x1060), 0x00000000000000000000000000000000171aeebec3c641018c5bc72fc9525f97) // permutation_comms[3].y_hi
            mstore(add(payload, 0x1080), 0x05971294ae9d3d7a38c57a764c064bdfb6403694542c06d3fbef851ed3d6bdb1) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x10a0), 0x00000000000000000000000000000000040f3ffae091647739b5623707d5b33a) // permutation_comms[4].x_hi
            mstore(add(payload, 0x10c0), 0xaafbaaf6a5d95c32ea8362d6ff16b3e2b0329b7c1091a5022899619a0d0b89fc) // permutation_comms[4].x_lo
            mstore(add(payload, 0x10e0), 0x0000000000000000000000000000000004f7687febc606320138f5a9b202548a) // permutation_comms[4].y_hi
            mstore(add(payload, 0x1100), 0xadadf9f97cdea56dbada620ca708703077a9dba2dd69a65d233cd88bbc53239e) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1120), 0x0000000000000000000000000000000002aa2a75037236547fe720525b1324d6) // permutation_comms[5].x_hi
            mstore(add(payload, 0x1140), 0x7af849c9501ba6d777582b7d4b46432f9d1521db4b5e8af0a85e234a7826b72d) // permutation_comms[5].x_lo
            mstore(add(payload, 0x1160), 0x000000000000000000000000000000000a139817077636ffdc700f9fd769f194) // permutation_comms[5].y_hi
            mstore(add(payload, 0x1180), 0xe4eb351a6362cdb73813bb0563774880881e544e89da61350b611c755a11919c) // permutation_comms[5].y_lo
            // Permutation commitment 6, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x11a0), 0x00000000000000000000000000000000124eda5fd162904f0dcccbd27758b3a4) // permutation_comms[6].x_hi
            mstore(add(payload, 0x11c0), 0x44665d36c1ca8b89be7b001dfcee9580128f658dd8698847db0776894f671ba5) // permutation_comms[6].x_lo
            mstore(add(payload, 0x11e0), 0x0000000000000000000000000000000006b996c259c4f9a16537008883be9a3f) // permutation_comms[6].y_hi
            mstore(add(payload, 0x1200), 0x1c751bfd1d83b6757cc6b39cefb188e8e6d86de8f73620d5e4a61ec07ec06d4d) // permutation_comms[6].y_lo
            // Permutation commitment 7, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1220), 0x00000000000000000000000000000000076423fe001fcd3a6c640cafd86cacaf) // permutation_comms[7].x_hi
            mstore(add(payload, 0x1240), 0xc1b4a21e89c1f8cf5ae0b9b68677df20031e3ade500b5b732611111425fe6ad9) // permutation_comms[7].x_lo
            mstore(add(payload, 0x1260), 0x000000000000000000000000000000000efcc0b40b599fe1f03c14cd98ec1a31) // permutation_comms[7].y_hi
            mstore(add(payload, 0x1280), 0x7b9507a611e5b106b5013e93a15b4be72a08b5da7a75cae985d6e17ca1771597) // permutation_comms[7].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x12a1)
        }
    }
}