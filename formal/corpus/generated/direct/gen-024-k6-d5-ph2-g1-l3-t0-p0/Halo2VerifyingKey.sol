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
            mstore(add(payload, 0x0000), 0x4ded9bc504ea56ae89f370af88488adbc076b2ae49edde08fb6c0a197b025632) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000008) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000006) // k
            mstore(add(payload, 0x0060), 0x721df0b5dcf70753126cf0a7e97b50a53e6ead72f3fe628f03ffffff04000001) // n_inv
            mstore(add(payload, 0x0080), 0x45af6345ec055e4d14a1e27164d8fdbd2d967f4be2f951558140d032f0a9ee53) // omega
            mstore(add(payload, 0x00a0), 0x640d097461a2eeaf4e84b3cd7dc75b61db872ef3dce28e788d28c143168bba2c) // omega_inv
            mstore(add(payload, 0x00c0), 0x65a566a6d1a50dea09febaa04d13f22bb293335cea2da31a2d03a19553a24b82) // omega_inv_to_l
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
            mstore(add(payload, 0x0400), 0x20ba6bfed98a998850f33c5cabf8cba94b62327ec0ee13e97b941836bef8e984) // QC_0 = 0x20ba6bfed98a998850f33c5cabf8cba94b62327ec0ee13e97b941836bef8e984
            mstore(add(payload, 0x0420), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000) // QC_1 = (-1)
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0440), 0x000000000000000000000000000000001833187035651640717c98f066eaa7c8) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0460), 0x9ef7700a4c1c25cb346d7b12f09d31261d27d9e7c0c14ee1f7b02349eaf6e93c) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0480), 0x000000000000000000000000000000000ba135899fa71e342aa94979e128c55d) // fixed_comms[0].y_hi
            mstore(add(payload, 0x04a0), 0x0526ae17d3d84b761f684f5fa3bfdf61a0e0367f5f839e4bcc9e5d43200d8b6b) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04c0), 0x0000000000000000000000000000000013e8b561e5d8c226f801892294bbc13c) // fixed_comms[1].x_hi
            mstore(add(payload, 0x04e0), 0x7ce6abc1e84b5db36c554005dee74835931b5ef7672e1dbe92cde83ff89dddb1) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0500), 0x0000000000000000000000000000000000fe2e4663678e8f0f5ff8f354f993c6) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0520), 0xd86553c193ab805329a2b7e0e72b4dfd041f860eda1e1ae4780c1b6b09931d07) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0540), 0x00000000000000000000000000000000184d28d54e067b642cb1ef9d76041599) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0560), 0x17abfaf4ee7b46b80db1560e4428ec2c9e4136c1c7ac45495da973f59c51a694) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0580), 0x0000000000000000000000000000000016012bb1de7f50f848455002f3598700) // fixed_comms[2].y_hi
            mstore(add(payload, 0x05a0), 0xb2d94e1bb949c2de371385102ed5548c10bdd1cf342a4a0eae94fb0246eae5fc) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05c0), 0x000000000000000000000000000000000d1b8b746d5c2cc091335c4615aecbad) // fixed_comms[3].x_hi
            mstore(add(payload, 0x05e0), 0x03a37c12f375f4f761445f1ddc506161ab9ea4743e2e8e4a0993d0bb610f97c2) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0600), 0x000000000000000000000000000000000e8db14e8eff7b073b93c6c4ddf6d4b5) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0620), 0x20bf1d210458f46ac8c912a41b0550838239005f4a495ed5a7a5423f2325032b) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0640), 0x00000000000000000000000000000000009ff311fbd3b9d9e5aa891aa22a60ef) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0660), 0x3e2d584597a7301855850d93180ff9b71a3b8cc0a75a2c1b33b94c71b122d3ae) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0680), 0x000000000000000000000000000000000a69221b2b3f74eda0d268bb6d1af752) // fixed_comms[4].y_hi
            mstore(add(payload, 0x06a0), 0xa8fd41756e90389e5202be3a712107630af564d56df0ca01d1363caa92b9c02c) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06c0), 0x000000000000000000000000000000000d8cf724c21bb7b976ad83376a9efd50) // fixed_comms[5].x_hi
            mstore(add(payload, 0x06e0), 0xf8bb55bea7787f2fc7b3be8bbb771ff66c053881d4e981afcff323d51e8b0f71) // fixed_comms[5].x_lo
            mstore(add(payload, 0x0700), 0x0000000000000000000000000000000016fe463ec064d1911938d8cf76dac901) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0720), 0x82705aac926e8726aaaf5be3b55d850c688d4966e605dae69bc488de594b8cf7) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0740), 0x0000000000000000000000000000000010912e00349642b0ede15ad2d38e715c) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0760), 0x37112f37b79bd06de49009843c01efe4cf46798ea7a2a136076e6f48a5c419fa) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0780), 0x00000000000000000000000000000000045e31200c092d15c49f0347a7b771f1) // fixed_comms[6].y_hi
            mstore(add(payload, 0x07a0), 0xe618c18fb13338d1bf1f1416f69a6207dbdcb66dd5c75ae40251bd1f6216a76f) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07c0), 0x0000000000000000000000000000000013fdd4a6890fb5ac3942f2f08b34fb02) // fixed_comms[7].x_hi
            mstore(add(payload, 0x07e0), 0x3ae5a354f148dbbc488dd8b37af6f64e81c1b513adb4cb2b084a2bc2e74eb8f9) // fixed_comms[7].x_lo
            mstore(add(payload, 0x0800), 0x00000000000000000000000000000000196819039c30bee06877ab56ca68cbbe) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0820), 0x583c2c02112b919a32742295fe227f06b7a5638ae2628ab5675141e702571f5d) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0840), 0x00000000000000000000000000000000001bc58011d2c7b13cea284865643cff) // fixed_comms[8].x_hi
            mstore(add(payload, 0x0860), 0x1cb279c894507d23e64b8a9cb5fea9b2eaf1e0d906bab16496217fed50baee33) // fixed_comms[8].x_lo
            mstore(add(payload, 0x0880), 0x0000000000000000000000000000000018068ca752656b3a0430419745ac0712) // fixed_comms[8].y_hi
            mstore(add(payload, 0x08a0), 0x8b8202dc0585705ea0d0180788e490d95810d6fc2e3b605636f716484f1f2fd8) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08c0), 0x0000000000000000000000000000000008b3e3c964ee47d13cc19ab11efa42c9) // fixed_comms[9].x_hi
            mstore(add(payload, 0x08e0), 0xb214a9bfc79a3586872037197e1b41c4bd8c589fcec6ffed7963f2342ed08b6d) // fixed_comms[9].x_lo
            mstore(add(payload, 0x0900), 0x000000000000000000000000000000000de040b2f33b9224b98d10d549327554) // fixed_comms[9].y_hi
            mstore(add(payload, 0x0920), 0xcb7dadf480d7701e229cea54b0ffbccd64f6492c27ff6fac722a86ee055d330a) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0940), 0x00000000000000000000000000000000055c46eb32f2e71ce9d1682447c348ec) // fixed_comms[10].x_hi
            mstore(add(payload, 0x0960), 0xabc08dd68cb78f22990ebb7971af98a0396bb9ca362b47caff1fafe3fd39369b) // fixed_comms[10].x_lo
            mstore(add(payload, 0x0980), 0x0000000000000000000000000000000008680c422be494df8d39fe27bde54b0e) // fixed_comms[10].y_hi
            mstore(add(payload, 0x09a0), 0x64f500fd306a07f34ceb4977d85e067711ae8b45b4bf44f97506b8fe861dc7d5) // fixed_comms[10].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x09c1)
        }
    }
}