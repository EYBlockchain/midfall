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
            mstore(add(payload, 0x0000), 0x2f636a316e693119223df85be7b8478ca761557cdb0cc1f52c4666fe038b4cf8) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000001) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000008) // k
            mstore(add(payload, 0x0060), 0x7379b9abd673dfcaeb069e300198362d4e69e65efcfe5da300ffffff01000001) // n_inv
            mstore(add(payload, 0x0080), 0x4f9b4098e2e9f12e6b368121ac0cf4ad0a0865a899e8deff4935bd2f817f694b) // omega
            mstore(add(payload, 0x00a0), 0x18ba7658084c71a467e701a945e9b713df7b4ee66e4caccb7d01866add958780) // omega_inv
            mstore(add(payload, 0x00c0), 0x11c17601029a4196d247f1687a9eb754cbba2b752da27a4e8d66b6b5017225bb) // omega_inv_to_l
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
            mstore(add(payload, 0x0400), 0x41d31306501b7ea4d0001ff152225924b5604dc28b7e6795c3230974ee4368ad) // QC_0 = 0x41d31306501b7ea4d0001ff152225924b5604dc28b7e6795c3230974ee4368ad
            mstore(add(payload, 0x0420), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffff43) // QC_1 = (-190)
            mstore(add(payload, 0x0440), 0x5d5264d268a9792b86b63d9993d51c983def1a30521e06c6a5d554e109c6c57a) // QC_2 = 0x5d5264d268a9792b86b63d9993d51c983def1a30521e06c6a5d554e109c6c57a
            mstore(add(payload, 0x0460), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffff8c) // QC_3 = (-117)
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0480), 0x00000000000000000000000000000000155825c0aa3f24b0e72014e9cb911230) // fixed_comms[0].x_hi
            mstore(add(payload, 0x04a0), 0x70f1a805d79464338061b239064af0dc4c236f1715387792c5d9ce63646cabac) // fixed_comms[0].x_lo
            mstore(add(payload, 0x04c0), 0x0000000000000000000000000000000008582c9e611946ce5fd36bf7bac5cb0f) // fixed_comms[0].y_hi
            mstore(add(payload, 0x04e0), 0x3f7eb151b9aab307daa0c35c47418c4d260825a600c2f7dff2b0452523df0065) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0500), 0x00000000000000000000000000000000029e5a776af6a1e1cfcf1e76f0f9d507) // fixed_comms[1].x_hi
            mstore(add(payload, 0x0520), 0x58314b0298a36a1b3cd4c608e38521f40ee3626192b6921c907c474faaff538f) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0540), 0x00000000000000000000000000000000128c145579ae485f19e91eeb35691226) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0560), 0x37fa3ad078de20ef4d0d8d16a07bd1e071b8aceb2a34e53ade40feca208f653c) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0580), 0x000000000000000000000000000000000506114676ad417841333c35ef30fef8) // fixed_comms[2].x_hi
            mstore(add(payload, 0x05a0), 0x6387fd227a7833c9c174006f64ed16e33eaa3ca23699c18a84fb37d96d5bc0af) // fixed_comms[2].x_lo
            mstore(add(payload, 0x05c0), 0x00000000000000000000000000000000029589f8954f97872ffa1b4c8fed26f2) // fixed_comms[2].y_hi
            mstore(add(payload, 0x05e0), 0x888d3ef5b67522072b6de5876115df13c15aefb2ca9e96248fdbb3bacf6db545) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0600), 0x000000000000000000000000000000000b4549c0f28324329fd8ea66e31fac88) // fixed_comms[3].x_hi
            mstore(add(payload, 0x0620), 0x9af4d244160a0992da3082a5d3f0ce3110ef3df8037b5d5fef1f6ee74bcd598f) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0640), 0x000000000000000000000000000000001139abda9ebc24e4361de27eb3923666) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0660), 0x99eefa49aac856a8ce27ae54dc84d6714bd5f00a898d42cc9d680145b2ad583b) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0680), 0x0000000000000000000000000000000000547041ed1159553bcc7ed67acfe024) // fixed_comms[4].x_hi
            mstore(add(payload, 0x06a0), 0xa97c1564ec171743201e9251f0ba472702bc9a8ca37914ec8787ba926ca7564b) // fixed_comms[4].x_lo
            mstore(add(payload, 0x06c0), 0x0000000000000000000000000000000002b2065aa8928a67f6ab1e0f99ae0698) // fixed_comms[4].y_hi
            mstore(add(payload, 0x06e0), 0x258af0882332d3f3aad19cb09803557db85e551efa02493d4200faa3603907b7) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0700), 0x000000000000000000000000000000000d2bb3f7c71d1ad8641fb8b814299e71) // fixed_comms[5].x_hi
            mstore(add(payload, 0x0720), 0xcaadc4a40a58f98d3dc7709d3c80ef84dd130e0b13af0de69a3182fd89d4abf9) // fixed_comms[5].x_lo
            mstore(add(payload, 0x0740), 0x0000000000000000000000000000000019654d7224a61d3ee97cb265fd0d61b9) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0760), 0xfed1956c0880d6da6a4e4e6a83b16a89a29f7af3557a1249a6816d4859e4aa71) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0780), 0x000000000000000000000000000000001384c5c91835923e01caa31b342a8ba9) // fixed_comms[6].x_hi
            mstore(add(payload, 0x07a0), 0x0d98598ca4a52c77bdccfffabb48390370410cac9a5ca569abcd68786a14398a) // fixed_comms[6].x_lo
            mstore(add(payload, 0x07c0), 0x000000000000000000000000000000001634fbd82da784cec6da078984506b76) // fixed_comms[6].y_hi
            mstore(add(payload, 0x07e0), 0xbe04d286162782f583c191b2d1df8f5b382b410d093a6020b38ed7fdb0d27b4b) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0800), 0x000000000000000000000000000000000b76ebf2160b55c5a5abe27b3d16e4b2) // fixed_comms[7].x_hi
            mstore(add(payload, 0x0820), 0xcd8564e71ce42d4459513713ab51a0dbf7ab5cb6554686f71218d41be9c92695) // fixed_comms[7].x_lo
            mstore(add(payload, 0x0840), 0x000000000000000000000000000000000323502f60c9ab3a4820bd90b1fb5ee2) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0860), 0x3682d39b1022199ef8ee139d57c8ef87f7acb430b23e7e12c744219518e15cd2) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0880), 0x000000000000000000000000000000000e5f95dbb7080487e2f72ccb507c8c73) // fixed_comms[8].x_hi
            mstore(add(payload, 0x08a0), 0x6b652deda24cbcdd8281d40cc93b4148bfa0dac186bc6f6dbd5a8dea07d48b57) // fixed_comms[8].x_lo
            mstore(add(payload, 0x08c0), 0x000000000000000000000000000000000177eaf86a852042b66aabcea9497bf8) // fixed_comms[8].y_hi
            mstore(add(payload, 0x08e0), 0x40c62b75c3b318a7fe770356eac5720a96b8e2706eb9630c193894f89b88ec94) // fixed_comms[8].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0900), 0x00000000000000000000000000000000064705d762e892b56fa3cc51db9ad0d8) // permutation_comms[0].x_hi
            mstore(add(payload, 0x0920), 0x4feb0c87ddad65ec4b3172b242fdaa4bb6e4afe628822221dd6edbfcae1cf56d) // permutation_comms[0].x_lo
            mstore(add(payload, 0x0940), 0x000000000000000000000000000000000f66964c459f3407ef6dddc7356a0750) // permutation_comms[0].y_hi
            mstore(add(payload, 0x0960), 0x39347b08473f65c5b512f0f9ad8987af44da82119dd2121500b9b484caa72d3a) // permutation_comms[0].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x0981)
        }
    }
}