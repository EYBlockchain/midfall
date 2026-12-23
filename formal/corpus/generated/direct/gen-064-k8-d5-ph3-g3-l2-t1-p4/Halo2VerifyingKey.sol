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
            mstore(add(payload, 0x0000), 0x049c6a7748eb7cfa487806cd1e2ef6991e71f96cd37ab6e4b4478fbcf740bc6a) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000003) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000008) // k
            mstore(add(payload, 0x0060), 0x7379b9abd673dfcaeb069e300198362d4e69e65efcfe5da300ffffff01000001) // n_inv
            mstore(add(payload, 0x0080), 0x4f9b4098e2e9f12e6b368121ac0cf4ad0a0865a899e8deff4935bd2f817f694b) // omega
            mstore(add(payload, 0x00a0), 0x18ba7658084c71a467e701a945e9b713df7b4ee66e4caccb7d01866add958780) // omega_inv
            mstore(add(payload, 0x00c0), 0x1a112d20409a835fe1b2c3aa0eb455ffbe66f8a0dc0e6bbe91e8a1ba3b6f3441) // omega_inv_to_l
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
            mstore(add(payload, 0x0420), 0x673766eaee76d4dd00fa3bc630365ec458ab61fe82b34b82e972c7d1dee18bf5) // QC_1 = 0x673766eaee76d4dd00fa3bc630365ec458ab61fe82b34b82e972c7d1dee18bf5
            mstore(add(payload, 0x0440), 0x4c9582316037a6c25d57b7f77ca65cc262bebf5eb779f7bcb36e009a035e57ef) // QC_2 = 0x4c9582316037a6c25d57b7f77ca65cc262bebf5eb779f7bcb36e009a035e57ef
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0460), 0x000000000000000000000000000000000329cb85d7c0e45207cea55c0336f1ec) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0480), 0x7683cecc12add79812a502bbf92884127217bc830938bbd7eb95474f874ec6be) // fixed_comms[0].x_lo
            mstore(add(payload, 0x04a0), 0x000000000000000000000000000000000a64d8258fb2a344ebebc56edda59d10) // fixed_comms[0].y_hi
            mstore(add(payload, 0x04c0), 0x9cc4526ccba0462a145fdf5454d0a4e420dbbcc4f47f781c70edf3b5b4e606ed) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04e0), 0x00000000000000000000000000000000129bb7f6d224f43cd05c013fc07c2c4b) // fixed_comms[1].x_hi
            mstore(add(payload, 0x0500), 0x4b6888f66b7aed8de1c73a127a3a9080b6f1713ffd4f3603591428c67ca76f9d) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0520), 0x000000000000000000000000000000000fed4584f1e482bb0e0ae776551260ff) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0540), 0xefdd5902e77fae585b32cf778181cd1715c0c34f18ecfcd801f17edd6741babc) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0560), 0x000000000000000000000000000000000d002fa7cdac7eda41180081fcbae5e8) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0580), 0xce2b4f9a2740677f45b93d4f84ddf628ae52bf6c4928f48ac462a8ee919726d7) // fixed_comms[2].x_lo
            mstore(add(payload, 0x05a0), 0x0000000000000000000000000000000010f69f9220211afebd2743837a06d597) // fixed_comms[2].y_hi
            mstore(add(payload, 0x05c0), 0x92b79f642354fcdffaf32931b50ea1f6aff86f4a58d8515a1baa670f7302b749) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05e0), 0x00000000000000000000000000000000182633ba816b08f4e1c1db63509eac50) // fixed_comms[3].x_hi
            mstore(add(payload, 0x0600), 0x97e4a5d14f2e0930fe8cefeadbf21c390dec0448e507d501d3fbe505730ce648) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0620), 0x000000000000000000000000000000000e9a96ff14cb7d59d4cc10fb00394508) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0640), 0x0841bcead3f2950f76fa48a5ab09a30e5fff108548f899093f1efd7bf03ff2ec) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0660), 0x000000000000000000000000000000000d98699e2e1df85095b31c71bfb06f6a) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0680), 0x9a8706c1b01970e9bffb79633acd210e3323a1dde8b23db51dca5220a5426cbb) // fixed_comms[4].x_lo
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000000010be5099f875eecb67184034fe66f48a) // fixed_comms[4].y_hi
            mstore(add(payload, 0x06c0), 0x730a80a0909d3d3ac5b434b584328541a555d13dab5437dc6d5f5fe4c03c5cf7) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06e0), 0x00000000000000000000000000000000086e1a94c7ab58fa636bbbe10693923e) // fixed_comms[5].x_hi
            mstore(add(payload, 0x0700), 0x53227ed516cf3170604276407b6b20b1c96c467ec09fcd8e4477913677ef2a4c) // fixed_comms[5].x_lo
            mstore(add(payload, 0x0720), 0x00000000000000000000000000000000162c6b744ef979e60895720ccff95360) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0740), 0x28c0aefbbd05aef6282a77182ee5c12000c2fea612244c1f3b10f17b7f8660a8) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0760), 0x000000000000000000000000000000000af3261bbf3f06cac7dc06d63092c2f0) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0780), 0xde606c86e096229bf42d4f32f301c1708faaeca524861fababcab19dc5b9688d) // fixed_comms[6].x_lo
            mstore(add(payload, 0x07a0), 0x0000000000000000000000000000000014ba6c263b995f402db11653b4bb3438) // fixed_comms[6].y_hi
            mstore(add(payload, 0x07c0), 0xf452fa832199985ab0c4eff8d527698f2c7684da74c9ad20ac3f4020c10697b7) // fixed_comms[6].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07e0), 0x00000000000000000000000000000000064705d762e892b56fa3cc51db9ad0d8) // permutation_comms[0].x_hi
            mstore(add(payload, 0x0800), 0x4feb0c87ddad65ec4b3172b242fdaa4bb6e4afe628822221dd6edbfcae1cf56d) // permutation_comms[0].x_lo
            mstore(add(payload, 0x0820), 0x000000000000000000000000000000000f66964c459f3407ef6dddc7356a0750) // permutation_comms[0].y_hi
            mstore(add(payload, 0x0840), 0x39347b08473f65c5b512f0f9ad8987af44da82119dd2121500b9b484caa72d3a) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0860), 0x000000000000000000000000000000000378da24572d21f3152e0f34f52c4455) // permutation_comms[1].x_hi
            mstore(add(payload, 0x0880), 0xc3894133c59ecd7ea61b8f8aeb44564eb6fc0e45d897dbc624cf83999fb9a9c5) // permutation_comms[1].x_lo
            mstore(add(payload, 0x08a0), 0x000000000000000000000000000000000e4c67ce2e33832933d9792ca893a82e) // permutation_comms[1].y_hi
            mstore(add(payload, 0x08c0), 0xde502564cc3f257fe6cb3dd614dd4ffc6a0738381a0f72cae4b40d8f9248e2c7) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08e0), 0x000000000000000000000000000000000a54d9abb1c75024bb2d6b9a396ecdd7) // permutation_comms[2].x_hi
            mstore(add(payload, 0x0900), 0x395c67de8c05e907733e2c0ef741b305b19fe7b7844bf02e0b288fe54ac81908) // permutation_comms[2].x_lo
            mstore(add(payload, 0x0920), 0x00000000000000000000000000000000033e6a56ae9b629892c9a9dca711db4e) // permutation_comms[2].y_hi
            mstore(add(payload, 0x0940), 0xb3f9a38a3d3918d9eec392b23b3e9128b8ddb0b008fa5db220c69a477aba904c) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0960), 0x00000000000000000000000000000000071ac31b78c9dd88056fb717dca91c7b) // permutation_comms[3].x_hi
            mstore(add(payload, 0x0980), 0xa73f7acf0e504ab041ca508fc0486ae49f6a80603a66b58007c0accdf0ab718c) // permutation_comms[3].x_lo
            mstore(add(payload, 0x09a0), 0x00000000000000000000000000000000040dde272bf4d3f6530561ca2722e375) // permutation_comms[3].y_hi
            mstore(add(payload, 0x09c0), 0x387b5d365f33a972d93353f37a3fabd8c8b4075048be8b1cde2fab2414595fdb) // permutation_comms[3].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x09e1)
        }
    }
}