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
            mstore(add(payload, 0x0000), 0x6fc89666473acbc4a962c00201d275b4cd16a8dbea8fce9fe633b50f5bb41996) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000002) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000005) // k
            mstore(add(payload, 0x0060), 0x704e3a189050915df1a00947c954c945291fb6e2e7fe691f07ffffff08000001) // n_inv
            mstore(add(payload, 0x0080), 0x50e0903a157988bab4bcd40e22f55448bf6e88fb4c38fb8a360c60997369df4e) // omega
            mstore(add(payload, 0x00a0), 0x5e73ed8c432405d0ae25b21df6c52b2a6c7876bf0928e68fae34a81e1cfca2ec) // omega_inv
            mstore(add(payload, 0x00c0), 0x73eda753299d7d47a5e80b39939ed33467baa40089fb5bfefffeffff00000001) // omega_inv_to_l
            mstore(add(payload, 0x00e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // has_accumulator
            mstore(add(payload, 0x0100), 0x0000000000000000000000000000000000000000000000000000000000000000) // acc_offset
            mstore(add(payload, 0x0120), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limbs
            mstore(add(payload, 0x0140), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limb_bits
            mstore(add(payload, 0x0160), 0x98daf915a5f050f801639bca12d1b7bc5f99c4f359e7e7b63a87bfc42c4ae6cf) // quotient_manifest_hash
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
            mstore(add(payload, 0x0400), 0x191f000000000000000000000000000000000000000000000000000000000000) // quotient_program
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0420), 0x00000000000000000000000000000000127383b7818eae8ee8c07d4f4f72740f) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0440), 0xfe1bea2516c8c40de0ffc6c8feaa91312d9e15177d90bb87f72fa6c50b2dcb9a) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0460), 0x000000000000000000000000000000000e530661b14ee47cf7a99ac8a0cd82c5) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0480), 0xdc6b436c9efa9a4f477df87146fc1c509ff78bacd6f7d50d8c82436dc5b8fab4) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04a0), 0x0000000000000000000000000000000007548958c54f20f63f9475c4adc81aa7) // fixed_comms[1].x_hi
            mstore(add(payload, 0x04c0), 0xbd30d38a5f246e22b33b3cc4e8edf12afd68fcf9a5ff4cfe27c41f1a3567b424) // fixed_comms[1].x_lo
            mstore(add(payload, 0x04e0), 0x0000000000000000000000000000000014195db2891af223a5d82d861317bbce) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0500), 0x40f4bf9a6983f086ee4097613c64874fb1f3a3ffa75bc1176f0a0b4884cd29e3) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0520), 0x000000000000000000000000000000000bc33e0bffef18acaaf55baf20192dcf) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0540), 0x911a9c933e456bf28f7fe3cdb6941c075fb8f03c01d62b26d3baeee96bcb5c97) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0560), 0x000000000000000000000000000000000707e72906740194db0caf913c4b352f) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0580), 0x78181aa4c342a46461c7f175e661b3834a529d691d563adff8058c9ad09ed5e6) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05a0), 0x000000000000000000000000000000000a8f4c82e35dd61fe895a32481cf5e97) // fixed_comms[3].x_hi
            mstore(add(payload, 0x05c0), 0x14fa82b6cd31e9413ab2f54152787f35243e957a9fa8f74906a57373d77f83e0) // fixed_comms[3].x_lo
            mstore(add(payload, 0x05e0), 0x00000000000000000000000000000000141cf768adb4a58f9f23cb80df463c09) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0600), 0x79c93c7f3a1704e1707993123769325481bc94825e0d14551de84ac4ed4b452b) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0620), 0x000000000000000000000000000000001726acfe2ff2100bf87d2a4d457d5a29) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0640), 0x196ca34c4f412261f2b118ac1e42af8b18691227d5793a12bc4bc116962d9be4) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0660), 0x000000000000000000000000000000000d244d4716b1c7cb4dc2a09a46e9cb4d) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0680), 0x5293710260b6362738eb60ce8699fbc2ec39612ea059c412df7419508ed2cff3) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06a0), 0x000000000000000000000000000000000a13d80f2adadb71bf5bf8149cb536ba) // fixed_comms[5].x_hi
            mstore(add(payload, 0x06c0), 0xbd776b9e5fd15fcfdd3aeb58d84b9bbdc866c2fe0aa05864df2003f1eea2af08) // fixed_comms[5].x_lo
            mstore(add(payload, 0x06e0), 0x00000000000000000000000000000000137ddd277ee9d408f312828b141a8c2f) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0700), 0xc715052b08ea4c95152c5955e90bbe5a19765980703dcc80f8d12af9330dfd2c) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0720), 0x000000000000000000000000000000000818135ac455482f65e3271fa722697c) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0740), 0xb86cfe528f6bd848a20526b89e0e36de6cca133acc842a3cbe715e4863fb271f) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0760), 0x0000000000000000000000000000000003cd3123eabeb36d8d462a7250b568db) // fixed_comms[6].y_hi
            mstore(add(payload, 0x0780), 0x30e0801d044e4ff51347e6d8fcdcf7edfeef1e5eda450406a51947c5cb2f7209) // fixed_comms[6].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07a0), 0x00000000000000000000000000000000064705d762e892b56fa3cc51db9ad0d8) // permutation_comms[0].x_hi
            mstore(add(payload, 0x07c0), 0x4feb0c87ddad65ec4b3172b242fdaa4bb6e4afe628822221dd6edbfcae1cf56d) // permutation_comms[0].x_lo
            mstore(add(payload, 0x07e0), 0x000000000000000000000000000000000f66964c459f3407ef6dddc7356a0750) // permutation_comms[0].y_hi
            mstore(add(payload, 0x0800), 0x39347b08473f65c5b512f0f9ad8987af44da82119dd2121500b9b484caa72d3a) // permutation_comms[0].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x0821)
        }
    }
}