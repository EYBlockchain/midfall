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
            mstore(add(payload, 0x0000), 0x70622ee7d670195adde1576c98a345d77dc89c37e560b3a115e811c8f6cc22fa) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000008) // k
            mstore(add(payload, 0x0060), 0x7379b9abd673dfcaeb069e300198362d4e69e65efcfe5da300ffffff01000001) // n_inv
            mstore(add(payload, 0x0080), 0x4f9b4098e2e9f12e6b368121ac0cf4ad0a0865a899e8deff4935bd2f817f694b) // omega
            mstore(add(payload, 0x00a0), 0x18ba7658084c71a467e701a945e9b713df7b4ee66e4caccb7d01866add958780) // omega_inv
            mstore(add(payload, 0x00c0), 0x73432a235b185c763e293867324c9a71d98a9a8b48559c156358cf18763f4063) // omega_inv_to_l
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
            mstore(add(payload, 0x0400), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffff35) // QC_0 = (-204)
            mstore(add(payload, 0x0420), 0x6aa8c1d9843561e74570b461d7f07387ce12eaadc011c73df2a59f162d3f3c7b) // QC_1 = 0x6aa8c1d9843561e74570b461d7f07387ce12eaadc011c73df2a59f162d3f3c7b
            mstore(add(payload, 0x0440), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffff86) // QC_2 = (-123)
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0460), 0x000000000000000000000000000000000e104970099193505c213cf54668a0c4) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0480), 0xa7e0c35c7940923916d7074427d95c26626ca2b0b3a5add3f53c3621fc1afb7d) // fixed_comms[0].x_lo
            mstore(add(payload, 0x04a0), 0x00000000000000000000000000000000189db56592bacc2693bd23904c933121) // fixed_comms[0].y_hi
            mstore(add(payload, 0x04c0), 0x249ecfc51645d1efd59d9b91ac9289053ed45b692710f2488dca738377aaf6d5) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04e0), 0x000000000000000000000000000000000fce7e1f0bd73ea803cb67a8d20560be) // fixed_comms[1].x_hi
            mstore(add(payload, 0x0500), 0x9f5df458ab14a096716358046561e95c4956bb35452376408899790bc1b46402) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0520), 0x00000000000000000000000000000000188f638c64b6bb14f0830b0c4a1296db) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0540), 0xd23658389c2854b469ab1b9fe3da718dce0caf029a420280439da89ebee4e6e7) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0560), 0x0000000000000000000000000000000002e8965249ee7aa71b9fd05ff3e9b47c) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0580), 0x0bdf485150c0eea1f4ad262f9ee32aeb485f43cb1e002e2c5fb5646e7b794e25) // fixed_comms[2].x_lo
            mstore(add(payload, 0x05a0), 0x0000000000000000000000000000000007cd12470ee6cfc40df483a74e1f85c1) // fixed_comms[2].y_hi
            mstore(add(payload, 0x05c0), 0x00afa22373d0ede664d7e70e0dd77e7137753930b52b8be51102ad94d184035d) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05e0), 0x0000000000000000000000000000000001103025ffae8e3f8a0443458965aa01) // fixed_comms[3].x_hi
            mstore(add(payload, 0x0600), 0x21ecac496d92582ee43a1378c8e37861bc0946a80033fd4a366c48cc7bfebdb9) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0620), 0x000000000000000000000000000000000a805ae29103e3a265bcf9cdcf3ff5c6) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0640), 0x87672f1ee530adcbf6b4922d3224211adc36f68f48c57d36afa5ca1196724b44) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0660), 0x000000000000000000000000000000000fe6513754ac3bc127d6501bdeb47f48) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0680), 0x568ed56e1b5b6b897008f7c0d1633ddf7cb1f971948c2e68944923b9c3034c77) // fixed_comms[4].x_lo
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000000006ca96160cf8db4438c23ff102f80bf6) // fixed_comms[4].y_hi
            mstore(add(payload, 0x06c0), 0xc55417c3f11f171f9e26a272f7321139c11c5f4701695643e7c42c451f32a03b) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06e0), 0x0000000000000000000000000000000013ee255c9f2afcd79842c3803fde6217) // fixed_comms[5].x_hi
            mstore(add(payload, 0x0700), 0xfd62a296ddf164c8bcd2916fa5623e505c7b162d1acff98fe196a08850ff38bd) // fixed_comms[5].x_lo
            mstore(add(payload, 0x0720), 0x0000000000000000000000000000000016ddea4485a0f7daf6588f2c6e01c3f9) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0740), 0xc57b4e06e8cbe5fe5bf3d7107fd9669d2e6a4dc9c33726d2ebac35a1c232d2c8) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0760), 0x000000000000000000000000000000000d3ec1af09c0bd5e1c037c8533a83ce6) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0780), 0x4efb8895c6be933cc22560d1db992889b1d7a58bb7a8aa2ffc4a3bc7b85a9ff0) // fixed_comms[6].x_lo
            mstore(add(payload, 0x07a0), 0x000000000000000000000000000000000685e5cf8b5cff4b5085b723e1ce7fff) // fixed_comms[6].y_hi
            mstore(add(payload, 0x07c0), 0x3f0baf41bd6d026301402f60402628e92aa10780591d1ad4777632a351d85c37) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07e0), 0x000000000000000000000000000000000cef0e138f3dc4b87637379cd49266b8) // fixed_comms[7].x_hi
            mstore(add(payload, 0x0800), 0x35982e473392f41af9010a2eb867162fc29bb81261d220e9c86bead473452ac5) // fixed_comms[7].x_lo
            mstore(add(payload, 0x0820), 0x000000000000000000000000000000000b35a199b4213ab5ddcb994c46effd88) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0840), 0x8629608af9ff05ab214283c3fe5d3ea0f27a21b4a15c1aa16fc27c91cb734ef5) // fixed_comms[7].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x0861)
        }
    }
}