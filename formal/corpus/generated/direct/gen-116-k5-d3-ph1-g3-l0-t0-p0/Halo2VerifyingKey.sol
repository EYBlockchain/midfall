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
            mstore(add(payload, 0x0000), 0x25be972e4fdac517d525a91563913d47a8c00cfcd3a53bddab9df8e371045777) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000001) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000005) // k
            mstore(add(payload, 0x0060), 0x704e3a189050915df1a00947c954c945291fb6e2e7fe691f07ffffff08000001) // n_inv
            mstore(add(payload, 0x0080), 0x50e0903a157988bab4bcd40e22f55448bf6e88fb4c38fb8a360c60997369df4e) // omega
            mstore(add(payload, 0x00a0), 0x5e73ed8c432405d0ae25b21df6c52b2a6c7876bf0928e68fae34a81e1cfca2ec) // omega_inv
            mstore(add(payload, 0x00c0), 0x0df6e1cface780a62d34ccafd6d0ce6e2d0124a02ec3ede2c13af36ece5c935e) // omega_inv_to_l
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
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0420), 0x0000000000000000000000000000000009a4c424b58ebdb53a53840a2473799e) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0440), 0xbd5fd4dfc256b1763dfd4feb969fd84b3b8ac3f62db38fcecfe998a74c6a1161) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0460), 0x00000000000000000000000000000000133554e2e9d83d91fadc3d4e1347ad1b) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0480), 0xedfddfc523de0f90a7b129307bf367792883b95b04ac98e9c18b2321e6bf81bc) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04a0), 0x0000000000000000000000000000000015a143ab028c94388bcc7a12793b499d) // fixed_comms[1].x_hi
            mstore(add(payload, 0x04c0), 0x1e19edc161540dbdd908f8ce269bf04fa320333d570335dd11be815b84f45306) // fixed_comms[1].x_lo
            mstore(add(payload, 0x04e0), 0x00000000000000000000000000000000142471173d38e13e23be17f8ec8f374b) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0500), 0x4fa1468483f9eeddcd749795ee9f1351620363bc4826f2de2ff0e31e9515b6e5) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0520), 0x000000000000000000000000000000001612de93848ba31a663362116bbb88b9) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0540), 0x040a0eeaf805897a54cbb5e69b8a2d0b93f3e32e858047dedfdad59a1b875882) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0560), 0x000000000000000000000000000000001554ab311971095f1fa8b4a6ed77857c) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0580), 0xc46baa490d45272dcb9eab87eac683ab05973b1d667d1d4aac1b99699c87fb53) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05a0), 0x000000000000000000000000000000000516fd2e04b378d44fb9ed72a9090495) // fixed_comms[3].x_hi
            mstore(add(payload, 0x05c0), 0xd5808a8886d35ac760d75f47e9385abe8946b01001ea49e29c3bb64e11976d23) // fixed_comms[3].x_lo
            mstore(add(payload, 0x05e0), 0x00000000000000000000000000000000068bac2485595f5334e4c80fd2645b8f) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0600), 0xcd60dd4568a72f5d2200f1823bedf40617f8d29d4acf2cf2b7931dd4cfb9b652) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0620), 0x00000000000000000000000000000000119e2cfeab44074b705b39bc988ee6d3) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0640), 0xcad0500ab15ede3c3576d4075e73f185a03bb1941de09154d53b58631554b076) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0660), 0x0000000000000000000000000000000006612d31b195f27fb1c05a72bc6ba587) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0680), 0x282d95f512421cea8db04ceeb177877e83bf3ae26ac6976a6f0995df113bde64) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06a0), 0x000000000000000000000000000000000e13bc27a75ca6fc46ce786efd1fd81b) // fixed_comms[5].x_hi
            mstore(add(payload, 0x06c0), 0x421d6f7bc0c5c728c896f9836e024897e88aa2674a569f93d757d707aa3b7c9b) // fixed_comms[5].x_lo
            mstore(add(payload, 0x06e0), 0x00000000000000000000000000000000168c464946d69302912cefce8da7bc9c) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0700), 0x4b4a602a9987f532ed9139a66a0e486264da20493c1c2a12fa31eb4294685328) // fixed_comms[5].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x0721)
        }
    }
}