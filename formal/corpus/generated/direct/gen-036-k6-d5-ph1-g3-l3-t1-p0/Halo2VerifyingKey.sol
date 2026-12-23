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
            mstore(add(payload, 0x0000), 0x5df74267771c1576d8edd3ca7e3a9e89cb810d35d5d46f7c25ba6653886eaa9d) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000003) // num_instances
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
            mstore(add(payload, 0x0400), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000) // QC_0 = (-1)
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0420), 0x00000000000000000000000000000000179a4d8dd1e165983d400307973c2f19) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0440), 0x2e0191052b404eb8a9c0ac4d78e01bea02aae7d04792c32f4d9c1fa3e765efcc) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0460), 0x00000000000000000000000000000000181dd44c1f3e9baa567be6dca6564561) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0480), 0xf2296949837a9bfb5795580f50a908129ee7ced458c798a2f4af55856db0f341) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04a0), 0x0000000000000000000000000000000000aedf6e082184298d33e9763287d7f4) // fixed_comms[1].x_hi
            mstore(add(payload, 0x04c0), 0x36316af93891d0298be9129e48858814385c82e131058c8307f507ef7b7975fc) // fixed_comms[1].x_lo
            mstore(add(payload, 0x04e0), 0x000000000000000000000000000000001782f8f433747fdbaa302979b6c3ac32) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0500), 0xabb01ae0e822b01de1fabf74f802e0bb51211297a86ee91b8b71e768f12e4d06) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0520), 0x000000000000000000000000000000000220040dabb8c1a9f3f1ca94c2538b52) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0540), 0x62bb5b4679db7846be453a8d5d846e566a40bc53984debf46ad5ba31bb1e455a) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0560), 0x000000000000000000000000000000000738f64b8e64666e15b2cc9cf507628b) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0580), 0xff8d33e95a00449c95ac9404428a1f91c204ee2349b5ca7f0f68b563f9920b7c) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05a0), 0x000000000000000000000000000000000b318a57290196b5f174f9adbad5f8b4) // fixed_comms[3].x_hi
            mstore(add(payload, 0x05c0), 0x3090241e47394ef13a545c535d93c6f1cae81b8bf2399f0dc88c725a780337a6) // fixed_comms[3].x_lo
            mstore(add(payload, 0x05e0), 0x000000000000000000000000000000000c91b607afe2043a13bbbf49782aa6fa) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0600), 0xb0697433bf9693b018ef599a2477d33d5a471b38361edaff416e268ef08e28c9) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0620), 0x00000000000000000000000000000000192067f8a23855bd6eca1a1b58cc5ed1) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0640), 0x5256880fc90f76da54a8ae4d4022b22eb23e9ef3c424acc6594d0cd6af47172c) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0660), 0x00000000000000000000000000000000111400ba752dd528bfc29415493a2790) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0680), 0x9367ff2b1e564c02a753739065c25deb238bcb2115e53fe6dac3b0e2cb473397) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000000000bd79d4822e9fb82c45e488ffd6dc53) // fixed_comms[5].x_hi
            mstore(add(payload, 0x06c0), 0xff4728f989fb891b96328b597627e79bb5a2564f9f6b2c586e436476d201ad51) // fixed_comms[5].x_lo
            mstore(add(payload, 0x06e0), 0x000000000000000000000000000000000c72a047d55b76dd65409c2590242015) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0700), 0x9d9d6443b5629067f35dce0f53fc30407dc8505385d72986942c49d12a189ace) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0720), 0x000000000000000000000000000000000d58e9c20d7023cd68f21f6ff15386bf) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0740), 0x3864bf597b90f1f9e0b3c052306e6808d28656f6b609a24534b6e459bcac2b53) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0760), 0x0000000000000000000000000000000000250820ce2eede6e2e6d66aab3ddb95) // fixed_comms[6].y_hi
            mstore(add(payload, 0x0780), 0x454799c4be94f2a9914182e25d8983ab6f3ce257c656ea1f7346b958a66e1b2a) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07a0), 0x000000000000000000000000000000000fd5ccece13d50d1fb2d1628ce88f225) // fixed_comms[7].x_hi
            mstore(add(payload, 0x07c0), 0xa944e24fcde4cd3779129696eb478fa6c6f49e140343561f1363d73a7233f13a) // fixed_comms[7].x_lo
            mstore(add(payload, 0x07e0), 0x000000000000000000000000000000000b25c081a86a0c7453a1bee4e7bd741a) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0800), 0xac7daeb23081c76cf42eced2f08ae02067b34af1fe4ebf599cec751c04a01d1f) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0820), 0x0000000000000000000000000000000000d49df22967bd773e79a38cba74ee31) // fixed_comms[8].x_hi
            mstore(add(payload, 0x0840), 0x5ca018628daf55a28d6c3393f00954a86e53e238c64748d62ec7b051981005e7) // fixed_comms[8].x_lo
            mstore(add(payload, 0x0860), 0x000000000000000000000000000000000169bfac6d2ade6fd1e152319b822e2c) // fixed_comms[8].y_hi
            mstore(add(payload, 0x0880), 0x7f34aa4f525d6e61b916a6b2c37cd2031146cc5420c41165288bcf34f7c731f4) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08a0), 0x000000000000000000000000000000001763856883150ed1b047b0bd3dad5afa) // fixed_comms[9].x_hi
            mstore(add(payload, 0x08c0), 0x8014cffdfdb57fdc807a3f4b39b3dc6baa432535129ca1955006e15227e43ab3) // fixed_comms[9].x_lo
            mstore(add(payload, 0x08e0), 0x00000000000000000000000000000000160f4a923033fc4948a13d9880f756d6) // fixed_comms[9].y_hi
            mstore(add(payload, 0x0900), 0x57b715f830c57b1d9972cea951b99ca8332b53cb2549068434b7f44d53551538) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0920), 0x0000000000000000000000000000000019433d727124505d4cd0845c64ff1597) // fixed_comms[10].x_hi
            mstore(add(payload, 0x0940), 0x9b8e445c6ef475b024d1f358135749f3c4f8d2519d6b2b376fa16fc93e42b193) // fixed_comms[10].x_lo
            mstore(add(payload, 0x0960), 0x0000000000000000000000000000000001ad1cc2471d4d8195631efdc6e392b0) // fixed_comms[10].y_hi
            mstore(add(payload, 0x0980), 0xf4085517c15214b9ef250b3336c5de357baa8a12a84ef3991571b10cdf0e4393) // fixed_comms[10].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x09a1)
        }
    }
}