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
            mstore(add(payload, 0x0000), 0x37a6615a3590a02b69104055fb9b7a222594fcfe7aadc6cf72d391c53c170445) // vk_digest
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
            mstore(add(payload, 0x0400), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffefffffee9) // QC_0 = (-280)
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0420), 0x00000000000000000000000000000000162d1a72df9adb409e119e29bec8c6da) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0440), 0xceaadebfa1a1bb222e578c796ffc297c4e7d8d9249a58bf87f84e794f45a6b0d) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0460), 0x0000000000000000000000000000000017a333fb20e8a4577d5255668ba12414) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0480), 0xe7fe28b6aeec1bb73faa59ecfd83797592bafe6466c12ce3804c636c45f14467) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04a0), 0x000000000000000000000000000000000e4a609805d9bdb881ed55fd70a05a24) // fixed_comms[1].x_hi
            mstore(add(payload, 0x04c0), 0xc36d7c64d3e062f6c19fbf4a991c7f779928ab2398c665d7a070181060a0c594) // fixed_comms[1].x_lo
            mstore(add(payload, 0x04e0), 0x000000000000000000000000000000001154a12ee8adf12817bd6d0e8420f214) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0500), 0xbba7a290763aad58b39ee4279c7927ace8f7aee1a91a7cfc0675dd228ef2e727) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0520), 0x0000000000000000000000000000000000f8c38cdb81656ff0a5e6035d103ad6) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0540), 0x37d34087ce5b29fc924426a5af5373218cf8133d7aebcce9d40d105203f0964d) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0560), 0x0000000000000000000000000000000002f5587916b433154660af102552697c) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0580), 0x7dbe8426c3a1e8e6cc9efe7a2b971d3504b053a262bef8924a354f8c12572ee7) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05a0), 0x00000000000000000000000000000000185c33ed5995526efbad88ddf691a6d5) // fixed_comms[3].x_hi
            mstore(add(payload, 0x05c0), 0x1d52c8dd8718077d77c97cf25a3f2ff2554928e055c45dea9d04b05c822d61e1) // fixed_comms[3].x_lo
            mstore(add(payload, 0x05e0), 0x00000000000000000000000000000000175ada1791ba9a7acfa8e199c3194e10) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0600), 0x6c347dca7d35f05effd7cdc8454b1164e9c12c3ae68227c340bf8441999d1762) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0620), 0x00000000000000000000000000000000179ea36c7e1c9086265f3592542f1c60) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0640), 0x56d2b8b2b047770eb97909d820f7e505df7b7cc93013aacf25068dbf7979f818) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0660), 0x0000000000000000000000000000000017551471d28df654e3383da9ca028754) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0680), 0x10df06a93c8181b924f26421961ae6d897071c6d90d3ae2e5cb898a61d72d96b) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[5].x_hi
            mstore(add(payload, 0x06c0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[5].x_lo
            mstore(add(payload, 0x06e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0700), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0720), 0x000000000000000000000000000000000a9f229f666900d06c89edb90db03865) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0740), 0x583e647cb2c1fb59626651450de326e0c2cbf5f3808ff634fc253cd79b48905a) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0760), 0x0000000000000000000000000000000018a66d1ecaf389d69828911655cacb37) // fixed_comms[6].y_hi
            mstore(add(payload, 0x0780), 0x62cdfad02c01db46e37bc9e899c219cee8d69dd91693eaa7f2e1949da09d1e54) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07a0), 0x00000000000000000000000000000000118cf15084bc0ceec456e9b7d8c4fd93) // fixed_comms[7].x_hi
            mstore(add(payload, 0x07c0), 0x1fdcbb964389a3078033daa1801ded1d27b38a8cc978279300f830b2002bd116) // fixed_comms[7].x_lo
            mstore(add(payload, 0x07e0), 0x00000000000000000000000000000000001d972323399eb969fb3ab049194959) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0800), 0x323919ae8f008c76458a03160ffb2d857b17313ccb799f76ad685f060dfcce09) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0820), 0x000000000000000000000000000000000e3734c4d23883e76f9cd604d7bb07ff) // fixed_comms[8].x_hi
            mstore(add(payload, 0x0840), 0x833adc7c65e07e3bd27581ad9c452c8296995cf11db4c2f2a152e2e84aa464e7) // fixed_comms[8].x_lo
            mstore(add(payload, 0x0860), 0x000000000000000000000000000000001557ed556fcda9960c92c611f6f35bc7) // fixed_comms[8].y_hi
            mstore(add(payload, 0x0880), 0x7023dc4c7d7f4f4914307ad5c5ce1f3b0d70f2c45047782e7e020ef2be2615de) // fixed_comms[8].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08a0), 0x00000000000000000000000000000000190523fdac2185236c94b433d84e9485) // permutation_comms[0].x_hi
            mstore(add(payload, 0x08c0), 0xca70ecd774b339796dc06e565bcdd9e9588aee7fc1d172a198e7c595b56ac4a0) // permutation_comms[0].x_lo
            mstore(add(payload, 0x08e0), 0x00000000000000000000000000000000015ed5343759bd86348773dfb42da43a) // permutation_comms[0].y_hi
            mstore(add(payload, 0x0900), 0x7e93e6b35a5304be634a23cef0c52609bd1e5e0827011d41e98636c1754f857d) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0920), 0x000000000000000000000000000000000378da24572d21f3152e0f34f52c4455) // permutation_comms[1].x_hi
            mstore(add(payload, 0x0940), 0xc3894133c59ecd7ea61b8f8aeb44564eb6fc0e45d897dbc624cf83999fb9a9c5) // permutation_comms[1].x_lo
            mstore(add(payload, 0x0960), 0x000000000000000000000000000000000e4c67ce2e33832933d9792ca893a82e) // permutation_comms[1].y_hi
            mstore(add(payload, 0x0980), 0xde502564cc3f257fe6cb3dd614dd4ffc6a0738381a0f72cae4b40d8f9248e2c7) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x09a0), 0x000000000000000000000000000000000a54d9abb1c75024bb2d6b9a396ecdd7) // permutation_comms[2].x_hi
            mstore(add(payload, 0x09c0), 0x395c67de8c05e907733e2c0ef741b305b19fe7b7844bf02e0b288fe54ac81908) // permutation_comms[2].x_lo
            mstore(add(payload, 0x09e0), 0x00000000000000000000000000000000033e6a56ae9b629892c9a9dca711db4e) // permutation_comms[2].y_hi
            mstore(add(payload, 0x0a00), 0xb3f9a38a3d3918d9eec392b23b3e9128b8ddb0b008fa5db220c69a477aba904c) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0a20), 0x00000000000000000000000000000000073b1b1bb900242f289fc424e814f64f) // permutation_comms[3].x_hi
            mstore(add(payload, 0x0a40), 0xdd596340f72fe6344cd3d199a2be125cdca92af7d25657da361cd3ade6432ac5) // permutation_comms[3].x_lo
            mstore(add(payload, 0x0a60), 0x000000000000000000000000000000000edfe805b2a336abe94553a57826832f) // permutation_comms[3].y_hi
            mstore(add(payload, 0x0a80), 0xc9950d3156b6a07d7d14a2907988c7a64d5eff6bcfe30ecd98e8ac123834ff58) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0aa0), 0x000000000000000000000000000000000dd75943b228fb75e92eed847d9cc8b3) // permutation_comms[4].x_hi
            mstore(add(payload, 0x0ac0), 0x82798fb946eeacac21043ac5104d704f1b38a7978f05bc7aa5cca10ada534f69) // permutation_comms[4].x_lo
            mstore(add(payload, 0x0ae0), 0x000000000000000000000000000000000c237cf813c0191cd3a01cb99492c1d6) // permutation_comms[4].y_hi
            mstore(add(payload, 0x0b00), 0x86e1bcd1391c67961f0f0651aa21e792be5f7deb646a37371b0625a2e7f7c0b0) // permutation_comms[4].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x0b21)
        }
    }
}