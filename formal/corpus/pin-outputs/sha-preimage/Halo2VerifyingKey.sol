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
            mstore(add(payload, 0x0000), 0x1396f41f98db9d8d7665b686183cb2a2e83a46aad33a397db2e206e205c3893d) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000020) // num_instances
            mstore(add(payload, 0x0040), 0x000000000000000000000000000000000000000000000000000000000000000d) // k
            mstore(add(payload, 0x0060), 0x73ea07e5ef04305c48f83e3949618af693930615dfe65c0c2007ffff00080001) // n_inv
            mstore(add(payload, 0x0080), 0x485d512737b1da3d2ccddea2972e89ed146b58bc434906ac6fdd00bfc78c8967) // omega
            mstore(add(payload, 0x00a0), 0x57e6990d4981b177d548fda262008419204f9476cecef2df68946aad325251ed) // omega_inv
            mstore(add(payload, 0x00c0), 0x587ef47ebaabb080cae9f31d0271872db7fc93ca9fe433364308f6f61fd57922) // omega_inv_to_l
            mstore(add(payload, 0x00e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // has_accumulator
            mstore(add(payload, 0x0100), 0x0000000000000000000000000000000000000000000000000000000000000000) // acc_offset
            mstore(add(payload, 0x0120), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limbs
            mstore(add(payload, 0x0140), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limb_bits
            mstore(add(payload, 0x0160), 0x9ef11d9749889d9fce144e7ea90403d1422d57d1d896342aa931cb50c2847d71) // quotient_manifest_hash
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
            mstore(add(payload, 0x0400), 0x0000000000000000000000000000000000000000000000000000000000000001) // quotient_const
            mstore(add(payload, 0x0420), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffefff00001) // quotient_const
            mstore(add(payload, 0x0440), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffe00001) // quotient_const
            mstore(add(payload, 0x0460), 0x0000000000000000000000000000000000000000000000000000000040400001) // quotient_const
            mstore(add(payload, 0x0480), 0x0000000000000000000000000000000000000000000000004000000010100000) // quotient_const
            mstore(add(payload, 0x04a0), 0x0000000000000000000000000000000000000000000000000001000000004040) // quotient_const
            mstore(add(payload, 0x04c0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000) // quotient_const
            mstore(add(payload, 0x04e0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffffff) // quotient_const
            mstore(add(payload, 0x0500), 0x0000000000000000000000000000000000000000000000000000040000000101) // quotient_const
            mstore(add(payload, 0x0520), 0x0000000000000000000000000000000000000000000000000000000404000010) // quotient_const
            mstore(add(payload, 0x0540), 0x0000000000000000000000000000000000000000000000000000000101000004) // quotient_const
            mstore(add(payload, 0x0560), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffbff00000001) // quotient_const
            mstore(add(payload, 0x0580), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffff7ff00000001) // quotient_const
            mstore(add(payload, 0x05a0), 0x0000000000000000000000000000000000000000000000000100000400000001) // quotient_const
            mstore(add(payload, 0x05c0), 0x0000000000000000000000000000000000000000000000000004000010000000) // quotient_const
            mstore(add(payload, 0x05e0), 0x0000000000000000000000000000000000000000000000004000000000010004) // quotient_const
            mstore(add(payload, 0x0600), 0x0000000000000000000000000000000000000000000000001000000000004001) // quotient_const
            mstore(add(payload, 0x0620), 0x0000000000000000000000000000000000000000000000000004400000000001) // quotient_const
            mstore(add(payload, 0x0640), 0x0000000000000000000000000000000000000000000000000000110000000000) // quotient_const
            mstore(add(payload, 0x0660), 0x0000000000000000000000000000000000000000000000000000000000100044) // quotient_const
            mstore(add(payload, 0x0680), 0x0000000000000000000000000000000000000000000000000000000000040011) // quotient_const
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000000000000000000000000000001100000000) // quotient_const
            mstore(add(payload, 0x06c0), 0x0000000000000000000000000000000000000000000000000000000044000000) // quotient_const
            mstore(add(payload, 0x06e0), 0x0000000000000000000000000000000000000000000000000000000000200000) // quotient_const
            mstore(add(payload, 0x0700), 0x0000000000000000000000000000000000000000000000000000000000000400) // quotient_const
            mstore(add(payload, 0x0720), 0x0000000000000000000000000000000000000000000000000000000000400000) // quotient_const
            mstore(add(payload, 0x0740), 0x0000000000000000000000000000000000000000000000000000000000002000) // quotient_const
            mstore(add(payload, 0x0760), 0x0000000000000000000000000000000000000000000000000000000000000004) // quotient_const
            mstore(add(payload, 0x0780), 0x0000000000000000000000000000000000000000000000000000100000000000) // quotient_const
            mstore(add(payload, 0x07a0), 0x0000000000000000000000000000000000000000000000000000000004000000) // quotient_const
            mstore(add(payload, 0x07c0), 0x0000000000000000000000000000000000000000000000000000000000000010) // quotient_const
            mstore(add(payload, 0x07e0), 0x0000000000000000000000000000000000000000000000000000000002000000) // quotient_const
            mstore(add(payload, 0x0800), 0x0000000000000000000000000000000000000000000000000000000000000800) // quotient_const
            mstore(add(payload, 0x0820), 0x0000000000000000000000000000000000000000000000000000000000000040) // quotient_const
            mstore(add(payload, 0x0840), 0x0000000000000000000000000000000000000000000000000004000000000000) // quotient_const
            mstore(add(payload, 0x0860), 0x0000000000000000000000000000000000000000000000000000000000001000) // quotient_const
            mstore(add(payload, 0x0880), 0x0000000000000000000000000000000000000000000000000000000000040000) // quotient_const
            mstore(add(payload, 0x08a0), 0x0000000000000000000000000000000000000000000000000000000000000080) // quotient_const
            mstore(add(payload, 0x08c0), 0x0000000000000000000000000000000000000000000000000000000000000008) // quotient_const
            mstore(add(payload, 0x08e0), 0x0000000000000000000000000000000000000000000000000000000000100000) // quotient_const
            mstore(add(payload, 0x0900), 0x0000000000000000000000000000000000000000000000000000000000080000) // quotient_const
            mstore(add(payload, 0x0920), 0x0000000000000000000000000000000000000000000000000000000000020000) // quotient_const
            mstore(add(payload, 0x0940), 0x0000000000000000000000000000000000000000000000000000000100000000) // quotient_const
            mstore(add(payload, 0x0960), 0x055880105ba005592008060d000b0200011b00001b00010558801058a00558c0) // quotient_program
            mstore(add(payload, 0x0980), 0x08060d000b0400011b00021b0003210001000007000158400258600358800458) // quotient_program
            mstore(add(payload, 0x09a0), 0xa00558c00658e00759000859200959a00a59c00b59e00c5a000d5a200e5a400b) // quotient_program
            mstore(add(payload, 0x09c0), 0x070000210001000007000158400258600f58801058a01158c00658e007590012) // quotient_program
            mstore(add(payload, 0x09e0), 0x59201359a01459c00b59e00c5a00155a20165a400b0800000917115a60135960) // quotient_program
            mstore(add(payload, 0x0a00), 0x18105a80055aa008060d000b0900000919115a60135ac01a1359601b10598005) // quotient_program
            mstore(add(payload, 0x0a20), 0x5aa008060d000b0a0000091c1159e0135a001d1358401e10586005588008060d) // quotient_program
            mstore(add(payload, 0x0a40), 0x000b0a0001091f115a60135ac01a1359602013598021105a80055aa008060d00) // quotient_program
            mstore(add(payload, 0x0a60), 0x0b0b000009221159e0135a001d13584019135860231058e005588008060d000b) // quotient_program
            mstore(add(payload, 0x0a80), 0x0b00011c245940255960265980275a60185ac0285ae0295b00105a80055aa008) // quotient_program
            mstore(add(payload, 0x0aa0), 0x060d000b0c0000090008105ae0115ae00d000b0c00010900081059401159400d) // quotient_program
            mstore(add(payload, 0x0ac0), 0x000b0c0001090008105b00115b000d000b0c00011c0058a00058c00059200059) // quotient_program
            mstore(add(payload, 0x0ae0), 0xa00059c0005a20005a40055aa0135b202a08060d000b0d0000191f0000000000) // quotient_program
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0b00), 0x00000000000000000000000000000000147784b87ba2009d763717c5489bd5b7) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0b20), 0x14b2bf6d4d12520257e8d2532753b35902a261c13052c12c88179e081f620dd9) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0b40), 0x0000000000000000000000000000000017f7215cac1fcf35e913bb5ad4bbf5e9) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0b60), 0x583449088f1b95203e61a84955df72e76cf1d842c518067eb9cc0053df269c35) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0b80), 0x0000000000000000000000000000000000b484a5a10ae668da456317a260165f) // fixed_comms[1].x_hi
            mstore(add(payload, 0x0ba0), 0xf05392235aea9ed3069603b7e8adf96121ac15a4d8982315f45bc2a64f1241b8) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0bc0), 0x00000000000000000000000000000000197dd829035a518631a3047d13990f3b) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0be0), 0xa93e953d1147328629387d2c575e7f6501a770e6180084ebbfa600db6518fdb3) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0c00), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0c20), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0c40), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0c60), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0c80), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[3].x_hi
            mstore(add(payload, 0x0ca0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0cc0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0ce0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0d00), 0x000000000000000000000000000000000273ac28464a28ba5321cd7a38b885e4) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0d20), 0x2967764f2c0545858dbac0021f6be118bc88199384fefc8111ffe9b63020a42a) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0d40), 0x000000000000000000000000000000000ad6ff36414b72e2c61d74241b793dfe) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0d60), 0x2b91474b6c67b41372cbceaa662eb73d07602722137f1d3fd4a33d39e39a0fd0) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0d80), 0x0000000000000000000000000000000012f4a58a04db5bfd7b9f0007a36a2087) // fixed_comms[5].x_hi
            mstore(add(payload, 0x0da0), 0xbed58d81b4ccfaff561aab2272880b8b3b6f243ff59a00afa06e29b3488030bc) // fixed_comms[5].x_lo
            mstore(add(payload, 0x0dc0), 0x0000000000000000000000000000000007d6cd2f1198b974d9b86de8aa01b63c) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0de0), 0xc812b5af715a82e089c79585c1d9cd26b32313cb0efb1b4e9e941e3e49a455a8) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0e00), 0x00000000000000000000000000000000134a70f2c4228ac879e010ad02f34d2d) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0e20), 0xe3fca67b2d333b1af506496f919f0bafc70d550de3067d441d7514d3cc582f57) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0e40), 0x0000000000000000000000000000000014f6eda80c23778d056cdda016380011) // fixed_comms[6].y_hi
            mstore(add(payload, 0x0e60), 0x54be606de82aca8387b0ef65d8fd567348e4de9df24f21be83bfddfc781169b7) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0e80), 0x0000000000000000000000000000000008dc26b4769ffb3b2e0641c3d129e3f0) // fixed_comms[7].x_hi
            mstore(add(payload, 0x0ea0), 0x80645d999767d1736ca9879eb72343c52fc6f17c31ee88b5ee9d93c7be148085) // fixed_comms[7].x_lo
            mstore(add(payload, 0x0ec0), 0x000000000000000000000000000000001686196baa9e8b5f6d4da2f36c8679ef) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0ee0), 0xfaac7f30666a464b85b960c6333cd28a413b3a1b1966276c119c26217cf71b12) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0f00), 0x000000000000000000000000000000000fda636d1971943d6531f4f83c3225a0) // fixed_comms[8].x_hi
            mstore(add(payload, 0x0f20), 0xc4bcd9da43598e12d68ea1047609006dbe496bc3ea20739ac65dc0e157722ca7) // fixed_comms[8].x_lo
            mstore(add(payload, 0x0f40), 0x0000000000000000000000000000000013dada792dfa77d7afb0185b8458d5e4) // fixed_comms[8].y_hi
            mstore(add(payload, 0x0f60), 0x8c9b8d431746061028a32197d864fc6c2d78ce1c6ed796232370341f84b4e10a) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0f80), 0x000000000000000000000000000000000f1f91a42369b172f6d79f16db684a93) // fixed_comms[9].x_hi
            mstore(add(payload, 0x0fa0), 0xb0b3b1d631c24a5572815497415b5b9ea738bfa46041681a0392cdc63d2aef8a) // fixed_comms[9].x_lo
            mstore(add(payload, 0x0fc0), 0x0000000000000000000000000000000013ecbc3c566239dc6c83460a1d930f59) // fixed_comms[9].y_hi
            mstore(add(payload, 0x0fe0), 0x6c0f045e26224ba0ab92436cdf06a4e7300e3756398a61453ca1ce9b2647e1b8) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1000), 0x0000000000000000000000000000000013c7ca74d2d8b3993a06995bdb057542) // fixed_comms[10].x_hi
            mstore(add(payload, 0x1020), 0x614b1a8e4b999c09c751cebb351cb4d4d4ea91d2e5c1b6f42b1352d730b0b19d) // fixed_comms[10].x_lo
            mstore(add(payload, 0x1040), 0x0000000000000000000000000000000014cef422abf7bbdb6ac176e20f1912eb) // fixed_comms[10].y_hi
            mstore(add(payload, 0x1060), 0x1e138b32198f360b039ec199782b066c91a71f6df16a4d10be560ef15a6a17bf) // fixed_comms[10].y_lo
            // Fixed-column commitment 11, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1080), 0x000000000000000000000000000000001741ba72ca8c6ea9c3444cbf032df856) // fixed_comms[11].x_hi
            mstore(add(payload, 0x10a0), 0x0dbb6486486101b74a0de6d6dd0f78f2de49398f902124eb0e6ada5c95d8419b) // fixed_comms[11].x_lo
            mstore(add(payload, 0x10c0), 0x0000000000000000000000000000000017daffb7642379363ab727eda51fa359) // fixed_comms[11].y_hi
            mstore(add(payload, 0x10e0), 0x6c468ff3b164458f19145a99f5a83fad4f6290519403e6a79b5190a5fff9198f) // fixed_comms[11].y_lo
            // Fixed-column commitment 12, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1100), 0x000000000000000000000000000000000371fb859d188e3746c480b78ac95c3c) // fixed_comms[12].x_hi
            mstore(add(payload, 0x1120), 0x715daad68b5dfcc4460cd526921a91011affacfbb883ff9b187d0e51c870cff1) // fixed_comms[12].x_lo
            mstore(add(payload, 0x1140), 0x00000000000000000000000000000000140e50ef3a1984a65080daf0282a2b20) // fixed_comms[12].y_hi
            mstore(add(payload, 0x1160), 0x50291ce9f0becef0cd33e661c4cc6ba45a18e9f87507eff5730d8c15a8311f84) // fixed_comms[12].y_lo
            // Fixed-column commitment 13, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1180), 0x0000000000000000000000000000000007ba2a01b942b8649706aecf42ed03f0) // fixed_comms[13].x_hi
            mstore(add(payload, 0x11a0), 0x945713e39519a1fd96eb48d67b5a8a2164a90fdec5b64e95c0cf196fa9677185) // fixed_comms[13].x_lo
            mstore(add(payload, 0x11c0), 0x00000000000000000000000000000000009d8e97a6415405e008225a57fe6786) // fixed_comms[13].y_hi
            mstore(add(payload, 0x11e0), 0x8202dbfd2438ea832369147bb7db3efaf57afac852abf2d2732c993c89342c35) // fixed_comms[13].y_lo
            // Fixed-column commitment 14, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1200), 0x00000000000000000000000000000000032af76d08c0b68f7a32a0e6008e8c64) // fixed_comms[14].x_hi
            mstore(add(payload, 0x1220), 0xb45368631df7f1a31bce25c55845d5b65e07bfd69bcfaaddaede4e5d387ce87e) // fixed_comms[14].x_lo
            mstore(add(payload, 0x1240), 0x0000000000000000000000000000000005e5198a8c5c18c28d084ffdc54c9dd2) // fixed_comms[14].y_hi
            mstore(add(payload, 0x1260), 0x944b70cc61651e9be88b08d0044f41b9e6f2993c5993e782c656a692b9085fbd) // fixed_comms[14].y_lo
            // Fixed-column commitment 15, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1280), 0x000000000000000000000000000000000e9040784be0b852ffa2b7fcac8e6f71) // fixed_comms[15].x_hi
            mstore(add(payload, 0x12a0), 0x9c4fafcb7797abb2526e0c097a569cf8e012b666adb1b1500328e83b59a8a065) // fixed_comms[15].x_lo
            mstore(add(payload, 0x12c0), 0x000000000000000000000000000000000f4e54012f37346a2adc47a96453d936) // fixed_comms[15].y_hi
            mstore(add(payload, 0x12e0), 0xd1cbba19ffd293fd54c79d410bc5d48a7743009ee26fc6a0e4190b48dec20551) // fixed_comms[15].y_lo
            // Fixed-column commitment 16, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1300), 0x000000000000000000000000000000000273ac28464a28ba5321cd7a38b885e4) // fixed_comms[16].x_hi
            mstore(add(payload, 0x1320), 0x2967764f2c0545858dbac0021f6be118bc88199384fefc8111ffe9b63020a42a) // fixed_comms[16].x_lo
            mstore(add(payload, 0x1340), 0x000000000000000000000000000000000f2a12b3f83473b784fe339227d26ed9) // fixed_comms[16].y_hi
            mstore(add(payload, 0x1360), 0x38e60439871d5eabf46503f690823ee7174bd8dc9dd4e2bfe55bc2c61c659adb) // fixed_comms[16].y_lo
            // Fixed-column commitment 17, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1380), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[17].x_hi
            mstore(add(payload, 0x13a0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[17].x_lo
            mstore(add(payload, 0x13c0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[17].y_hi
            mstore(add(payload, 0x13e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[17].y_lo
            // Fixed-column commitment 18, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1400), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[18].x_hi
            mstore(add(payload, 0x1420), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[18].x_lo
            mstore(add(payload, 0x1440), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[18].y_hi
            mstore(add(payload, 0x1460), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[18].y_lo
            // Fixed-column commitment 19, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1480), 0x00000000000000000000000000000000122ab3ef20ce40b01177be34edc85d37) // fixed_comms[19].x_hi
            mstore(add(payload, 0x14a0), 0x5f34e655052351714c773932b471a79f9dcd999df1306505c982fa981f882f33) // fixed_comms[19].x_lo
            mstore(add(payload, 0x14c0), 0x0000000000000000000000000000000005af64c18cbe6b3cc6fcff31019a986a) // fixed_comms[19].y_hi
            mstore(add(payload, 0x14e0), 0xd5bf5ee1e24c300aef70e39e50e1cc37527627c31b3bdb4d6be5d1517a5b3a1d) // fixed_comms[19].y_lo
            // Fixed-column commitment 20, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1500), 0x0000000000000000000000000000000015e0cc0bcbea3a3674da7adf8b49abbd) // fixed_comms[20].x_hi
            mstore(add(payload, 0x1520), 0xc69a20545b016096ef7461849c95a73cd938b4838e4b5689be427fb093f7dab4) // fixed_comms[20].x_lo
            mstore(add(payload, 0x1540), 0x000000000000000000000000000000000926f3d9da6d949f9fa146962b5577c4) // fixed_comms[20].y_hi
            mstore(add(payload, 0x1560), 0xb41a8bd901f41efb24d7204ffa6379a575a0eda3d33420633b3cfa7817c87f2a) // fixed_comms[20].y_lo
            // Fixed-column commitment 21, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1580), 0x00000000000000000000000000000000003b7b93e5f01604d469577ec5bebee7) // fixed_comms[21].x_hi
            mstore(add(payload, 0x15a0), 0x39dd1e462dd2c658e165488b74b4d44ac37b477d3213ecb7e04d430a75f0ea7c) // fixed_comms[21].x_lo
            mstore(add(payload, 0x15c0), 0x0000000000000000000000000000000017787428f0c86917e811f6fb83203956) // fixed_comms[21].y_hi
            mstore(add(payload, 0x15e0), 0x1d4b32ca79e729c1e2c1078e091d549cb6f239b81bcf242291bf0ff93d365292) // fixed_comms[21].y_lo
            // Fixed-column commitment 22, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1600), 0x0000000000000000000000000000000009f47f2748620762304beb155f2bacc9) // fixed_comms[22].x_hi
            mstore(add(payload, 0x1620), 0xf6fc0465f621de7c5cf0517bd60e91920fa28842d4dd7285decfca8e07177434) // fixed_comms[22].x_lo
            mstore(add(payload, 0x1640), 0x000000000000000000000000000000000be192311311791de50b348d84a7cfab) // fixed_comms[22].y_hi
            mstore(add(payload, 0x1660), 0x3c0768edb3f0c546d5611bb46c9acfa09a814c75c0b2832a959076ebd8a6a869) // fixed_comms[22].y_lo
            // Fixed-column commitment 23, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1680), 0x0000000000000000000000000000000010f891bd37bd6849b5705343132fbc74) // fixed_comms[23].x_hi
            mstore(add(payload, 0x16a0), 0xe97044934b50f4f2ee788bd805245dcc58c2a1220c79aef80fb79e53c830fb8f) // fixed_comms[23].x_lo
            mstore(add(payload, 0x16c0), 0x00000000000000000000000000000000094d1f94406c14fa3cae9eea1053c80f) // fixed_comms[23].y_hi
            mstore(add(payload, 0x16e0), 0x8dd3351afd23b18249dd2e93e4918c28da1c81a03166e60b506c63313813f853) // fixed_comms[23].y_lo
            // Fixed-column commitment 24, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1700), 0x000000000000000000000000000000000090c486dd3cd87c9b117842bd81d8d1) // fixed_comms[24].x_hi
            mstore(add(payload, 0x1720), 0x5932dfe954a2ad7e132ce9b50703259e8fdcc91bd5dd725b230b257f919bfe7f) // fixed_comms[24].x_lo
            mstore(add(payload, 0x1740), 0x0000000000000000000000000000000003ebeca843b7e5fe48d0a404d418a2b9) // fixed_comms[24].y_hi
            mstore(add(payload, 0x1760), 0xc0da1432033119ca364a9adc293d332a4a661f95dd4a2d5bb3020c86b28786c6) // fixed_comms[24].y_lo
            // Fixed-column commitment 25, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1780), 0x0000000000000000000000000000000010ec1e47cfc50192a63c697d31b47750) // fixed_comms[25].x_hi
            mstore(add(payload, 0x17a0), 0x1296d5b4114f672ce25491d324b614100749b104932c6de55d492d5899f1b12e) // fixed_comms[25].x_lo
            mstore(add(payload, 0x17c0), 0x00000000000000000000000000000000148eb00a31b91a4004b367e4304eabf5) // fixed_comms[25].y_hi
            mstore(add(payload, 0x17e0), 0xe975eacc93ecc6f7de150434ca1dc90de23a5e78dd66456ca10fc3d881c79f99) // fixed_comms[25].y_lo
            // Fixed-column commitment 26, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1800), 0x0000000000000000000000000000000015ee478c7cffc8f794677d0294a9efef) // fixed_comms[26].x_hi
            mstore(add(payload, 0x1820), 0x2450de3e8f3282f8db128287549aaf809d49b33e53d48ec54d61612ec9d6e498) // fixed_comms[26].x_lo
            mstore(add(payload, 0x1840), 0x00000000000000000000000000000000007121a6c60a5aa12f7b370f952f5d47) // fixed_comms[26].y_hi
            mstore(add(payload, 0x1860), 0x34d2e68b63acac36d120d79d7b6cc3abe4aa61f7a20324fcd5d40ffab81816c8) // fixed_comms[26].y_lo
            // Fixed-column commitment 27, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1880), 0x0000000000000000000000000000000019f4d2bc7b41e0d06e51b3bad88c4dc5) // fixed_comms[27].x_hi
            mstore(add(payload, 0x18a0), 0x996e665cd4a68e587368daf7b55e73a1e044a7dfcd8060ad5e101331a3b3384d) // fixed_comms[27].x_lo
            mstore(add(payload, 0x18c0), 0x00000000000000000000000000000000074cd72b0e888526c7401c2612276be6) // fixed_comms[27].y_hi
            mstore(add(payload, 0x18e0), 0xbaa3f68993dc67f0df1068ac9461a3a047a23518a0b44520af8277b14d952eee) // fixed_comms[27].y_lo
            // Fixed-column commitment 28, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1900), 0x000000000000000000000000000000000ad6c8e5d3db12190455416c5ac70802) // fixed_comms[28].x_hi
            mstore(add(payload, 0x1920), 0x3d012f468d16d24fa5b74e442cba8f275ab0a78186fdcfc3f466cd19347778b5) // fixed_comms[28].x_lo
            mstore(add(payload, 0x1940), 0x000000000000000000000000000000000de7a0be2b7e7b297aeee5f115b776f8) // fixed_comms[28].y_hi
            mstore(add(payload, 0x1960), 0x63c43bfe22c94108737f51d4c45c10e427e6e1a402a7422065735f8e98df05eb) // fixed_comms[28].y_lo
            // Fixed-column commitment 29, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1980), 0x0000000000000000000000000000000018a23aa120ab48322badd07293a3f8f3) // fixed_comms[29].x_hi
            mstore(add(payload, 0x19a0), 0x634e0ff7b24be5b4644a67692d85fbbe39403b15540d3a97d93bde5ef815f0be) // fixed_comms[29].x_lo
            mstore(add(payload, 0x19c0), 0x0000000000000000000000000000000006c3ba0804f50b57b49a7854f45f95c1) // fixed_comms[29].y_hi
            mstore(add(payload, 0x19e0), 0x26e5d83ecf05aa68cb56f666d13c24a6ba5242f1b35505a59003cc94bf294be9) // fixed_comms[29].y_lo
            // Fixed-column commitment 30, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1a00), 0x0000000000000000000000000000000011ea49bc2a1111b292dd9fbd7ae4a60a) // fixed_comms[30].x_hi
            mstore(add(payload, 0x1a20), 0x2073630f27bc327c9a5a1f44d4b81ecf18b4de90d113bfacbd321523e98849a4) // fixed_comms[30].x_lo
            mstore(add(payload, 0x1a40), 0x0000000000000000000000000000000019d1790c69879f0b4529a7016856db05) // fixed_comms[30].y_hi
            mstore(add(payload, 0x1a60), 0x3b30e541a600b5e3ebe27968e559196fcff89fb8ab016f9eed791f035229ed35) // fixed_comms[30].y_lo
            // Fixed-column commitment 31, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1a80), 0x000000000000000000000000000000000a6ba8dfdd148e95264869e11b835cd8) // fixed_comms[31].x_hi
            mstore(add(payload, 0x1aa0), 0xedc490e3f0af05f0992d0f567cee4f4148b1630682f8557f78d74d34417035f3) // fixed_comms[31].x_lo
            mstore(add(payload, 0x1ac0), 0x000000000000000000000000000000000584c29deb19f1280dd5c5c0653dc554) // fixed_comms[31].y_hi
            mstore(add(payload, 0x1ae0), 0xd5006e6407f39a3589229524bf861e5405bdc62e6ca854040e8255cae0465b06) // fixed_comms[31].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1b00), 0x00000000000000000000000000000000162a7da60aae4af7c8efd632a3431565) // permutation_comms[0].x_hi
            mstore(add(payload, 0x1b20), 0xc99f323f0580e82f40d5d866a3786c092a749e22d10beb36d5e58c4dd2168e21) // permutation_comms[0].x_lo
            mstore(add(payload, 0x1b40), 0x0000000000000000000000000000000004dd9238a2eaff370e039b882a45750a) // permutation_comms[0].y_hi
            mstore(add(payload, 0x1b60), 0x672e466a2c715a8028f0a6d320f2125095fc6630dae7eb188830a1e57fc1f6ed) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1b80), 0x000000000000000000000000000000001071e3d954bf52c14968b5afb9b1c4aa) // permutation_comms[1].x_hi
            mstore(add(payload, 0x1ba0), 0x964c064eeba80d9737ec89e1fc60b81e88ef149922a20141fafd494831af0406) // permutation_comms[1].x_lo
            mstore(add(payload, 0x1bc0), 0x0000000000000000000000000000000013d65064ab68bfd086cf96812cce42ef) // permutation_comms[1].y_hi
            mstore(add(payload, 0x1be0), 0xf03b69c56af36927a388c5bad9a24778c2aeefbd4ea43f508e8ab83873cb2084) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1c00), 0x000000000000000000000000000000000f36e20a44d04703024feeb8d394707d) // permutation_comms[2].x_hi
            mstore(add(payload, 0x1c20), 0xb3402d9c602ec1963139b159370de3117b9b55e42b9f0313634f6b607522b8e3) // permutation_comms[2].x_lo
            mstore(add(payload, 0x1c40), 0x0000000000000000000000000000000002cec9c4f6517e2488f8bd5ffa9a4cbf) // permutation_comms[2].y_hi
            mstore(add(payload, 0x1c60), 0x7a5dcaa09fb90d8ab15de419ee67c6757f676b8e2250190193913d0c398f2885) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1c80), 0x00000000000000000000000000000000112772d6ef3c1c501840090d77e7cc07) // permutation_comms[3].x_hi
            mstore(add(payload, 0x1ca0), 0xd4cd90abd081fbe2bad095a91fb835f30a602a446da67424d748878c1244700c) // permutation_comms[3].x_lo
            mstore(add(payload, 0x1cc0), 0x0000000000000000000000000000000001f27542c62bd6f5285676e95e6c9130) // permutation_comms[3].y_hi
            mstore(add(payload, 0x1ce0), 0xe4b556b4108d0fda383f3b420d64131d145b401ca56df7d9fed70cc8ca606b98) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1d00), 0x00000000000000000000000000000000048e53033a8e7383cde0fd0e51f725e1) // permutation_comms[4].x_hi
            mstore(add(payload, 0x1d20), 0xdbd746e8dce2b79c387691b1b17e5a4a264293ec37bb445482531ee3efd55bad) // permutation_comms[4].x_lo
            mstore(add(payload, 0x1d40), 0x0000000000000000000000000000000000416da815d3d89813f46d0aeec91679) // permutation_comms[4].y_hi
            mstore(add(payload, 0x1d60), 0x38fade91cf213d8d3603d523f773df0968c5db63170ed14d6c2b5780bf7e32c2) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1d80), 0x0000000000000000000000000000000001fd9e9914973f8c4db5da0cb78bd702) // permutation_comms[5].x_hi
            mstore(add(payload, 0x1da0), 0x7683cacac13b9ac25d15d4b92b98cfd4ae4860a0d3b07bd218fc585801e2447b) // permutation_comms[5].x_lo
            mstore(add(payload, 0x1dc0), 0x00000000000000000000000000000000157b2955453ee6eddde9d07b68db5694) // permutation_comms[5].y_hi
            mstore(add(payload, 0x1de0), 0xf544dd2ee0f6d6ee5a51abad4710e71f5fef12e7a601da1c4a0bdfd7fb59ed2b) // permutation_comms[5].y_lo
            // Permutation commitment 6, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1e00), 0x00000000000000000000000000000000124eda5fd162904f0dcccbd27758b3a4) // permutation_comms[6].x_hi
            mstore(add(payload, 0x1e20), 0x44665d36c1ca8b89be7b001dfcee9580128f658dd8698847db0776894f671ba5) // permutation_comms[6].x_lo
            mstore(add(payload, 0x1e40), 0x0000000000000000000000000000000006b996c259c4f9a16537008883be9a3f) // permutation_comms[6].y_hi
            mstore(add(payload, 0x1e60), 0x1c751bfd1d83b6757cc6b39cefb188e8e6d86de8f73620d5e4a61ec07ec06d4d) // permutation_comms[6].y_lo
            // Permutation commitment 7, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1e80), 0x0000000000000000000000000000000012902d6da8f1f9054f676fa1bea32d77) // permutation_comms[7].x_hi
            mstore(add(payload, 0x1ea0), 0xd323f8c6eb4f51ae693d117e8b908b6a4036d80b413b2058b66ca1dc1d2c56c0) // permutation_comms[7].x_lo
            mstore(add(payload, 0x1ec0), 0x000000000000000000000000000000000ef4e3b894281fa1df30578a083a2c1c) // permutation_comms[7].y_hi
            mstore(add(payload, 0x1ee0), 0x62080048c3c36de9a6176f3a4d119d3d8a43132b7b1fad63b76016b66d751417) // permutation_comms[7].y_lo
            // Permutation commitment 8, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1f00), 0x00000000000000000000000000000000004e92a41f1ae7c8ed8bb09bb501bf75) // permutation_comms[8].x_hi
            mstore(add(payload, 0x1f20), 0x3adba7db5d91e562c5019e3810b960f4e90fb9d20507d56c8457d9b5ead0a3a9) // permutation_comms[8].x_lo
            mstore(add(payload, 0x1f40), 0x0000000000000000000000000000000017e34679395671b5c455ee83d06b8fc2) // permutation_comms[8].y_hi
            mstore(add(payload, 0x1f60), 0xa1f2d362938ad8a11b6d41f707954f59c9447fbf77ce235dd8783d02b16206a4) // permutation_comms[8].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x1f81)
        }
    }
}