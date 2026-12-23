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
            mstore(add(payload, 0x0000), 0x63853ba4b1d96e7ed24539d8a8eb65010edca434bd290cb0e99744f60cda785c) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000003) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000006) // k
            mstore(add(payload, 0x0060), 0x721df0b5dcf70753126cf0a7e97b50a53e6ead72f3fe628f03ffffff04000001) // n_inv
            mstore(add(payload, 0x0080), 0x45af6345ec055e4d14a1e27164d8fdbd2d967f4be2f951558140d032f0a9ee53) // omega
            mstore(add(payload, 0x00a0), 0x640d097461a2eeaf4e84b3cd7dc75b61db872ef3dce28e788d28c143168bba2c) // omega_inv
            mstore(add(payload, 0x00c0), 0x6f70f5e67a06fbd88f907adac98af5480e6466930923ab7811a43132b1888c36) // omega_inv_to_l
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
            mstore(add(payload, 0x0420), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffffbe) // QC_1 = (-67)
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0440), 0x000000000000000000000000000000000aa7d2ee4eaa33576a82612339ea2385) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0460), 0x09d15839ddee0a85cede0ef6432c96d73a18fc7561129d0f11c71a5377ce6e77) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0480), 0x0000000000000000000000000000000009691e0ee967995d3a9b2584083afae1) // fixed_comms[0].y_hi
            mstore(add(payload, 0x04a0), 0x210c49111ba7fb75144081cebcfc4f888b538c5dbc6a6712ce463b014c9c95e1) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04c0), 0x000000000000000000000000000000001030d0212ed019ccb0dd3fb7f5459279) // fixed_comms[1].x_hi
            mstore(add(payload, 0x04e0), 0x7c5208e5f3c5f0cc7a79a064aff4704a9cf2d59688be4a2776d5583031fa2225) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0500), 0x000000000000000000000000000000000c3c663ba5d6f8d315c404d9fc9d038f) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0520), 0x3335a419c3ebb94ce179f7003cb19dab1014cd9257e0f210f934bea603583d44) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0540), 0x000000000000000000000000000000000388f9cd5b5de714ad8223341c87f47e) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0560), 0x8120748a1ac6813cefffb105bc3c37081869051b2470a2a958eabe32b8a70151) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0580), 0x0000000000000000000000000000000008f9f2a8c4be023432eecfe9824e2830) // fixed_comms[2].y_hi
            mstore(add(payload, 0x05a0), 0xdce27d29dfc8369414cea39d245d653e63d7e1b9c02057923c92474d64af6362) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05c0), 0x00000000000000000000000000000000034855215e9ba81672fd2eaaf099001f) // fixed_comms[3].x_hi
            mstore(add(payload, 0x05e0), 0x081fe5ee24151c40f3b45e73114f11feeddd93534f7b9715d3a27667df934dfa) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0600), 0x000000000000000000000000000000000e2d3b2bd9473fbf8ee78436665ebe44) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0620), 0x8d57e220baba4c32bda3722778e8d3c7f56f79f38a2864dc52b86e0ff5ef716e) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0640), 0x000000000000000000000000000000000707fcdbe4c947f73ee3adc612a24022) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0660), 0xbd0699796d7e092cb4f978370444f10e005ef57147d63276a0d30916f0cafffe) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0680), 0x00000000000000000000000000000000160c167a93bb9196c3f66a07efa1d4f0) // fixed_comms[4].y_hi
            mstore(add(payload, 0x06a0), 0x4eda5327099ded287e166af72037728a96b7cc7689f9891718333ae75be8b7e4) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06c0), 0x0000000000000000000000000000000013a474a33293b4b74ebadcd5b9c34738) // fixed_comms[5].x_hi
            mstore(add(payload, 0x06e0), 0xa6b00c5b41966704cde2a1a184a2701a1bda4b27f7371950076f8b6d3cad9bf2) // fixed_comms[5].x_lo
            mstore(add(payload, 0x0700), 0x0000000000000000000000000000000019a306e685c9f0e8bc314e57a38ef508) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0720), 0x8289860283836d9d97f3efb0710279955ef168d90fa5aece15d10056ed0bf68f) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0740), 0x00000000000000000000000000000000109c2e23a528e2ffe326d614ce088f31) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0760), 0xa5fd4b680905f31c33c84a14b755d0f6491e94915f97bafc836cbab700657a31) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0780), 0x0000000000000000000000000000000007aefa7e7caf86484ed5dba0cefc9d55) // fixed_comms[6].y_hi
            mstore(add(payload, 0x07a0), 0x6095108f4184bc4d5efb45d8a913740ecb5d801e904100d4080bb8a76a62a9cc) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07c0), 0x0000000000000000000000000000000008bde118c393d553cd3c6e40da13f473) // fixed_comms[7].x_hi
            mstore(add(payload, 0x07e0), 0x14ba4fe567e5b454c9167eda8e88eb7d2a6f1063d6486cfd2c40faa31aa0c4a3) // fixed_comms[7].x_lo
            mstore(add(payload, 0x0800), 0x0000000000000000000000000000000011403372a394bebbb7560e4dfd6fa01b) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0820), 0x14334d0ad94c9895d3cd01724bbd5df8213dda07778a192e5b3c6d3fa1d192f0) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0840), 0x000000000000000000000000000000000a7414e59a1b32873e826013cc449e97) // fixed_comms[8].x_hi
            mstore(add(payload, 0x0860), 0xc977ac3717f3e3b85b848748209d608ad6bc8d2f1d959a14b358bf48fa8649a8) // fixed_comms[8].x_lo
            mstore(add(payload, 0x0880), 0x00000000000000000000000000000000153bdc5856751ef747baa6c902e93b42) // fixed_comms[8].y_hi
            mstore(add(payload, 0x08a0), 0xbf34f8d5ef455fb035a50b60d0a5924b3f26e38ff41a97cbdb05a2635229625f) // fixed_comms[8].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x08c1)
        }
    }
}