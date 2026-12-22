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
            mstore(add(payload, 0x0000), 0x0b43becf085278752d7d5c7739bbb07063d326e7e316ffcca51d76f200988372) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000025) // num_instances
            mstore(add(payload, 0x0040), 0x000000000000000000000000000000000000000000000000000000000000000f) // k
            mstore(add(payload, 0x0060), 0x73ecbf77daf72a0d38a971945991c4c1a3b2fc87b7f85c024801ffff00020001) // n_inv
            mstore(add(payload, 0x0080), 0x3291357ee558b50d483405417a0cbe39c8d5f51db3f32699fbd047e11279bb6e) // omega
            mstore(add(payload, 0x00a0), 0x28e112deab701fe9d40407303f881fa4e05594bb9c30ac0692f8f71fe150df15) // omega_inv
            mstore(add(payload, 0x00c0), 0x2d81596dda5e65d78aa2fbc9a41187afb2125a3ed8061f1633d09f0c1577c836) // omega_inv_to_l
            mstore(add(payload, 0x00e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // has_accumulator
            mstore(add(payload, 0x0100), 0x0000000000000000000000000000000000000000000000000000000000000000) // acc_offset
            mstore(add(payload, 0x0120), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limbs
            mstore(add(payload, 0x0140), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limb_bits
            mstore(add(payload, 0x0160), 0x270b61d6ab06e1dcb180dbfa85d022b53fd918f40c106ac66fe0f1c0efaef247) // quotient_manifest_hash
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
            mstore(add(payload, 0x0420), 0x0000000000000000000000000000000000000000000000000000040000000000) // quotient_const
            mstore(add(payload, 0x0440), 0x0000000000000000000000000000000000000000000000000000000000100000) // quotient_const
            mstore(add(payload, 0x0460), 0x0000000000000000000000000000000000000000000000000000000000000002) // quotient_const
            mstore(add(payload, 0x0480), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffefff00001) // quotient_const
            mstore(add(payload, 0x04a0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffe00001) // quotient_const
            mstore(add(payload, 0x04c0), 0x0000000000000000000000000000000000000000000000000000000040400001) // quotient_const
            mstore(add(payload, 0x04e0), 0x0000000000000000000000000000000000000000000000004000000010100000) // quotient_const
            mstore(add(payload, 0x0500), 0x0000000000000000000000000000000000000000000000000001000000004040) // quotient_const
            mstore(add(payload, 0x0520), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000) // quotient_const
            mstore(add(payload, 0x0540), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffffff) // quotient_const
            mstore(add(payload, 0x0560), 0x0000000000000000000000000000000000000000000000000000040000000101) // quotient_const
            mstore(add(payload, 0x0580), 0x0000000000000000000000000000000000000000000000000000000404000010) // quotient_const
            mstore(add(payload, 0x05a0), 0x0000000000000000000000000000000000000000000000000000000101000004) // quotient_const
            mstore(add(payload, 0x05c0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffbff00000001) // quotient_const
            mstore(add(payload, 0x05e0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffff7ff00000001) // quotient_const
            mstore(add(payload, 0x0600), 0x0000000000000000000000000000000000000000000000000100000400000001) // quotient_const
            mstore(add(payload, 0x0620), 0x0000000000000000000000000000000000000000000000000004000010000000) // quotient_const
            mstore(add(payload, 0x0640), 0x0000000000000000000000000000000000000000000000004000000000010004) // quotient_const
            mstore(add(payload, 0x0660), 0x0000000000000000000000000000000000000000000000001000000000004001) // quotient_const
            mstore(add(payload, 0x0680), 0x0000000000000000000000000000000000000000000000000004400000000001) // quotient_const
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000000000000000000000000000110000000000) // quotient_const
            mstore(add(payload, 0x06c0), 0x0000000000000000000000000000000000000000000000000000000000100044) // quotient_const
            mstore(add(payload, 0x06e0), 0x0000000000000000000000000000000000000000000000000000000000040011) // quotient_const
            mstore(add(payload, 0x0700), 0x0000000000000000000000000000000000000000000000000000001100000000) // quotient_const
            mstore(add(payload, 0x0720), 0x0000000000000000000000000000000000000000000000000000000044000000) // quotient_const
            mstore(add(payload, 0x0740), 0x0000000000000000000000000000000000000000000000000000000000200000) // quotient_const
            mstore(add(payload, 0x0760), 0x0000000000000000000000000000000000000000000000000000000000000400) // quotient_const
            mstore(add(payload, 0x0780), 0x0000000000000000000000000000000000000000000000000000000000400000) // quotient_const
            mstore(add(payload, 0x07a0), 0x0000000000000000000000000000000000000000000000000000000000002000) // quotient_const
            mstore(add(payload, 0x07c0), 0x0000000000000000000000000000000000000000000000000000000000000004) // quotient_const
            mstore(add(payload, 0x07e0), 0x0000000000000000000000000000000000000000000000000000100000000000) // quotient_const
            mstore(add(payload, 0x0800), 0x0000000000000000000000000000000000000000000000000000000004000000) // quotient_const
            mstore(add(payload, 0x0820), 0x0000000000000000000000000000000000000000000000000000000000000010) // quotient_const
            mstore(add(payload, 0x0840), 0x0000000000000000000000000000000000000000000000000000000002000000) // quotient_const
            mstore(add(payload, 0x0860), 0x0000000000000000000000000000000000000000000000000000000000000800) // quotient_const
            mstore(add(payload, 0x0880), 0x0000000000000000000000000000000000000000000000000000000000000040) // quotient_const
            mstore(add(payload, 0x08a0), 0x0000000000000000000000000000000000000000000000000004000000000000) // quotient_const
            mstore(add(payload, 0x08c0), 0x0000000000000000000000000000000000000000000000000000000000001000) // quotient_const
            mstore(add(payload, 0x08e0), 0x0000000000000000000000000000000000000000000000000000000000040000) // quotient_const
            mstore(add(payload, 0x0900), 0x0000000000000000000000000000000000000000000000000000000000000080) // quotient_const
            mstore(add(payload, 0x0920), 0x0000000000000000000000000000000000000000000000000000000000000008) // quotient_const
            mstore(add(payload, 0x0940), 0x0000000000000000000000000000000000000000000000000000000000080000) // quotient_const
            mstore(add(payload, 0x0960), 0x0000000000000000000000000000000000000000000000000000000000020000) // quotient_const
            mstore(add(payload, 0x0980), 0x0000000000000000000000000000000000000000000000000000000100000000) // quotient_const
            mstore(add(payload, 0x09a0), 0x0000000000000000000000000000000000000000000000010000000000000000) // quotient_const
            mstore(add(payload, 0x09c0), 0x000000000000000000000000000000000011231950b75fc4402da1732fc9bebf) // quotient_const
            mstore(add(payload, 0x09e0), 0x00000000000000000000000000000000002da1732fc9bebf0000000000000000) // quotient_const
            mstore(add(payload, 0x0a00), 0x00000000000000000000000000000000002edce6af48a03bbfd25e8cd0364141) // quotient_const
            mstore(add(payload, 0x0a20), 0x73eda753299d7d483339d80809a1d804f603d6a46ebde47f5b42e65e937d7a01) // quotient_const
            mstore(add(payload, 0x0a40), 0x0000000000000000000000000000000000400000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0a60), 0x00176e7357a4501ddfe92f46682322167ff50f881e0828bc1b1544ec43bde0b5) // quotient_const
            mstore(add(payload, 0x0a80), 0x0000000000000000000000000000000000000000000004000000000000000000) // quotient_const
            mstore(add(payload, 0x0aa0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfdffffffff00000001) // quotient_const
            mstore(add(payload, 0x0ac0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffefffffc01) // quotient_const
            mstore(add(payload, 0x0ae0), 0x73eda753299d7d483339d80809a1d80553bda402fffe57feffffffff00000001) // quotient_const
            mstore(add(payload, 0x0b00), 0x73eda753299d7d483339d80809a1d805538ec71c50b5bbc3402da1722fb9c3d6) // quotient_const
            mstore(add(payload, 0x0b20), 0x73eda753299d7d483339d80809a1d805537da402fffe5bfeffffffff00000002) // quotient_const
            mstore(add(payload, 0x0b40), 0x000000000000000000000000000000000011231950b75fc4402da1732fc9c3d4) // quotient_const
            mstore(add(payload, 0x0b60), 0x00000000000000000000000000000000002da1732fc9c3d4448c6542dd7f1100) // quotient_const
            mstore(add(payload, 0x0b80), 0x00000000000000000000000000000000001d885c2e3670c4f6b36e3256c914e6) // quotient_const
            mstore(add(payload, 0x0ba0), 0x1824b159acc5056f998c4fefecbc4ff4133394e0af4be83dbfd25e8ed036413f) // quotient_const
            mstore(add(payload, 0x0bc0), 0x0000000000000000000000000000000100000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0be0), 0x0000000000000001000000000000000000000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0c00), 0x73eda753299d7d483339d80809a1d80453bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x0c20), 0x73eda753299d7d473339d80809a1d80553bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x0c40), 0x5bc8f5f97cd877d899ad88181ce58811408a0f2250b273c1402da1702fc9bec2) // quotient_const
            mstore(add(payload, 0x0c60), 0x000000000000000000000000000000014551231950b75fc4402da1732fc9bebf) // quotient_const
            mstore(add(payload, 0x0c80), 0x00000000000000014551231950b75fc4402da1732fc9bebf0000000000000000) // quotient_const
            mstore(add(payload, 0x0ca0), 0x4551231950b75fc4402da1732fc9bec04551231950b75fc4402da1732fc9bebf) // quotient_const
            mstore(add(payload, 0x0cc0), 0x00000000000000000000000000000000000fe7a5d1387e47805b42e65f937d7e) // quotient_const
            mstore(add(payload, 0x0ce0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfc1231950a75fc4004) // quotient_const
            mstore(add(payload, 0x0d00), 0x00000000000000000000000000000000000000000000000000000001000003d1) // quotient_const
            mstore(add(payload, 0x0d20), 0x0000000000000000000000000000000000000001000003d10000000000000000) // quotient_const
            mstore(add(payload, 0x0d40), 0x00000000000000000000000000000000fffffffffffffffffffffffefffffc2f) // quotient_const
            mstore(add(payload, 0x0d60), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bf6ffffffff00000001) // quotient_const
            mstore(add(payload, 0x0d80), 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000000fffffc2d) // quotient_const
            mstore(add(payload, 0x0da0), 0x5bc8f5f97cd877d899ad88181ce5880ffb38ec08fffb13fcfffffffe000003d4) // quotient_const
            mstore(add(payload, 0x0dc0), 0x000000000000000000000001000003d100000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0de0), 0x0000000000000000000000000000000000000001000003d100000002000007a2) // quotient_const
            mstore(add(payload, 0x0e00), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfaffffffff00000001) // quotient_const
            mstore(add(payload, 0x0e20), 0x00000002000007b3fffffffefffffc2cfffffffbfffff0bafffff860fff17acb) // quotient_const
            mstore(add(payload, 0x0e40), 0x0000000000000000000000000000000000000000000000020000000000000000) // quotient_const
            mstore(add(payload, 0x0e60), 0x73eda753299d7d483339d80809a1d80453bda402fffe5bff00000000000003d2) // quotient_const
            mstore(add(payload, 0x0e80), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffdfffffc30) // quotient_const
            mstore(add(payload, 0x0ea0), 0x73eda753299d7d483339d80809a1d80553bda401fffe582dffffffff00000001) // quotient_const
            mstore(add(payload, 0x0ec0), 0x00000000000000000000000000000000000000000000000000000002000007a2) // quotient_const
            mstore(add(payload, 0x0ee0), 0x0000000000000000000000000000000000000002000007a20000000000000000) // quotient_const
            mstore(add(payload, 0x0f00), 0x545d38788dda046a0fe4d228ed064369a05a25fa9448f3b15b871febcf27ff86) // quotient_const
            mstore(add(payload, 0x0f20), 0x0000000000000000000000000000000200000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0f40), 0x0000000000000002000000000000000000000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0f60), 0x73eda753299d7d483339d80709a1d43453bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x0f80), 0x00000002000007b3fffffffefffffc2dfffffffbfffff0bafffff85ffff17700) // quotient_const
            mstore(add(payload, 0x0fa0), 0x6c81e9d23a9f09d9a9712218d9c2935ef8deddf4944c3bb35b871feccf27fbb9) // quotient_const
            mstore(add(payload, 0x0fc0), 0x0000000400000f67fffffffdfffff85afffffff7ffffe175fffff0c1ffe2f5a5) // quotient_const
            mstore(add(payload, 0x0fe0), 0x0000000000000000000000000000000000000000000000000000000000000006) // quotient_const
            mstore(add(payload, 0x1000), 0x0000000000000000000000000000000000000000000000060000000000000000) // quotient_const
            mstore(add(payload, 0x1020), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfcffffffff00000001) // quotient_const
            mstore(add(payload, 0x1040), 0x0000000000000000000000000000000000000000000000000000000000000003) // quotient_const
            mstore(add(payload, 0x1060), 0x00000000000000000000000000000000000000000000000000000006000016e6) // quotient_const
            mstore(add(payload, 0x1080), 0x0000000000000000000000000000000000000000000000000000000300000b73) // quotient_const
            mstore(add(payload, 0x10a0), 0x0000000000000000000000000000000000000006000016e60000000000000000) // quotient_const
            mstore(add(payload, 0x10c0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffcfffff85f) // quotient_const
            mstore(add(payload, 0x10e0), 0x73eda753299d7d483339d80809a1d80553bda400fffe545cffffffff00000001) // quotient_const
            mstore(add(payload, 0x1100), 0x34ccc99df2168b8bec8fcc49d06aaecdecf6a7f228938b63b70e3fd89e4fff1a) // quotient_const
            mstore(add(payload, 0x1120), 0x0000000000000000000000000000000600000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x1140), 0x0000000000000006000000000000000000000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x1160), 0x73eda753299d7d483339d80809a1d80353bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x1180), 0x73eda753299d7d463339d80809a1d80553bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x11a0), 0x0000000000000000000000000000000300000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x11c0), 0x00000000000000000000000300000b7300000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x11e0), 0x73eda753299d7d483339d80609a1d06353bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x1200), 0x00000002000007abfffffffefffffc2cfffffffbfffff0bafffff860fff17ad4) // quotient_const
            mstore(add(payload, 0x1220), 0x545d38788dda046a0fe4d228ed064369a05a25fa9448f3b15b871febcf27ff8f) // quotient_const
            mstore(add(payload, 0x1240), 0x0573801076c005742008060d000b0200010574a01074c01073a0090111750013) // quotient_program
            mstore(add(payload, 0x1260), 0x73600210740009011174e0137340021073e00d030608060d000b0300000574a0) // quotient_program
            mstore(add(payload, 0x1280), 0x1074c009011175001373600210740009011174e0137340021073e00d03060806) // quotient_program
            mstore(add(payload, 0x12a0), 0x0d000b0400000573801073a00573c008060d000b0400011b00001b0001210001) // quotient_program
            mstore(add(payload, 0x12c0), 0x000007000473400573600673800773a00873c00973e00a74000b74200c74a00d) // quotient_program
            mstore(add(payload, 0x12e0), 0x74c00e74e00f75001075201175400b0700002100010000070004734005736012) // quotient_program
            mstore(add(payload, 0x1300), 0x73801373a01473c00973e00a74001574201674a01774c00e74e00f7500187520) // quotient_program
            mstore(add(payload, 0x1320), 0x1975400b080000091a1175601374601b1075800575a008060d000b090000091c) // quotient_program
            mstore(add(payload, 0x1340), 0x1175601375c01d1374601e1074800575a008060d000b0a0000091f1174e01375) // quotient_program
            mstore(add(payload, 0x1360), 0x00201373402110736005738008060d000b0a000109221175601375c01d137460) // quotient_program
            mstore(add(payload, 0x1380), 0x23137480241075800575a008060d000b0b000009251174e0137500201373401c) // quotient_program
            mstore(add(payload, 0x13a0), 0x137360261073e005738008060d000b0b00011c2774402874602974800275601b) // quotient_program
            mstore(add(payload, 0x13c0), 0x75c02a75e02b76001075800575a008060d000b0c00000900081075e01175e00d) // quotient_program
            mstore(add(payload, 0x13e0), 0x000b0c00010900081074401174400d000b0c00010900081076001176000d000b) // quotient_program
            mstore(add(payload, 0x1400), 0x0c00011c0073a00073c00074200074a00074c00075200075400575a01376202c) // quotient_program
            mstore(add(payload, 0x1420), 0x08060d000b0d00000573401173e0150008734074002d736073e02d736075202e) // quotient_program
            mstore(add(payload, 0x1440), 0x738074202e738075202f73a074002e73a074202f73a075202e0573401373602d) // quotient_program
            mstore(add(payload, 0x1460), 0x060573e01374002d060573c01374402d08060575400d300806092e0806057600) // quotient_program
            mstore(add(payload, 0x1480), 0x0c310d3208060d000b0e000021023301000007100073402d73601b73803473a0) // quotient_program
            mstore(add(payload, 0x14a0), 0x0973c00073e02d74001b74203574403674603774803475203875403975800073) // quotient_program
            mstore(add(payload, 0x14c0), 0x4073e02d734074001b7340742034734075202d736073e01b7360740034736074) // quotient_program
            mstore(add(payload, 0x14e0), 0x203a736075201b738073e034738074003a738074203b738075203473a073e03a) // quotient_program
            mstore(add(payload, 0x1500), 0x73a074003b73a074203c73a075200b0e000121023d01000006100073402d7360) // quotient_program
            mstore(add(payload, 0x1520), 0x3e73803f73a00973c00073e02d74003e74203574404074604174803f75204275) // quotient_program
            mstore(add(payload, 0x1540), 0x4000734073e02d734074003e734074203f734075202d736073e03e736074003f) // quotient_program
            mstore(add(payload, 0x1560), 0x7360742043736075203e738073e03f73807400437380742044738075203f73a0) // quotient_program
            mstore(add(payload, 0x1580), 0x73e04373a074004473a074204573a075200b0e00010573400c3e0573600c3e0d) // quotient_program
            mstore(add(payload, 0x15a0), 0x2d060573c01374402d08060575400d300806094608060576000c470d3208060d) // quotient_program
            mstore(add(payload, 0x15c0), 0x000b0f00001b00020573401173e0150007734074002d736073e02d7360752048) // quotient_program
            mstore(add(payload, 0x15e0), 0x7380742048738075204973a074004873a07420490573401373602d060573e013) // quotient_program
            mstore(add(payload, 0x1600), 0x74002d060573c01374402d08060575400d4a0806094808060576000c4b0d3e08) // quotient_program
            mstore(add(payload, 0x1620), 0x060d000b10000021024c01000006100073402d73603e73803f73a00973c00073) // quotient_program
            mstore(add(payload, 0x1640), 0xe02d74003e74203574404074604174803f75204d754000734073e02d73407400) // quotient_program
            mstore(add(payload, 0x1660), 0x3e734074203f734075202d736073e03e736074003f7360742048736075203e73) // quotient_program
            mstore(add(payload, 0x1680), 0x8073e03f73807400487380742049738075203f73a073e04873a074004973a074) // quotient_program
            mstore(add(payload, 0x16a0), 0x204e73a075200b1000010573400c3e0573600c3e0d2d060573c01374402d0806) // quotient_program
            mstore(add(payload, 0x16c0), 0x0575400d4a0806094f08060576000c500d3e08060d000b1100001b0003210375) // quotient_program
            mstore(add(payload, 0x16e0), 0x8051000000080d0973403573600973c00373e052740035744053754040760009) // quotient_program
            mstore(add(payload, 0x1700), 0x734073c0357340744035736073c05473607480547380746055738074805473a0) // quotient_program
            mstore(add(payload, 0x1720), 0x74405573a074600073e073e05273e07400567400752048742074205774207520) // quotient_program
            mstore(add(payload, 0x1740), 0x0d000b1200002103758058010000061a0973403573604073804173a00973c003) // quotient_program
            mstore(add(payload, 0x1760), 0x73e05274005974203574404074604174805a75204d754009734073c035734074) // quotient_program
            mstore(add(payload, 0x1780), 0x404073407460417340748035736073c040736074404173607460547360748040) // quotient_program
            mstore(add(payload, 0x17a0), 0x738073c04173807440547380746055738074804173a073c05473a074405573a0) // quotient_program
            mstore(add(payload, 0x17c0), 0x74605b73a074800073e073e05273e074005973e074205a73e075203e74007400) // quotient_program
            mstore(add(payload, 0x17e0), 0x5a740074205674007520487420742057742075204e752075200d000b12000121) // quotient_program
            mstore(add(payload, 0x1800), 0x0375805c00000009120973403573600974c00074e02d75005375400075803575) // quotient_program
            mstore(add(payload, 0x1820), 0xe04076000073c075800973e074c00073e074e02d73e075003573e075e0487400) // quotient_program
            mstore(add(payload, 0x1840), 0x74a035740074c02d740074e054740075c049742074a0547420756048742075a0) // quotient_program
            mstore(add(payload, 0x1860), 0x55742075c02d744075804875007520557520756049752075a054752075e00d00) // quotient_program
            mstore(add(payload, 0x1880), 0x0b130000210375805d0000000e240973403573604073804173a03f74a00974c0) // quotient_program
            mstore(add(payload, 0x18a0), 0x0074e02d75004d75404075600075803e75a04175c03575e00073c075803f73e0) // quotient_program
            mstore(add(payload, 0x18c0), 0x74a00973e074c00073e074e02d73e075004073e075603e73e075a04173e075c0) // quotient_program
            mstore(add(payload, 0x18e0), 0x3573e075e048740074a035740074c02d740074e03e7400750041740075603f74) // quotient_program
            mstore(add(payload, 0x1900), 0x0075a054740075c040740075e049742074a040742074c03e742074e03f742075) // quotient_program
            mstore(add(payload, 0x1920), 0x00547420756048742075a055742075c041742075e02d744075803e746075803f) // quotient_program
            mstore(add(payload, 0x1940), 0x748075804e74a075204174c075203f74e0752048750075205575207560497520) // quotient_program
            mstore(add(payload, 0x1960), 0x75a05b752075c054752075e00d000b130001210375805e000000080d5f734060) // quotient_program
            mstore(add(payload, 0x1980), 0x73600a73c00a73e0617400617440537540407600627340734060734073606373) // quotient_program
            mstore(add(payload, 0x19a0), 0x6073a0647380738065738073a00a73c073e06173c074006173e0744066740074) // quotient_program
            mstore(add(payload, 0x19c0), 0x8066742074606774207480667440752067746075200d000b1400002103758068) // quotient_program
            mstore(add(payload, 0x19e0), 0x010000061a5f73406073606973806a73a00a73c00a73e06174006b7420617440) // quotient_program
            mstore(add(payload, 0x1a00), 0x6b74606c74806c75204d75406273407340607340736069734073806a734073a0) // quotient_program
            mstore(add(payload, 0x1a20), 0x6d736073606a7360738063736073a0647380738065738073a06e73a073a00a73) // quotient_program
            mstore(add(payload, 0x1a40), 0xc073e06173c074006b73c074206c73c075206173e074406b73e074606c73e074) // quotient_program
            mstore(add(payload, 0x1a60), 0x806b740074406c7400746066740074806c742074406674207460677420748066) // quotient_program
            mstore(add(payload, 0x1a80), 0x7440752067746075206f748075200d000b14000121037580700000000a050073) // quotient_program
            mstore(add(payload, 0x1aa0), 0x402d73600073c00a73e06174002d74400074e02d75005375404076000973e073) // quotient_program
            mstore(add(payload, 0x1ac0), 0xe06173e074006674007520547420742067742075200d000b1500002103758071) // quotient_program
            mstore(add(payload, 0x1ae0), 0x0100000a0a0073402d73603e73803f73a00073c00a73e06174006b74202d7440) // quotient_program
            mstore(add(payload, 0x1b00), 0x3e74603f74803f74a00074e02d75006c75204d75403e75a00973e073e06173e0) // quotient_program
            mstore(add(payload, 0x1b20), 0x74006b73e074206c73e0752040740074006c7400742066740075205474207420) // quotient_program
            mstore(add(payload, 0x1b40), 0x67742075205b752075200d000b150001191f0000000000000000000000000000) // quotient_program
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1b60), 0x000000000000000000000000000000000faa08f43ed4e9334f917ce5f83117fe) // fixed_comms[0].x_hi
            mstore(add(payload, 0x1b80), 0x3c4cbae1f29262ada13419fe54e7a0b5db98f1f4c1bc83a2649b9987e2ae3be8) // fixed_comms[0].x_lo
            mstore(add(payload, 0x1ba0), 0x0000000000000000000000000000000006a18d759603011b08a70f4e0dcd5db3) // fixed_comms[0].y_hi
            mstore(add(payload, 0x1bc0), 0x867bbe065443296a337b233975d4d37d12f3975e28db81867ba0b0f902208f61) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1be0), 0x000000000000000000000000000000000cf88e956e3fefb9cb2a5cfd492e8d97) // fixed_comms[1].x_hi
            mstore(add(payload, 0x1c00), 0xe684efdfd5c0d7b3d7f02433b5dec15e36590914fec29b5f75cd1a23235104e8) // fixed_comms[1].x_lo
            mstore(add(payload, 0x1c20), 0x000000000000000000000000000000001911170659c56f00c48ca08a616d5540) // fixed_comms[1].y_hi
            mstore(add(payload, 0x1c40), 0x62e4609c95b69056137870bb7a6589ea1a989c9c0ebf2a3d0cbdaa03b3dc7afe) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1c60), 0x000000000000000000000000000000000f918eb1eeb6061e44c871f6b1cbc3b1) // fixed_comms[2].x_hi
            mstore(add(payload, 0x1c80), 0xf288bd7bb9633e56f4f82006c3e5ae08a679a61d9f7e974746c2404cf443451f) // fixed_comms[2].x_lo
            mstore(add(payload, 0x1ca0), 0x0000000000000000000000000000000011df17b9365ed5d9a97cf07851ceab8c) // fixed_comms[2].y_hi
            mstore(add(payload, 0x1cc0), 0x17f9140b631153be63928303abcf08a2729f3899b247b4a7da4b25d4bad37f5e) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1ce0), 0x0000000000000000000000000000000019889e6265738fb87e83528886e7a430) // fixed_comms[3].x_hi
            mstore(add(payload, 0x1d00), 0xf4e546c91197f0f848055532d571dab69794ba00e009f2d322e81cffd6946c62) // fixed_comms[3].x_lo
            mstore(add(payload, 0x1d20), 0x0000000000000000000000000000000015157a97a03baba504195f130951d864) // fixed_comms[3].y_hi
            mstore(add(payload, 0x1d40), 0xb3b32f71d4d868e9a135cffb5b5386c2ff73f0b79974576725ba731e6714fc12) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1d60), 0x0000000000000000000000000000000014e92e1ab9c37e94b0435c904c054a25) // fixed_comms[4].x_hi
            mstore(add(payload, 0x1d80), 0x56a82d870d2f6ef2976c03ac2783fa68031381ea4611bfc11c639c0b72f0a50a) // fixed_comms[4].x_lo
            mstore(add(payload, 0x1da0), 0x000000000000000000000000000000001683c934922b08003ae2a02169957de0) // fixed_comms[4].y_hi
            mstore(add(payload, 0x1dc0), 0x9ceca17ab2c9af08bac40d48957a2b713f98266fc239a71f2f23338928b6e8b9) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1de0), 0x00000000000000000000000000000000121c1f0bf4dfb8e11ac3c1120003ad6c) // fixed_comms[5].x_hi
            mstore(add(payload, 0x1e00), 0x00f60c583f19b963f206c652f5bc0ecf520807906c3364b6c2c7be59816c100e) // fixed_comms[5].x_lo
            mstore(add(payload, 0x1e20), 0x000000000000000000000000000000000b0694acc5d9d48318688baa0a8ecc71) // fixed_comms[5].y_hi
            mstore(add(payload, 0x1e40), 0xc992e5e0da2e4db636bd72614f961ff26a0b619cc6aac0efe1ca93bf27110da2) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1e60), 0x00000000000000000000000000000000043a5dd69f5f3c427fe5d715f89f00f4) // fixed_comms[6].x_hi
            mstore(add(payload, 0x1e80), 0xc440a9c5920fddfb572e6f6354ca6c34ea5f4cd6697f26d422a8d75471b2cc11) // fixed_comms[6].x_lo
            mstore(add(payload, 0x1ea0), 0x0000000000000000000000000000000008ed6fc09ce405cd12ec790d62b60f57) // fixed_comms[6].y_hi
            mstore(add(payload, 0x1ec0), 0x07b8a616218f8822f48f09998299831444cb4e566c8f298ef08e16bfff75eb6f) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1ee0), 0x000000000000000000000000000000000503e0bf38e34f86d8ba397e7b2ce1b1) // fixed_comms[7].x_hi
            mstore(add(payload, 0x1f00), 0x8c225dff49687e4dcc9f7bd21dfec563f91a0c95e91a0201d40cad07bcaaabbb) // fixed_comms[7].x_lo
            mstore(add(payload, 0x1f20), 0x0000000000000000000000000000000012cd6e01b7a43ca203a15d3bcc186f68) // fixed_comms[7].y_hi
            mstore(add(payload, 0x1f40), 0x85b874f6184f7c3f14ff37afa5d6fa6b379e79b9768ebc4e37ae545a3cde64d6) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1f60), 0x0000000000000000000000000000000006279ae6df8afdfa73fa4a4c9d66aa1a) // fixed_comms[8].x_hi
            mstore(add(payload, 0x1f80), 0xe46c5196161a593787b78d7fef58ff0a31f6751044e7257664c8f7fd09ee1582) // fixed_comms[8].x_lo
            mstore(add(payload, 0x1fa0), 0x000000000000000000000000000000000b88116a3c404e2426f59bc6afa716f4) // fixed_comms[8].y_hi
            mstore(add(payload, 0x1fc0), 0x99fcd8d67ef58d9bb771b486400eb2b20345e7de44256d2e2fd99857642af281) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1fe0), 0x00000000000000000000000000000000043ebd3e56f8c7b79eaf59f6629fd3da) // fixed_comms[9].x_hi
            mstore(add(payload, 0x2000), 0xd73d0ce33c97ff9979da8419f108c6c8c3ad5c9231b02b1addd2a934cb0eb1a5) // fixed_comms[9].x_lo
            mstore(add(payload, 0x2020), 0x00000000000000000000000000000000075c5b59b0f3d96307ca1ba022a8d5cb) // fixed_comms[9].y_hi
            mstore(add(payload, 0x2040), 0xaaa10753d8ab5fa694b3ddc3ace1adf554db53b4365c41d2fa2656aa87ddf8aa) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2060), 0x0000000000000000000000000000000002f419f02291a088c14968c2cebd8eb3) // fixed_comms[10].x_hi
            mstore(add(payload, 0x2080), 0xee72f0f14376de631ec3dc8211f653f1b078f9f2dbef6b8ca00860422765b06c) // fixed_comms[10].x_lo
            mstore(add(payload, 0x20a0), 0x000000000000000000000000000000000740a7e616e1add566d030137ab7d351) // fixed_comms[10].y_hi
            mstore(add(payload, 0x20c0), 0x64a3f6cbd7ca5d2d708f6a5eef607dc2346888278204da8f9e460717f8e6fcf6) // fixed_comms[10].y_lo
            // Fixed-column commitment 11, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x20e0), 0x000000000000000000000000000000000b71d5c7b3d534e3eefa5154abc64f7e) // fixed_comms[11].x_hi
            mstore(add(payload, 0x2100), 0x500d3765521b53ae8ab6dfafc2421a2262982023e7d3f5946eb6bfdf6858f903) // fixed_comms[11].x_lo
            mstore(add(payload, 0x2120), 0x000000000000000000000000000000000c2119692c5a14f201e2cd1824a99d60) // fixed_comms[11].y_hi
            mstore(add(payload, 0x2140), 0xe9858ababb4e760ade0acb19b9ce6abf9f6e86ccf941b5a3cd5dbe631c8044f7) // fixed_comms[11].y_lo
            // Fixed-column commitment 12, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2160), 0x000000000000000000000000000000000bef976e6dc0ab5bce553105031bfbe3) // fixed_comms[12].x_hi
            mstore(add(payload, 0x2180), 0x7691b91e47c912dd260c6ab7e8fcfd333fd3486f3953792a93227d0e07ed691b) // fixed_comms[12].x_lo
            mstore(add(payload, 0x21a0), 0x0000000000000000000000000000000012525543c64b7b5a17023d5378449903) // fixed_comms[12].y_hi
            mstore(add(payload, 0x21c0), 0x0ab479abe1964a3a00003581563d0a26d3e6344868a0a3cfb23a72837543db65) // fixed_comms[12].y_lo
            // Fixed-column commitment 13, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x21e0), 0x0000000000000000000000000000000013bf47b5c6c8b50c43ebe13f14439e1e) // fixed_comms[13].x_hi
            mstore(add(payload, 0x2200), 0xf932677d8879a7eff1ebfd790b68a63f0316f19b2855d36ddcfc6b7447fadf93) // fixed_comms[13].x_lo
            mstore(add(payload, 0x2220), 0x000000000000000000000000000000000f59694c07343e622a4724d0e5f9751d) // fixed_comms[13].y_hi
            mstore(add(payload, 0x2240), 0x2c1b54704264ad23cc7b052d3821c5d6c63b4e51dcde4920fba0cfbe7d846051) // fixed_comms[13].y_lo
            // Fixed-column commitment 14, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2260), 0x00000000000000000000000000000000118624155fc69584138ff81ac38619e9) // fixed_comms[14].x_hi
            mstore(add(payload, 0x2280), 0xdeb887af240a828c02b5d49b5a81838ab148ce9d02c35e1f22aa08d1fd49e24c) // fixed_comms[14].x_lo
            mstore(add(payload, 0x22a0), 0x000000000000000000000000000000000623c4f69579f6307986684b1346be83) // fixed_comms[14].y_hi
            mstore(add(payload, 0x22c0), 0xdb2985e1e38330cc53196ca6c6effc3c1ff11327c32216c9e7460d700b701ac1) // fixed_comms[14].y_lo
            // Fixed-column commitment 15, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x22e0), 0x00000000000000000000000000000000001cbf37186e231d0724bacc06ab77e7) // fixed_comms[15].x_hi
            mstore(add(payload, 0x2300), 0xde927a9c81da9c0c9279a6358f295cbd7e13bf3794f7ba4ddd6bea8b7e88d06a) // fixed_comms[15].x_lo
            mstore(add(payload, 0x2320), 0x0000000000000000000000000000000016245b02f5b497ae22d94441f73b724a) // fixed_comms[15].y_hi
            mstore(add(payload, 0x2340), 0xb444316747422ee8004400789ff50380da36b40b1313ca438e506ca563a11563) // fixed_comms[15].y_lo
            // Fixed-column commitment 16, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2360), 0x00000000000000000000000000000000092b8e8cc3c174ae628d48a0c0d84914) // fixed_comms[16].x_hi
            mstore(add(payload, 0x2380), 0x2ea47140616e2e7ad30c50c64a6f6eaf91f66c91ab8e2dfebf62ba4d0fd5b222) // fixed_comms[16].x_lo
            mstore(add(payload, 0x23a0), 0x0000000000000000000000000000000016a7765aec4064c35ce9d200588f4efa) // fixed_comms[16].y_hi
            mstore(add(payload, 0x23c0), 0x153293fb48e27b1bce7d3a439c4b26bf467ff4c8c45d768ba3b088eeb8b05319) // fixed_comms[16].y_lo
            // Fixed-column commitment 17, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x23e0), 0x000000000000000000000000000000000f428d152516add0f1e5b898ed8a6693) // fixed_comms[17].x_hi
            mstore(add(payload, 0x2400), 0x70ab3461bee1b064c2085a421a82014b2a0a8e328894efb1e50b31d4ac9b076c) // fixed_comms[17].x_lo
            mstore(add(payload, 0x2420), 0x0000000000000000000000000000000018d713f301af2ae3aa0c3528b75d5162) // fixed_comms[17].y_hi
            mstore(add(payload, 0x2440), 0x0c185edffca5e668709e3062a12da0c8a5250feb3d07f9408661ccdbe3e6d329) // fixed_comms[17].y_lo
            // Fixed-column commitment 18, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2460), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[18].x_hi
            mstore(add(payload, 0x2480), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[18].x_lo
            mstore(add(payload, 0x24a0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[18].y_hi
            mstore(add(payload, 0x24c0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[18].y_lo
            // Fixed-column commitment 19, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x24e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[19].x_hi
            mstore(add(payload, 0x2500), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[19].x_lo
            mstore(add(payload, 0x2520), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[19].y_hi
            mstore(add(payload, 0x2540), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[19].y_lo
            // Fixed-column commitment 20, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2560), 0x0000000000000000000000000000000000951dcac97b27c3a16f955102c6400a) // fixed_comms[20].x_hi
            mstore(add(payload, 0x2580), 0xbd20a957d4fc24d8231d16eb6fe00e8ea45df556e474e1736551f678271b3466) // fixed_comms[20].x_lo
            mstore(add(payload, 0x25a0), 0x00000000000000000000000000000000126e8aa3714009b39ce6361ecb9ff478) // fixed_comms[20].y_hi
            mstore(add(payload, 0x25c0), 0xb550b25318758030f0204e7132fefa56be69b57329816f2a149097e5e1f95dbf) // fixed_comms[20].y_lo
            // Fixed-column commitment 21, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x25e0), 0x00000000000000000000000000000000041ce824ad8f35f2ae16d1459dda1540) // fixed_comms[21].x_hi
            mstore(add(payload, 0x2600), 0x1819576d54f3ca97866f08e5d6204e4e92d72f8f46f7c425bdc1f62845e0b9e0) // fixed_comms[21].x_lo
            mstore(add(payload, 0x2620), 0x0000000000000000000000000000000001017dd22c9e139006e92a90b135804b) // fixed_comms[21].y_hi
            mstore(add(payload, 0x2640), 0xb7a0078d4264e340e1e783fa651866910bcdcbdcf5a5bc81b29d6ef20bd033f4) // fixed_comms[21].y_lo
            // Fixed-column commitment 22, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2660), 0x00000000000000000000000000000000178d32b4831f75cb80704e0ec3654b0d) // fixed_comms[22].x_hi
            mstore(add(payload, 0x2680), 0x1c4b92f9751ebd2d66fbbbef06f2d4a6fd080c3a238eb6a78b865c949da2fc9d) // fixed_comms[22].x_lo
            mstore(add(payload, 0x26a0), 0x0000000000000000000000000000000006343033ed3f72bd952e10775baaea3c) // fixed_comms[22].y_hi
            mstore(add(payload, 0x26c0), 0x79150397680a79d749f869aa2b40422327f5c993747b2fa374e7d961344cf16d) // fixed_comms[22].y_lo
            // Fixed-column commitment 23, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x26e0), 0x00000000000000000000000000000000063bdd4a7b2569aa6ae14f18fc5451c4) // fixed_comms[23].x_hi
            mstore(add(payload, 0x2700), 0x84b546e641075ca0bed69cbcf061cf64fcdfcd08dad36bcffa264a9985fc128b) // fixed_comms[23].x_lo
            mstore(add(payload, 0x2720), 0x000000000000000000000000000000000e5d4b6f3f0b81b4ea7231f43bf4da88) // fixed_comms[23].y_hi
            mstore(add(payload, 0x2740), 0x60c4c25f2d0b389c6fad26347dd18da5bfedc4e2c1674ef217b46f1067ec00b1) // fixed_comms[23].y_lo
            // Fixed-column commitment 24, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2760), 0x00000000000000000000000000000000048e81727db6d39cd99599127e306b1b) // fixed_comms[24].x_hi
            mstore(add(payload, 0x2780), 0x87dae2608aa1a6850d8dc4da629f713586593e2a1cfdd2e862c3108e5f020a22) // fixed_comms[24].x_lo
            mstore(add(payload, 0x27a0), 0x000000000000000000000000000000000781eb225db00b4109ddfa64b813d94f) // fixed_comms[24].y_hi
            mstore(add(payload, 0x27c0), 0x54be184a8d798f1801d90ca56b8180b1c4e89f9b7a66df9c78692f440634d6f2) // fixed_comms[24].y_lo
            // Fixed-column commitment 25, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x27e0), 0x0000000000000000000000000000000010f955d79f3842985c755d46f3d5f411) // fixed_comms[25].x_hi
            mstore(add(payload, 0x2800), 0xe945ceefdb50321ae1df050338566ecff71dbf5536ec517deb58f5b2abce417c) // fixed_comms[25].x_lo
            mstore(add(payload, 0x2820), 0x0000000000000000000000000000000005b676ce4270bcb44e81a93b6b32484f) // fixed_comms[25].y_hi
            mstore(add(payload, 0x2840), 0x70cc46c44aa2add917a70b48785248b5c038dc76ecfb679b169153112dbdbf5a) // fixed_comms[25].y_lo
            // Fixed-column commitment 26, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2860), 0x0000000000000000000000000000000002459cd3c864c61dc4dff53e00e4f763) // fixed_comms[26].x_hi
            mstore(add(payload, 0x2880), 0x6ad74123dc42ec67232cf76ad11c5fc8ffb75361b799eebb1c1d88aef02383a1) // fixed_comms[26].x_lo
            mstore(add(payload, 0x28a0), 0x000000000000000000000000000000000925a355de085203692ff3a957b441bc) // fixed_comms[26].y_hi
            mstore(add(payload, 0x28c0), 0x7f3974d2c0b17a6436cfde955e5a20cfa59421a720ede9a4e67c322488870b0a) // fixed_comms[26].y_lo
            // Fixed-column commitment 27, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x28e0), 0x000000000000000000000000000000000c3b0a83f03a84318fc239cd89ede59d) // fixed_comms[27].x_hi
            mstore(add(payload, 0x2900), 0x25f464f3c0b6f0c5e92fbd203c88a3fe90cf70d572cbad8173b2ee3f7d59b130) // fixed_comms[27].x_lo
            mstore(add(payload, 0x2920), 0x00000000000000000000000000000000140f4eb61788a364d46bfa4f6401cd64) // fixed_comms[27].y_hi
            mstore(add(payload, 0x2940), 0x12f0e60ea08c7699122854582444fb4339a09290ff1d836aa28d3a59cb39503c) // fixed_comms[27].y_lo
            // Fixed-column commitment 28, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2960), 0x000000000000000000000000000000000050d8c13566ab1ea620a58ff2bce7d5) // fixed_comms[28].x_hi
            mstore(add(payload, 0x2980), 0x1eabcaa80671f9a5e24597b0352edd0370665b88a08573c5f753691f8f46690e) // fixed_comms[28].x_lo
            mstore(add(payload, 0x29a0), 0x000000000000000000000000000000000b3d32d4553e15ba2bcfa5250a37706a) // fixed_comms[28].y_hi
            mstore(add(payload, 0x29c0), 0xf5f50e8c30fb2c47d5019d240d3a3d77e9fa6608815ff7c62dcd68249309e208) // fixed_comms[28].y_lo
            // Fixed-column commitment 29, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x29e0), 0x000000000000000000000000000000000635069a8b425639fd53baf6e7694498) // fixed_comms[29].x_hi
            mstore(add(payload, 0x2a00), 0xe19a77d1b1c28c5c0d781e960bfa8cd748de0c30efae320083f54f41e4c080b3) // fixed_comms[29].x_lo
            mstore(add(payload, 0x2a20), 0x0000000000000000000000000000000016993b1810c0ce98076216ab385f45cf) // fixed_comms[29].y_hi
            mstore(add(payload, 0x2a40), 0xcf7647f8a9a6034760a761f1998ed16b5e460a98798bb865f05b44552b1e9b8c) // fixed_comms[29].y_lo
            // Fixed-column commitment 30, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2a60), 0x0000000000000000000000000000000002e7a6beffe455a45644bc19d42a8250) // fixed_comms[30].x_hi
            mstore(add(payload, 0x2a80), 0x21a5b38508ab5cb6590b064346e36128728aa89d0aec50c256cb1fa87a61e430) // fixed_comms[30].x_lo
            mstore(add(payload, 0x2aa0), 0x00000000000000000000000000000000138c369d8f5eaf2e63cbeddea0efcc18) // fixed_comms[30].y_hi
            mstore(add(payload, 0x2ac0), 0x4f72a9652c8d5ede3b1ca4008f82c04e6b7902d74948cfd705c80f70cd9c7cc2) // fixed_comms[30].y_lo
            // Fixed-column commitment 31, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2ae0), 0x000000000000000000000000000000000800331f4849f35d3898942c8395bc4d) // fixed_comms[31].x_hi
            mstore(add(payload, 0x2b00), 0x9c20017d3edaf83cb13ab43543baada89b8139b632612202b3a383ae8fcf904e) // fixed_comms[31].x_lo
            mstore(add(payload, 0x2b20), 0x0000000000000000000000000000000015c2d6237c7ea467bdfdd5e88db9a876) // fixed_comms[31].y_hi
            mstore(add(payload, 0x2b40), 0x7b5fad27ad2fae26062dadc492d5d179681aa7957e3a39b7aa72870e1e1f5dce) // fixed_comms[31].y_lo
            // Fixed-column commitment 32, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2b60), 0x000000000000000000000000000000000694da46f46b5b84eed28b6ae310dbbc) // fixed_comms[32].x_hi
            mstore(add(payload, 0x2b80), 0x3c9892bf2ac2b96683ee230d767b3dcc0b637a282b4f2dcf12615e1a09a9669d) // fixed_comms[32].x_lo
            mstore(add(payload, 0x2ba0), 0x000000000000000000000000000000000bc78abf4f66296da685b15959319d03) // fixed_comms[32].y_hi
            mstore(add(payload, 0x2bc0), 0x72d2bd369f0d6b03e92a1d8f27c624799f6b86a58cbb73232762cf4d050a8258) // fixed_comms[32].y_lo
            // Fixed-column commitment 33, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2be0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[33].x_hi
            mstore(add(payload, 0x2c00), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[33].x_lo
            mstore(add(payload, 0x2c20), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[33].y_hi
            mstore(add(payload, 0x2c40), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[33].y_lo
            // Fixed-column commitment 34, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2c60), 0x000000000000000000000000000000000f1f4c66e19e892d9396f5985e88503a) // fixed_comms[34].x_hi
            mstore(add(payload, 0x2c80), 0xb0d05501582bd5328187e5330f8ab657002739cda3aedfe3a2e9d1f47123f4fd) // fixed_comms[34].x_lo
            mstore(add(payload, 0x2ca0), 0x000000000000000000000000000000000b4976904c1152703361db807025359e) // fixed_comms[34].y_hi
            mstore(add(payload, 0x2cc0), 0xe3131258123490687a22279f3f07f48d397e42440c698e7df14f260dd864ff08) // fixed_comms[34].y_lo
            // Fixed-column commitment 35, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2ce0), 0x000000000000000000000000000000000c430b0e337efd91c9b3568b04c0491e) // fixed_comms[35].x_hi
            mstore(add(payload, 0x2d00), 0x617baeda627e0bb1a5bfdbf0b0ae97fd638ef39a4e2a1a00d19fd13dc8fc7dc8) // fixed_comms[35].x_lo
            mstore(add(payload, 0x2d20), 0x000000000000000000000000000000000e2dba1b39841e25e3063f1deca69ee3) // fixed_comms[35].y_hi
            mstore(add(payload, 0x2d40), 0x0cb63eddbd827346321359ef56bf55e46f4fc9c596579dff8d906585ea9d5717) // fixed_comms[35].y_lo
            // Fixed-column commitment 36, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2d60), 0x0000000000000000000000000000000000173f1d31656f0515033b8b3123cd6a) // fixed_comms[36].x_hi
            mstore(add(payload, 0x2d80), 0x0b981c59d897998a96d00e3cd604d271319c28a5c47b50ea04a21dcf762159b5) // fixed_comms[36].x_lo
            mstore(add(payload, 0x2da0), 0x000000000000000000000000000000000a4fb53be365bd6c724324a21b519e82) // fixed_comms[36].y_hi
            mstore(add(payload, 0x2dc0), 0x32e1b2bef784b4fa5465decb9433aaafeeef4d262c848c509dbef716e5985333) // fixed_comms[36].y_lo
            // Fixed-column commitment 37, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2de0), 0x000000000000000000000000000000000a3e7be2367915b3750db043d9019220) // fixed_comms[37].x_hi
            mstore(add(payload, 0x2e00), 0xd24030770058b62f1709bfba250ad285a81b6d48480a36425f1db201c974972b) // fixed_comms[37].x_lo
            mstore(add(payload, 0x2e20), 0x0000000000000000000000000000000001d3227e218138508f77762745f2274e) // fixed_comms[37].y_hi
            mstore(add(payload, 0x2e40), 0xb13adc6aa1bcf8e8353543fc9c3b4839c6ac829b49e4ccd99771fb33c4bfba55) // fixed_comms[37].y_lo
            // Fixed-column commitment 38, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2e60), 0x0000000000000000000000000000000012caef93337538031cb4e4872af32c2c) // fixed_comms[38].x_hi
            mstore(add(payload, 0x2e80), 0x915aaba48f429519ad9ebb12bca671ba8ed38e9248c2cf47fb2f7554b2b4147f) // fixed_comms[38].x_lo
            mstore(add(payload, 0x2ea0), 0x00000000000000000000000000000000101b34b2e36e8231ca3d1eabb722f676) // fixed_comms[38].y_hi
            mstore(add(payload, 0x2ec0), 0x44d61d3161463b19e16cc0704861ce854b026923fd98f96bc10e5cf8abc00e58) // fixed_comms[38].y_lo
            // Fixed-column commitment 39, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2ee0), 0x000000000000000000000000000000001184cc1f6600085b8beffe165946e96e) // fixed_comms[39].x_hi
            mstore(add(payload, 0x2f00), 0xb16e2d4cd268b872c468be71117c0a16df42167c6fe977f59c7bed750f5080cc) // fixed_comms[39].x_lo
            mstore(add(payload, 0x2f20), 0x0000000000000000000000000000000004629417ec49267a36a876c474b1082e) // fixed_comms[39].y_hi
            mstore(add(payload, 0x2f40), 0xc857495418856c37efe908c49ba34d1b7d5d0e5915dc18612795988c7389d628) // fixed_comms[39].y_lo
            // Fixed-column commitment 40, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2f60), 0x000000000000000000000000000000000961668aabf956846d0a490f95fbc66c) // fixed_comms[40].x_hi
            mstore(add(payload, 0x2f80), 0xa31288bce9b4335e496f549052cedc8775080fe54c5827c7eac5ee6062a0d290) // fixed_comms[40].x_lo
            mstore(add(payload, 0x2fa0), 0x000000000000000000000000000000000eaa2920e9bdaf323e36dd78a1ca5c52) // fixed_comms[40].y_hi
            mstore(add(payload, 0x2fc0), 0x68d02b568a14e9121a48312f56e619673ee5030ebd42b93b0610841be7854a30) // fixed_comms[40].y_lo
            // Fixed-column commitment 41, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2fe0), 0x000000000000000000000000000000000870bfb05ee13fb1c87414146a7f2854) // fixed_comms[41].x_hi
            mstore(add(payload, 0x3000), 0xe6157fa167b77d29898e44dc49507f896d9be8b22a14ab1a657737c93f319e2b) // fixed_comms[41].x_lo
            mstore(add(payload, 0x3020), 0x0000000000000000000000000000000010ed54dd81402cb05cef7b23665bd80e) // fixed_comms[41].y_hi
            mstore(add(payload, 0x3040), 0xec202c6ab7e1d257e0c803488574cf2aa9eecf28ddce00a0e04d73227c737d76) // fixed_comms[41].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3060), 0x000000000000000000000000000000000a6221f70dc64ee9af63bd26858c2c5e) // permutation_comms[0].x_hi
            mstore(add(payload, 0x3080), 0xfc549befccf5bc2d17f0b5397e1928273c5ea8be0e13e5624892be023c0aa517) // permutation_comms[0].x_lo
            mstore(add(payload, 0x30a0), 0x000000000000000000000000000000000fb1ca7f9659be118e506dcb391b729c) // permutation_comms[0].y_hi
            mstore(add(payload, 0x30c0), 0x6977605ae438153a0fddd22ac6a1812854d350ce3c2739217243e3697c0d074b) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x30e0), 0x0000000000000000000000000000000019d5a38861d51c1fb5fbc8311dc1fdaf) // permutation_comms[1].x_hi
            mstore(add(payload, 0x3100), 0xebad1469d6521aa83881bba0e1e921679a3cd9c334369c76955d854c38e108fd) // permutation_comms[1].x_lo
            mstore(add(payload, 0x3120), 0x0000000000000000000000000000000018075ce2b1779299381677b7fcc2cbc6) // permutation_comms[1].y_hi
            mstore(add(payload, 0x3140), 0x55767496bb647ce5494ed8ab8304e323823d593debbe1c785a089a8d431e7635) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3160), 0x0000000000000000000000000000000016bb6bf2e963387f8b3fdcc9bd5b3a7a) // permutation_comms[2].x_hi
            mstore(add(payload, 0x3180), 0xdcaa104a62b16ec48f97060d4423480f0b4f8f5ea1049ab144a00142fca625ea) // permutation_comms[2].x_lo
            mstore(add(payload, 0x31a0), 0x000000000000000000000000000000000fef9f533bfff4974fe51ed78a58c8dd) // permutation_comms[2].y_hi
            mstore(add(payload, 0x31c0), 0x67f0acc089e84bc4ff912c593e131ca33b786bb0536082b815f6fe17d0451e68) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x31e0), 0x0000000000000000000000000000000002d6e0871ab76e8f4da942b0b0095367) // permutation_comms[3].x_hi
            mstore(add(payload, 0x3200), 0x30d99f3cc8d3bc34d1d924f078a9d17630da2211354c3b25fd31d86cf5122bf1) // permutation_comms[3].x_lo
            mstore(add(payload, 0x3220), 0x000000000000000000000000000000001789178bb9c2c723b742d2d08fe3c008) // permutation_comms[3].y_hi
            mstore(add(payload, 0x3240), 0xe6b1fb48e83375ee1fe29d6a794138fb5be18a320a7ecbbfa6b79dee8e9098fa) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3260), 0x0000000000000000000000000000000000d5e6f1bc66417a4952e7d150f61004) // permutation_comms[4].x_hi
            mstore(add(payload, 0x3280), 0x3ecae715deaff7546207f9e809e6c63bbed120950d79e232970d51452968378b) // permutation_comms[4].x_lo
            mstore(add(payload, 0x32a0), 0x00000000000000000000000000000000177de6f916de1e17ec5610cc47e4773a) // permutation_comms[4].y_hi
            mstore(add(payload, 0x32c0), 0xe30c2a6e6ec6da10f2c419d9f8cd7382d461135e1db4d82dfc16916bd3d36f72) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x32e0), 0x000000000000000000000000000000000720094a0558509d8eb9f1ac2d69875f) // permutation_comms[5].x_hi
            mstore(add(payload, 0x3300), 0x37c19af183243dd54ee797629b4feeb4d1b30a25307960ea32b0d2ce32a72d45) // permutation_comms[5].x_lo
            mstore(add(payload, 0x3320), 0x000000000000000000000000000000000ef90b9c4c1c65fac1b7e531d1a25449) // permutation_comms[5].y_hi
            mstore(add(payload, 0x3340), 0x3ddf8b2498797b84322b99f532f689ed170aaf30d8abde6af852009a2b428480) // permutation_comms[5].y_lo
            // Permutation commitment 6, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3360), 0x00000000000000000000000000000000124eda5fd162904f0dcccbd27758b3a4) // permutation_comms[6].x_hi
            mstore(add(payload, 0x3380), 0x44665d36c1ca8b89be7b001dfcee9580128f658dd8698847db0776894f671ba5) // permutation_comms[6].x_lo
            mstore(add(payload, 0x33a0), 0x0000000000000000000000000000000006b996c259c4f9a16537008883be9a3f) // permutation_comms[6].y_hi
            mstore(add(payload, 0x33c0), 0x1c751bfd1d83b6757cc6b39cefb188e8e6d86de8f73620d5e4a61ec07ec06d4d) // permutation_comms[6].y_lo
            // Permutation commitment 7, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x33e0), 0x0000000000000000000000000000000019322582ff9edec5306eca2012a82cf7) // permutation_comms[7].x_hi
            mstore(add(payload, 0x3400), 0x4cb62589fd2c73825013e859a00b3661e047229e47ad94a4ab5f4ac2dc9cac75) // permutation_comms[7].x_lo
            mstore(add(payload, 0x3420), 0x000000000000000000000000000000000e8aa3cfc808063a90e0c23aa111b94a) // permutation_comms[7].y_hi
            mstore(add(payload, 0x3440), 0xd45718cd3b1babeef26fb3e08653df9d7f5963e2be6da772f8d0eb95970a0125) // permutation_comms[7].y_lo
            // Permutation commitment 8, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3460), 0x0000000000000000000000000000000010b8bcba7b2a29929fc333c871119257) // permutation_comms[8].x_hi
            mstore(add(payload, 0x3480), 0x49c8aecdbfc321498b2cf099f04804cf39a300b9a8134992e71f353cacc09f22) // permutation_comms[8].x_lo
            mstore(add(payload, 0x34a0), 0x000000000000000000000000000000000050689760b92142695d63f2b94eb3de) // permutation_comms[8].y_hi
            mstore(add(payload, 0x34c0), 0x877a077b52999079202acb818c626fb8de37bdcac77385e0b6a597ea1cc29b7e) // permutation_comms[8].y_lo
            // Permutation commitment 9, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x34e0), 0x00000000000000000000000000000000193faae8252f34bcdb9e0a7258a6627d) // permutation_comms[9].x_hi
            mstore(add(payload, 0x3500), 0xc26b0bfb34ca6ffd238de272198700fc72f8fa274ef68127f437cfd213a4de4f) // permutation_comms[9].x_lo
            mstore(add(payload, 0x3520), 0x000000000000000000000000000000000d4780e034e8b36fb4f0d58c312b639b) // permutation_comms[9].y_hi
            mstore(add(payload, 0x3540), 0xc8dca1c1b0bc96896c68a43490b2023964659df3adc2039665b79e84d6bcb404) // permutation_comms[9].y_lo
            // Permutation commitment 10, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3560), 0x00000000000000000000000000000000190a603112d34fbf19d6d3348ea010bb) // permutation_comms[10].x_hi
            mstore(add(payload, 0x3580), 0xef95fd504d08a853e9fb1bee25957a30cda1e67404eabc6b9e53f43015acffee) // permutation_comms[10].x_lo
            mstore(add(payload, 0x35a0), 0x000000000000000000000000000000000e6b044cc4805abeae0b450bf945b9d0) // permutation_comms[10].y_hi
            mstore(add(payload, 0x35c0), 0xe6b1ae82e1693f5b9acc59818d40d94a3f7826525d5c986774da5171d92c9c6a) // permutation_comms[10].y_lo
            // Permutation commitment 11, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x35e0), 0x000000000000000000000000000000000451e4942aa8a982092dde3354e3ad39) // permutation_comms[11].x_hi
            mstore(add(payload, 0x3600), 0x7e34af9c76c54e0f8d6504276efa6c2571c1c911561661ab0187faabf615daf6) // permutation_comms[11].x_lo
            mstore(add(payload, 0x3620), 0x000000000000000000000000000000000b06630ccd1fc62c5775393eaa20d521) // permutation_comms[11].y_hi
            mstore(add(payload, 0x3640), 0x0c76bea7e85cdf7bdec516f6ad7b4e19431ed5445e8ccf0b8a96cd939bf13dd9) // permutation_comms[11].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x3661)
        }
    }
}