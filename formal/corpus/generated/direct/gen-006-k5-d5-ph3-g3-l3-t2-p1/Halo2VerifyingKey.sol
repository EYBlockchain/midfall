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
            mstore(add(payload, 0x0000), 0x538b55a55c5c750c413838ad715ce53f2497cfc37e921985c500a315894baa12) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000001) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000005) // k
            mstore(add(payload, 0x0060), 0x704e3a189050915df1a00947c954c945291fb6e2e7fe691f07ffffff08000001) // n_inv
            mstore(add(payload, 0x0080), 0x50e0903a157988bab4bcd40e22f55448bf6e88fb4c38fb8a360c60997369df4e) // omega
            mstore(add(payload, 0x00a0), 0x5e73ed8c432405d0ae25b21df6c52b2a6c7876bf0928e68fae34a81e1cfca2ec) // omega_inv
            mstore(add(payload, 0x00c0), 0x3f96405d25a31660a733b23a98ca5b22a032824078eaa4fe8dd702cb688bc087) // omega_inv_to_l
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
            mstore(add(payload, 0x0420), 0x0000000000000000000000000000000017b4103cb27633bf425f5cebf62f9f8f) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0440), 0xdd2bfc41775978872c19360d95cf8491f2584422003f91847033660e169296bc) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0460), 0x0000000000000000000000000000000013aadf7915823dc3529fa5b1b470f8e2) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0480), 0xd24f995b826a572bebfd4b81fd6bcc7db537b29a42d95e0e571bd438b6538d4f) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04a0), 0x00000000000000000000000000000000045166d1d635d927a741df66da2957f1) // fixed_comms[1].x_hi
            mstore(add(payload, 0x04c0), 0x2c32472e74e8ac8232c854eccd4795ca806f3486d06dcb94501992efb2cb0355) // fixed_comms[1].x_lo
            mstore(add(payload, 0x04e0), 0x00000000000000000000000000000000052eaaa4a368c1d113ec486dc8bd51f4) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0500), 0xb6591960edfcea07c8330552118b86dd5079064e2c4bf105a693370375d489fb) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0520), 0x0000000000000000000000000000000008276f40cf8a4c35861b72e36ec6deaa) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0540), 0x46f47b0a9a56782b8919c24800eb40734c397ba10af65f3808b730892fb7135b) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0560), 0x0000000000000000000000000000000014346ce5c283bd10518a3f89b8a995bc) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0580), 0x14888708c62691589c677bf5a90453a0939b612469c5d685d7a8866fc4331e2d) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05a0), 0x000000000000000000000000000000000082a7d061b70cbf43a0b3cb4626e3a3) // fixed_comms[3].x_hi
            mstore(add(payload, 0x05c0), 0x4d038e5d55a9ee2e313c39ebad0b8450b90bc076da30c2317b54ec5ebf00f74a) // fixed_comms[3].x_lo
            mstore(add(payload, 0x05e0), 0x00000000000000000000000000000000178496ace11166073eb5d42b12d591f0) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0600), 0xccd9ce5769ce1eb59967a1944f7b86f43fc464e8c5fcf94099b05c6adb9f4046) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0620), 0x000000000000000000000000000000001284e1a9c2f5d3948e3352616666b4cf) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0640), 0x17a47137ac82f5a7101261b6b3b54c52dc444a5c7ca6f0caf4d02017491c2814) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0660), 0x00000000000000000000000000000000089ece029e0c16fc64ae45e9440fb94c) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0680), 0xeaed264c7189533cd06c7f197bd4b4ddd3c80ed2c7694ccef930a614e2ac1f1d) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06a0), 0x00000000000000000000000000000000064d4d63d4b4e0a59a31efe38cb694fe) // fixed_comms[5].x_hi
            mstore(add(payload, 0x06c0), 0xdb3dc94707184696d1784d85168c0dda2e13ba351d0d6b31f54ffa7d02ccc708) // fixed_comms[5].x_lo
            mstore(add(payload, 0x06e0), 0x000000000000000000000000000000000e18b9f6787d999e4e9fc1b0305596f6) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0700), 0xa6e9fc571c42cc01383c0e9443d43e15ae00ad5c7ba23b5c64f5be21b6060b0c) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0720), 0x0000000000000000000000000000000002392395f0a615d0f6f1029b337b6478) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0740), 0xb060ea639e8a8119e7745949a42c829768057753bd304ca8f54e8ef59c7b4414) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0760), 0x0000000000000000000000000000000017d51fbea35a88160bf2e8a5613214c2) // fixed_comms[6].y_hi
            mstore(add(payload, 0x0780), 0x7447bf4a57da755b025872846092507d034259aa0f46f0efa4c58252f25baecd) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07a0), 0x0000000000000000000000000000000013058004b193fa00e63eddde9f5b2a98) // fixed_comms[7].x_hi
            mstore(add(payload, 0x07c0), 0xd2b1e01e12d96ffa80b22e97d83d3cbe3bfe51134cf01578c22ff51f2a84fc2e) // fixed_comms[7].x_lo
            mstore(add(payload, 0x07e0), 0x0000000000000000000000000000000007edfbd7e41bf540b11a5c5c2ff7fe45) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0800), 0xcdee7fceb5235d2ac4fe17be8817a640435ab63fc6f3fef51698d2e8889ab241) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0820), 0x000000000000000000000000000000000154fd130e9a001348b9a0c42575d0ff) // fixed_comms[8].x_hi
            mstore(add(payload, 0x0840), 0x9c388a6f53a724804d5b989fbd0d972518987bba83b850b0bf9bb729a8937118) // fixed_comms[8].x_lo
            mstore(add(payload, 0x0860), 0x000000000000000000000000000000000953ba65c6e2436b4ad2a209ebfdb863) // fixed_comms[8].y_hi
            mstore(add(payload, 0x0880), 0x63070a97b496163a460f09d00c9517b1d2d1e1805f7e909250341731cee64d00) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08a0), 0x000000000000000000000000000000000a217076d75318f97536d2491c5bc144) // fixed_comms[9].x_hi
            mstore(add(payload, 0x08c0), 0x126cee5ed7cec47491a5f6a4c8ec5a11dc088f8efc5ad477778fded67ea65b03) // fixed_comms[9].x_lo
            mstore(add(payload, 0x08e0), 0x000000000000000000000000000000000c1ada017b444661cb28e800b787f8df) // fixed_comms[9].y_hi
            mstore(add(payload, 0x0900), 0xbf6a4296df89b2ab4b65197fcca56af422565e7aa63758abd3060774d548743b) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0920), 0x0000000000000000000000000000000007d017d020ab128af57df4020197fe15) // fixed_comms[10].x_hi
            mstore(add(payload, 0x0940), 0x322b7f6bcd0efcac40833aad871b962fb4a419f746f53853111245506d28285b) // fixed_comms[10].x_lo
            mstore(add(payload, 0x0960), 0x000000000000000000000000000000001718f4a86a5504b9a665ba4a7038e0f3) // fixed_comms[10].y_hi
            mstore(add(payload, 0x0980), 0x82e5c7a4141c626a2ffc4e11b3b440d2df9e883251efea6c99d4075dc0f79cdb) // fixed_comms[10].y_lo
            // Fixed-column commitment 11, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x09a0), 0x00000000000000000000000000000000100f8ea27eda0f05c20a89a8e232f52a) // fixed_comms[11].x_hi
            mstore(add(payload, 0x09c0), 0x19b6941563b0bc8e9ff26c4ddb85f68a6e4e500c527277049387863fd577a40a) // fixed_comms[11].x_lo
            mstore(add(payload, 0x09e0), 0x000000000000000000000000000000001326f9df1461fee0a7a7a43e57aab8d3) // fixed_comms[11].y_hi
            mstore(add(payload, 0x0a00), 0x130aa96d80d0b94323bb484ebb3cca0c7d910e94e8b1750f0aa27936bcf7c6d0) // fixed_comms[11].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0a20), 0x00000000000000000000000000000000064705d762e892b56fa3cc51db9ad0d8) // permutation_comms[0].x_hi
            mstore(add(payload, 0x0a40), 0x4feb0c87ddad65ec4b3172b242fdaa4bb6e4afe628822221dd6edbfcae1cf56d) // permutation_comms[0].x_lo
            mstore(add(payload, 0x0a60), 0x000000000000000000000000000000000f66964c459f3407ef6dddc7356a0750) // permutation_comms[0].y_hi
            mstore(add(payload, 0x0a80), 0x39347b08473f65c5b512f0f9ad8987af44da82119dd2121500b9b484caa72d3a) // permutation_comms[0].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x0aa1)
        }
    }
}