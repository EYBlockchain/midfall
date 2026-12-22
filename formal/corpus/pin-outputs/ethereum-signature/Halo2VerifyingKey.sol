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
            mstore(add(payload, 0x0000), 0x1d87db6455b1bf9dbff25b75170616b1dc254c9dd19a2c466244f49a12e8b35b) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000025) // num_instances
            mstore(add(payload, 0x0040), 0x000000000000000000000000000000000000000000000000000000000000000f) // k
            mstore(add(payload, 0x0060), 0x73ecbf77daf72a0d38a971945991c4c1a3b2fc87b7f85c024801ffff00020001) // n_inv
            mstore(add(payload, 0x0080), 0x3291357ee558b50d483405417a0cbe39c8d5f51db3f32699fbd047e11279bb6e) // omega
            mstore(add(payload, 0x00a0), 0x28e112deab701fe9d40407303f881fa4e05594bb9c30ac0692f8f71fe150df15) // omega_inv
            mstore(add(payload, 0x00c0), 0x4a3f84f3a8fbd863494f7ff9346f0ae1d1960f43f64feb107d926f3dfe7587a1) // omega_inv_to_l
            mstore(add(payload, 0x00e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // has_accumulator
            mstore(add(payload, 0x0100), 0x0000000000000000000000000000000000000000000000000000000000000000) // acc_offset
            mstore(add(payload, 0x0120), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limbs
            mstore(add(payload, 0x0140), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limb_bits
            mstore(add(payload, 0x0160), 0x9a5900d3a2ebb915a5448899c3263d31d60c9647069e1197994b65ff38e46b37) // quotient_manifest_hash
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
            mstore(add(payload, 0x0420), 0x00176e7357a4501ddfe92f46682322167ff50f881e0828bc1b1544ec43bde0b5) // quotient_const
            mstore(add(payload, 0x0440), 0x0000000000000000000000000000000000000000000000010000000000000000) // quotient_const
            mstore(add(payload, 0x0460), 0x0000000000000000000000000000000000000000000000000000000000000400) // quotient_const
            mstore(add(payload, 0x0480), 0x0000000000000000000000000000000000000000000004000000000000000000) // quotient_const
            mstore(add(payload, 0x04a0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000) // quotient_const
            mstore(add(payload, 0x04c0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfdffffffff00000001) // quotient_const
            mstore(add(payload, 0x04e0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffefffffc01) // quotient_const
            mstore(add(payload, 0x0500), 0x73eda753299d7d483339d80809a1d80553bda402fffe57feffffffff00000001) // quotient_const
            mstore(add(payload, 0x0520), 0x73eda753299d7d483339d80809a1d805538ec71c50b5bbc3402da1722fb9c3d6) // quotient_const
            mstore(add(payload, 0x0540), 0x73eda753299d7d483339d80809a1d805537da402fffe5bfeffffffff00000002) // quotient_const
            mstore(add(payload, 0x0560), 0x000000000000000000000000000000000011231950b75fc4402da1732fc9c3d4) // quotient_const
            mstore(add(payload, 0x0580), 0x00000000000000000000000000000000002da1732fc9c3d4448c6542dd7f1100) // quotient_const
            mstore(add(payload, 0x05a0), 0x00000000000000000000000000000000001d885c2e3670c4f6b36e3256c914e6) // quotient_const
            mstore(add(payload, 0x05c0), 0x1824b159acc5056f998c4fefecbc4ff4133394e0af4be83dbfd25e8ed036413f) // quotient_const
            mstore(add(payload, 0x05e0), 0x0000000000000000000000000000000100000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0600), 0x0000000000000001000000000000000000000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0620), 0x73eda753299d7d483339d80809a1d80453bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x0640), 0x73eda753299d7d473339d80809a1d80553bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x0660), 0x5bc8f5f97cd877d899ad88181ce58811408a0f2250b273c1402da1702fc9bec2) // quotient_const
            mstore(add(payload, 0x0680), 0x000000000000000000000000000000014551231950b75fc4402da1732fc9bebf) // quotient_const
            mstore(add(payload, 0x06a0), 0x00000000000000014551231950b75fc4402da1732fc9bebf0000000000000000) // quotient_const
            mstore(add(payload, 0x06c0), 0x4551231950b75fc4402da1732fc9bec04551231950b75fc4402da1732fc9bebf) // quotient_const
            mstore(add(payload, 0x06e0), 0x00000000000000000000000000000000002edce6af48a03bbfd25e8cd0364141) // quotient_const
            mstore(add(payload, 0x0700), 0x00000000000000000000000000000000000fe7a5d1387e47805b42e65f937d7e) // quotient_const
            mstore(add(payload, 0x0720), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfc1231950a75fc4004) // quotient_const
            mstore(add(payload, 0x0740), 0x0000000000000000000000000000000000400000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0760), 0x1824b159acc5056f998c4fefecbc4ff55884b7fa0003480200000000fffffc2d) // quotient_const
            mstore(add(payload, 0x0780), 0x5bc8f5f97cd877d899ad88181ce5880ffb38ec08fffb13fcfffffffe000003d4) // quotient_const
            mstore(add(payload, 0x07a0), 0x00000000000000000000000000000000000000000000000000000001000003d1) // quotient_const
            mstore(add(payload, 0x07c0), 0x0000000000000000000000000000000000000001000003d10000000000000000) // quotient_const
            mstore(add(payload, 0x07e0), 0x000000000000000000000001000003d100000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0800), 0x00000000000000000000000000000000fffffffffffffffffffffffefffffc2f) // quotient_const
            mstore(add(payload, 0x0820), 0x0000000000000000000000000000000000000001000003d100000002000007a2) // quotient_const
            mstore(add(payload, 0x0840), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfaffffffff00000001) // quotient_const
            mstore(add(payload, 0x0860), 0x00000002000007b3fffffffefffffc2cfffffffbfffff0bafffff860fff17acb) // quotient_const
            mstore(add(payload, 0x0880), 0x0000000000000000000000000000000000000000000000000000000000000002) // quotient_const
            mstore(add(payload, 0x08a0), 0x0000000000000000000000000000000000000000000000020000000000000000) // quotient_const
            mstore(add(payload, 0x08c0), 0x73eda753299d7d483339d80809a1d80453bda402fffe5bff00000000000003d2) // quotient_const
            mstore(add(payload, 0x08e0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffdfffffc30) // quotient_const
            mstore(add(payload, 0x0900), 0x73eda753299d7d483339d80809a1d80553bda401fffe582dffffffff00000001) // quotient_const
            mstore(add(payload, 0x0920), 0x00000000000000000000000000000000000000000000000000000002000007a2) // quotient_const
            mstore(add(payload, 0x0940), 0x0000000000000000000000000000000000000002000007a20000000000000000) // quotient_const
            mstore(add(payload, 0x0960), 0x545d38788dda046a0fe4d228ed064369a05a25fa9448f3b15b871febcf27ff86) // quotient_const
            mstore(add(payload, 0x0980), 0x0000000000000000000000000000000200000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x09a0), 0x0000000000000002000000000000000000000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x09c0), 0x73eda753299d7d483339d80709a1d43453bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x09e0), 0x00000002000007b3fffffffefffffc2dfffffffbfffff0bafffff85ffff17700) // quotient_const
            mstore(add(payload, 0x0a00), 0x6c81e9d23a9f09d9a9712218d9c2935ef8deddf4944c3bb35b871feccf27fbb9) // quotient_const
            mstore(add(payload, 0x0a20), 0x0000000400000f67fffffffdfffff85afffffff7ffffe175fffff0c1ffe2f5a5) // quotient_const
            mstore(add(payload, 0x0a40), 0x0000000000000000000000000000000000000000000000000000000000000006) // quotient_const
            mstore(add(payload, 0x0a60), 0x0000000000000000000000000000000000000000000000060000000000000000) // quotient_const
            mstore(add(payload, 0x0a80), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffffff) // quotient_const
            mstore(add(payload, 0x0aa0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfcffffffff00000001) // quotient_const
            mstore(add(payload, 0x0ac0), 0x0000000000000000000000000000000000000000000000000000000000000003) // quotient_const
            mstore(add(payload, 0x0ae0), 0x00000000000000000000000000000000000000000000000000000006000016e6) // quotient_const
            mstore(add(payload, 0x0b00), 0x0000000000000000000000000000000000000000000000000000000300000b73) // quotient_const
            mstore(add(payload, 0x0b20), 0x0000000000000000000000000000000000000006000016e60000000000000000) // quotient_const
            mstore(add(payload, 0x0b40), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffcfffff85f) // quotient_const
            mstore(add(payload, 0x0b60), 0x73eda753299d7d483339d80809a1d80553bda400fffe545cffffffff00000001) // quotient_const
            mstore(add(payload, 0x0b80), 0x34ccc99df2168b8bec8fcc49d06aaecdecf6a7f228938b63b70e3fd89e4fff1a) // quotient_const
            mstore(add(payload, 0x0ba0), 0x0000000000000000000000000000000600000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0bc0), 0x0000000000000006000000000000000000000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0be0), 0x73eda753299d7d483339d80809a1d80353bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x0c00), 0x73eda753299d7d463339d80809a1d80553bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x0c20), 0x0000000000000000000000000000000300000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0c40), 0x00000000000000000000000300000b7300000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0c60), 0x73eda753299d7d483339d80609a1d06353bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x0c80), 0x00000002000007abfffffffefffffc2cfffffffbfffff0bafffff860fff17ad4) // quotient_const
            mstore(add(payload, 0x0ca0), 0x545d38788dda046a0fe4d228ed064369a05a25fa9448f3b15b871febcf27ff8f) // quotient_const
            mstore(add(payload, 0x0cc0), 0x0000000000000000249249249249249249249249249249249249249249249249) // quotient_const
            mstore(add(payload, 0x0ce0), 0x0000000000000000000000000000000000000001000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0d00), 0x0000000000000000000000000000000000000000000001000000000000000000) // quotient_const
            mstore(add(payload, 0x0d20), 0x0000000000000000000000000000000000000000000000000001000000000000) // quotient_const
            mstore(add(payload, 0x0d40), 0x0000000000000000000000000000000000000000000000000000000001000000) // quotient_const
            mstore(add(payload, 0x0d60), 0x05748010784005752008060d000b0200011b0000210201010000071000744002) // quotient_program
            mstore(add(payload, 0x0d80), 0x74600374800474a00574c00074e00275000375200675400775600875800475a0) // quotient_program
            mstore(add(payload, 0x0da0), 0x0975c00a760000744074e00274407500037440752004744075a002746074e003) // quotient_program
            mstore(add(payload, 0x0dc0), 0x7460750004746075200b746075a003748074e004748075000b748075200c7480) // quotient_program
            mstore(add(payload, 0x0de0), 0x75a00474a074e00b74a075000c74a075200d74a075a00b03000121020e010000) // quotient_program
            mstore(add(payload, 0x0e00), 0x06100074400274600f74801074a00574c00074e00275000f7520067540117560) // quotient_program
            mstore(add(payload, 0x0e20), 0x1275801075a01375c000744074e002744075000f7440752010744075a0027460) // quotient_program
            mstore(add(payload, 0x0e40), 0x74e00f74607500107460752014746075a00f748074e010748075001474807520) // quotient_program
            mstore(add(payload, 0x0e60), 0x15748075a01074a074e01474a075001574a075201674a075a00b030001057440) // quotient_program
            mstore(add(payload, 0x0e80), 0x0c0f0574600c0f0d02060574c01375400208060575c00d170806091808060575) // quotient_program
            mstore(add(payload, 0x0ea0), 0xe00c190d1a08060d000b0400001b00011b000221021b01000006100074400274) // quotient_program
            mstore(add(payload, 0x0ec0), 0x600f74801074a00574c00074e00275000f75200675401175601275801075a01c) // quotient_program
            mstore(add(payload, 0x0ee0), 0x75c000744074e002744075000f7440752010744075a002746074e00f74607500) // quotient_program
            mstore(add(payload, 0x0f00), 0x10746075201d746075a00f748074e010748075001d748075201e748075a01074) // quotient_program
            mstore(add(payload, 0x0f20), 0xa074e01d74a075001e74a075201f74a075a00b0500010574400c0f0574600c0f) // quotient_program
            mstore(add(payload, 0x0f40), 0x0d02060574c01375400208060575c00d200806092108060575e00c220d0f0806) // quotient_program
            mstore(add(payload, 0x0f60), 0x0d000b0600001b00032103760023000000080d0574400674600574c02474e025) // quotient_program
            mstore(add(payload, 0x0f80), 0x75000675402675c01175e005744074c0067440754006746074c0277460758027) // quotient_program
            mstore(add(payload, 0x0fa0), 0x7480756028748075802774a075402874a075600074e074e02574e07500297500) // quotient_program
            mstore(add(payload, 0x0fc0), 0x75a01d752075202a752075a00d000b070000210376002b010000061a05744006) // quotient_program
            mstore(add(payload, 0x0fe0), 0x74601174801274a00574c02474e02575002c75200675401175601275802d75a0) // quotient_program
            mstore(add(payload, 0x1000), 0x1c75c005744074c006744075401174407560127440758006746074c011746075) // quotient_program
            mstore(add(payload, 0x1020), 0x401274607560277460758011748074c012748075402774807560287480758012) // quotient_program
            mstore(add(payload, 0x1040), 0x74a074c02774a075402874a075602e74a075800074e074e02574e075002c74e0) // quotient_program
            mstore(add(payload, 0x1060), 0x75202d74e075a00f750075002d7500752029750075a01d752075202a752075a0) // quotient_program
            mstore(add(payload, 0x1080), 0x1f75a075a00d000b070001210376002f00000009120574400674602675c01175) // quotient_program
            mstore(add(payload, 0x10a0), 0xe00076000076200276400576a00676c00074c076000074e076200274e0764005) // quotient_program
            mstore(add(payload, 0x10c0), 0x74e076a00674e076c002750076201d7500768006750076a027750077001d7520) // quotient_program
            mstore(add(payload, 0x10e0), 0x76601e7520768027752076e0287520770002754076001d75a076401e75a07660) // quotient_program
            mstore(add(payload, 0x1100), 0x2775a076c02875a076e00d000b08000021037600300100000724007600007620) // quotient_program
            mstore(add(payload, 0x1120), 0x0276400f76601076800576a00676c00574400674601174801274a01c75c01176) // quotient_program
            mstore(add(payload, 0x1140), 0xe01277000074c076000074e076200274e076400f74e076601074e076800574e0) // quotient_program
            mstore(add(payload, 0x1160), 0x76a00674e076c01174e076e01274e0770002750076200f750076401075007660) // quotient_program
            mstore(add(payload, 0x1180), 0x1d7500768006750076a011750076c012750076e027750077000f752076201075) // quotient_program
            mstore(add(payload, 0x11a0), 0x2076401d752076601e7520768011752076a012752076c027752076e028752077) // quotient_program
            mstore(add(payload, 0x11c0), 0x0002754076000f7560760010758076001075a076201d75a076401e75a076601f) // quotient_program
            mstore(add(payload, 0x11e0), 0x75a076801275a076a02775a076c02875a076e02e75a077000d000b0800012103) // quotient_program
            mstore(add(payload, 0x1200), 0x760031000000080d3274403374603474c03474e03575003575402675c01175e0) // quotient_program
            mstore(add(payload, 0x1220), 0x3674407440337440746037746074a0387480748039748074a03474c074e03574) // quotient_program
            mstore(add(payload, 0x1240), 0xc075003574e075403a750075803a752075603b752075803a754075a03b756075) // quotient_program
            mstore(add(payload, 0x1260), 0xa00d000b090000210376003c010000061a3274403374603d74803e74a03474c0) // quotient_program
            mstore(add(payload, 0x1280), 0x3474e03575003f75203575403f75604075804075a01c75c03674407440337440) // quotient_program
            mstore(add(payload, 0x12a0), 0x74603d744074803e744074a041746074603e7460748037746074a03874807480) // quotient_program
            mstore(add(payload, 0x12c0), 0x39748074a04274a074a03474c074e03574c075003f74c075204074c075a03574) // quotient_program
            mstore(add(payload, 0x12e0), 0xe075403f74e075604074e075803f7500754040750075603a7500758040752075) // quotient_program
            mstore(add(payload, 0x1300), 0x403a752075603b752075803a754075a03b756075a043758075a00d000b090001) // quotient_program
            mstore(add(payload, 0x1320), 0x21037600440000000a050074400274600074c03474e03575000275402675c011) // quotient_program
            mstore(add(payload, 0x1340), 0x75e00076200276400574e074e03574e075003a750075a027752075203b752075) // quotient_program
            mstore(add(payload, 0x1360), 0xa00d000b0a000021037600450100000a0a0074400274600f74801074a00074c0) // quotient_program
            mstore(add(payload, 0x1380), 0x3474e03575003f75200275400f75601075804075a01c75c00076200276400f76) // quotient_program
            mstore(add(payload, 0x13a0), 0x601076800574e074e03574e075003f74e075204074e075a01175007500407500) // quotient_program
            mstore(add(payload, 0x13c0), 0x75203a750075a027752075203b752075a02e75a075a00d000b0a000121017b20) // quotient_program
            mstore(add(payload, 0x13e0), 0x00000001060074400574c078e005754079000575607800057580782005772078) // quotient_program
            mstore(add(payload, 0x1400), 0x6005774078400a057a001174c0147a207540147a407560147a607580147a8077) // quotient_program
            mstore(add(payload, 0x1420), 0x40147aa07720081074e00d000b0b000009241174a0081075a00574e008060d00) // quotient_program
            mstore(add(payload, 0x1440), 0x0b0c00001c0574600574800575000575200577600577800077a00b0d00000574) // quotient_program
            mstore(add(payload, 0x1460), 0x60107480107500107520081075a00d000b0e00000574601074800d2405750008) // quotient_program
            mstore(add(payload, 0x1480), 0x0c4610752006081075a00d000b0f00000575000d471375c0481375e049137600) // quotient_program
            mstore(add(payload, 0x14a0), 0x4a1077c0081074e0117b400a191f000000000000000000000000000000000000) // quotient_program
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x14c0), 0x0000000000000000000000000000000000b3a3827bf28e8d05e06a4b016ad7c6) // fixed_comms[0].x_hi
            mstore(add(payload, 0x14e0), 0x4b9e6b2e41f1444eac02234abe5106aa3b607df5e4df866a4a73c25ed8f73a1a) // fixed_comms[0].x_lo
            mstore(add(payload, 0x1500), 0x000000000000000000000000000000000dd3bcbbabdcb5ab1e9e016fc7cf060d) // fixed_comms[0].y_hi
            mstore(add(payload, 0x1520), 0xe6b24c87d2921ce934b5fd31cab36fca73f65342c8a45291b8aacea5d767f868) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1540), 0x000000000000000000000000000000000c26944d66eab50b4ecf50f149ae74e4) // fixed_comms[1].x_hi
            mstore(add(payload, 0x1560), 0x0b243fc8473b51ed9e9122c6da2efeb20b7918ef89403f8980e7bda5c69fd5b7) // fixed_comms[1].x_lo
            mstore(add(payload, 0x1580), 0x000000000000000000000000000000000082e1668bbdc4c06dd4bd1f7bb4d174) // fixed_comms[1].y_hi
            mstore(add(payload, 0x15a0), 0x9d77b7d0dd588b784d658fe86e33c65335d86452aa3ae37bd54ab286e823b6d5) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x15c0), 0x0000000000000000000000000000000001d45fb95027e506a3d47fe5365729cc) // fixed_comms[2].x_hi
            mstore(add(payload, 0x15e0), 0x9d65413f4dd9551c6cc910aad73c5ea4f52a7f6471c7fe52840e62714622c65b) // fixed_comms[2].x_lo
            mstore(add(payload, 0x1600), 0x000000000000000000000000000000001769ecf9ee75a7aecc6e1a9e05cdf5d8) // fixed_comms[2].y_hi
            mstore(add(payload, 0x1620), 0xaeb54764395a181235176e6e7e90e25a43e4b24e65393343685e87fc16ef8823) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1640), 0x000000000000000000000000000000000e8bb5a2ec58d31b4eb3387b01118757) // fixed_comms[3].x_hi
            mstore(add(payload, 0x1660), 0x7d94e689d572ca89432c01b0161582502a564080f63900e4ad23c0cb8e8cd638) // fixed_comms[3].x_lo
            mstore(add(payload, 0x1680), 0x000000000000000000000000000000000e54afecb7fb3e25754f3740fd46ffa0) // fixed_comms[3].y_hi
            mstore(add(payload, 0x16a0), 0xa5146b9edfe3a1fffd7499906370160a92f664e7275c0b5d41ea7c9e156051e2) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x16c0), 0x0000000000000000000000000000000003e2d0f570f2824705d3d2437068ecea) // fixed_comms[4].x_hi
            mstore(add(payload, 0x16e0), 0x369f4a0cb9bab6a7c892ff21912b6023c12c6815334186049391fe9a5fb64743) // fixed_comms[4].x_lo
            mstore(add(payload, 0x1700), 0x0000000000000000000000000000000006f990352674b10ca03f98ff5f97781b) // fixed_comms[4].y_hi
            mstore(add(payload, 0x1720), 0x74c408d57fabf6e94aca622a3651e791a95dd49ddfd45891d35f4a90ac0a4660) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1740), 0x0000000000000000000000000000000011fe811db27e4bfd9c1fc6760a98d2d1) // fixed_comms[5].x_hi
            mstore(add(payload, 0x1760), 0xe90fe9cfd9b2edbd6b976fee27022a132fe4cab67bacbb7ea51436900e529c35) // fixed_comms[5].x_lo
            mstore(add(payload, 0x1780), 0x000000000000000000000000000000000cd4bde9d070801efe9ce3fcdbbcb1d8) // fixed_comms[5].y_hi
            mstore(add(payload, 0x17a0), 0xcadf13d501595dcabc62ce855ca8d6a6ffac66744efbae1a590c88daae234f68) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x17c0), 0x000000000000000000000000000000000d22cba92d0f4b754e8573cbdc0a0e43) // fixed_comms[6].x_hi
            mstore(add(payload, 0x17e0), 0x7dd11b2ac8c067aedce19a3507881c54eaa1a9bcfbd9e7191060b50ab31c57e4) // fixed_comms[6].x_lo
            mstore(add(payload, 0x1800), 0x0000000000000000000000000000000002f05b8c4e9cc221aa6471b958785982) // fixed_comms[6].y_hi
            mstore(add(payload, 0x1820), 0x7e108e74c7b30163a1db327f20d9f51eff21f56fe5648c4e15b7140665df38ff) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1840), 0x000000000000000000000000000000000fd8f2485beeda39b5dfd241a8d9eb66) // fixed_comms[7].x_hi
            mstore(add(payload, 0x1860), 0x0c4839126159da8254cc12aa36e03d50e96b09ca0cfd5b96ce344b0271089fa4) // fixed_comms[7].x_lo
            mstore(add(payload, 0x1880), 0x0000000000000000000000000000000004217680f8341eacc92c31cf1fe2773c) // fixed_comms[7].y_hi
            mstore(add(payload, 0x18a0), 0xa87ef0c889d2baba52fc4a502dfee0148fda6d7f844960e4e2a804f4a887d24b) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x18c0), 0x0000000000000000000000000000000011c9d358bca28bf70f1f05daf62d6d9d) // fixed_comms[8].x_hi
            mstore(add(payload, 0x18e0), 0xe423e85bc19824ef9e0db133dba61706318056aad0c1471294e38792a4c2db63) // fixed_comms[8].x_lo
            mstore(add(payload, 0x1900), 0x0000000000000000000000000000000011ab310dea829c190cb7d982324b87c0) // fixed_comms[8].y_hi
            mstore(add(payload, 0x1920), 0x0c9684bc308aee4437b1f6465eafb914a1f459ebca46f40a3ba427496227f9a3) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1940), 0x000000000000000000000000000000000ccaacc01b8c8a5fc9e234547d5d34d6) // fixed_comms[9].x_hi
            mstore(add(payload, 0x1960), 0xc50079a1276cb88d9edd6495e641f8525fa89dc2614fcab666dc9f17e0009995) // fixed_comms[9].x_lo
            mstore(add(payload, 0x1980), 0x00000000000000000000000000000000018c15b94652337565b1710f248518b2) // fixed_comms[9].y_hi
            mstore(add(payload, 0x19a0), 0x11651c4d2a8200417497e17e3885a922f674402494258146493a69a283acb09b) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x19c0), 0x000000000000000000000000000000000b4d81ca190df5a41e114c8e60cf9672) // fixed_comms[10].x_hi
            mstore(add(payload, 0x19e0), 0x44827b92918758a570e6f60ac18891c0d8792081ec936618e131d4f8028c8980) // fixed_comms[10].x_lo
            mstore(add(payload, 0x1a00), 0x00000000000000000000000000000000113d3d26e2160f3e3c5359e24b413d09) // fixed_comms[10].y_hi
            mstore(add(payload, 0x1a20), 0xac47701349b50415b26de7f81d7c2e8dd4e990d437ce76c3b90bbb2f90021147) // fixed_comms[10].y_lo
            // Fixed-column commitment 11, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1a40), 0x000000000000000000000000000000000b71d5c7b3d534e3eefa5154abc64f7e) // fixed_comms[11].x_hi
            mstore(add(payload, 0x1a60), 0x500d3765521b53ae8ab6dfafc2421a2262982023e7d3f5946eb6bfdf6858f903) // fixed_comms[11].x_lo
            mstore(add(payload, 0x1a80), 0x000000000000000000000000000000000c2119692c5a14f201e2cd1824a99d60) // fixed_comms[11].y_hi
            mstore(add(payload, 0x1aa0), 0xe9858ababb4e760ade0acb19b9ce6abf9f6e86ccf941b5a3cd5dbe631c8044f7) // fixed_comms[11].y_lo
            // Fixed-column commitment 12, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1ac0), 0x000000000000000000000000000000000bef976e6dc0ab5bce553105031bfbe3) // fixed_comms[12].x_hi
            mstore(add(payload, 0x1ae0), 0x7691b91e47c912dd260c6ab7e8fcfd333fd3486f3953792a93227d0e07ed691b) // fixed_comms[12].x_lo
            mstore(add(payload, 0x1b00), 0x0000000000000000000000000000000012525543c64b7b5a17023d5378449903) // fixed_comms[12].y_hi
            mstore(add(payload, 0x1b20), 0x0ab479abe1964a3a00003581563d0a26d3e6344868a0a3cfb23a72837543db65) // fixed_comms[12].y_lo
            // Fixed-column commitment 13, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1b40), 0x000000000000000000000000000000000aa0e653a22afc5a883adf2001ab3477) // fixed_comms[13].x_hi
            mstore(add(payload, 0x1b60), 0xa80876b016c9526e882e1fa454eebebf42c2a6c088a85676c4fe3a61a00784fd) // fixed_comms[13].x_lo
            mstore(add(payload, 0x1b80), 0x0000000000000000000000000000000012f0e412515cd47537a04e59b81a5fda) // fixed_comms[13].y_hi
            mstore(add(payload, 0x1ba0), 0xed97084efda5a9f7ac11a5c1d7a72d25d857af1a9fcfddab40061e03df045e3b) // fixed_comms[13].y_lo
            // Fixed-column commitment 14, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1bc0), 0x000000000000000000000000000000001891d6a60ae5fe3447d733ec95140cd3) // fixed_comms[14].x_hi
            mstore(add(payload, 0x1be0), 0x74539ec234887a8d76d02c285bf50ebab5f498e3f5325b5668443e1298ce5482) // fixed_comms[14].x_lo
            mstore(add(payload, 0x1c00), 0x000000000000000000000000000000000cf15dc75c57e3b550c1f03f01928af0) // fixed_comms[14].y_hi
            mstore(add(payload, 0x1c20), 0x92b8fa3678df4a227800c880cdca89752b9823ce5f2e30fea23bf35cca8f7b48) // fixed_comms[14].y_lo
            // Fixed-column commitment 15, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1c40), 0x0000000000000000000000000000000018c018f644973bc9aad8dd9775fa8307) // fixed_comms[15].x_hi
            mstore(add(payload, 0x1c60), 0xdf6a22ae162a4dd03d1a2e95428f1c2283363772399c6b6909d17fa608039b97) // fixed_comms[15].x_lo
            mstore(add(payload, 0x1c80), 0x0000000000000000000000000000000013aeae2e5b7ca480b8eba4714542708c) // fixed_comms[15].y_hi
            mstore(add(payload, 0x1ca0), 0xb96b2eb4030ec47a7ba18560b89a546a1b3bc1a947a07dcfd043752e835d9f08) // fixed_comms[15].y_lo
            // Fixed-column commitment 16, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1cc0), 0x000000000000000000000000000000000f1b7cdd0ed3fd1167e2952be4712b9f) // fixed_comms[16].x_hi
            mstore(add(payload, 0x1ce0), 0x8243168e40c71ac19b6af2b0819f79a35675575131af50d458e2f1078eb3ac88) // fixed_comms[16].x_lo
            mstore(add(payload, 0x1d00), 0x0000000000000000000000000000000016cc9413ea6c4d8cfc0f1f8d92a0bcd8) // fixed_comms[16].y_hi
            mstore(add(payload, 0x1d20), 0x3584ab7771fcf462538c54621d1075692e51f0ae8686eb726437ac8eabe58ab2) // fixed_comms[16].y_lo
            // Fixed-column commitment 17, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1d40), 0x000000000000000000000000000000000ef02c3b4f6436d636dda800eba32678) // fixed_comms[17].x_hi
            mstore(add(payload, 0x1d60), 0x15fd307174fc31c29f8b65ed838c429dadb151000ae825b14c5c75a045033856) // fixed_comms[17].x_lo
            mstore(add(payload, 0x1d80), 0x0000000000000000000000000000000005b3675dd446e0d7f8507ed7b610ce99) // fixed_comms[17].y_hi
            mstore(add(payload, 0x1da0), 0xfc0ff63ee22252ed9cfbcb2615c97bb0b687461909040261140db6e51af365c8) // fixed_comms[17].y_lo
            // Fixed-column commitment 18, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1dc0), 0x0000000000000000000000000000000017e921e4ab920b5283aea2c942b1095b) // fixed_comms[18].x_hi
            mstore(add(payload, 0x1de0), 0xf4fcaff198b06727f70f4056b54c32441b821f78052367255b98267e97de4fff) // fixed_comms[18].x_lo
            mstore(add(payload, 0x1e00), 0x0000000000000000000000000000000008e48d9be2a663a04aa7fadc533e22a2) // fixed_comms[18].y_hi
            mstore(add(payload, 0x1e20), 0x30e9700a48d6a688f1a76e7a178474b6a8bb0fa9f695eb85315943969cac0625) // fixed_comms[18].y_lo
            // Fixed-column commitment 19, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1e40), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[19].x_hi
            mstore(add(payload, 0x1e60), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[19].x_lo
            mstore(add(payload, 0x1e80), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[19].y_hi
            mstore(add(payload, 0x1ea0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[19].y_lo
            // Fixed-column commitment 20, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1ec0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[20].x_hi
            mstore(add(payload, 0x1ee0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[20].x_lo
            mstore(add(payload, 0x1f00), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[20].y_hi
            mstore(add(payload, 0x1f20), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[20].y_lo
            // Fixed-column commitment 21, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1f40), 0x00000000000000000000000000000000137c7a4380b9facda614dcbb721c338c) // fixed_comms[21].x_hi
            mstore(add(payload, 0x1f60), 0x0584b51de5284425c900888c567ca26320f551d32dc4a181b350f2c5540b6789) // fixed_comms[21].x_lo
            mstore(add(payload, 0x1f80), 0x000000000000000000000000000000000e972efc9236fb47a9987caa5c9719c7) // fixed_comms[21].y_hi
            mstore(add(payload, 0x1fa0), 0x48a3652b4c0d8605be47f9ee5ac3babab28f788c6f5f7d4c51d6a7d82863c5d0) // fixed_comms[21].y_lo
            // Fixed-column commitment 22, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1fc0), 0x0000000000000000000000000000000011cc1edec4bb2507581fddcf665a3d04) // fixed_comms[22].x_hi
            mstore(add(payload, 0x1fe0), 0xa68982f69fd62051107760cba7c5112f1099eeba12d65c9201ee9cb57595891e) // fixed_comms[22].x_lo
            mstore(add(payload, 0x2000), 0x000000000000000000000000000000001345e12a6693b11063f103cfc01d652d) // fixed_comms[22].y_hi
            mstore(add(payload, 0x2020), 0xdd2d5901d254eb4991307755b3f79a3c88f8d3563b0bdec57209454eecc18cd0) // fixed_comms[22].y_lo
            // Fixed-column commitment 23, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2040), 0x000000000000000000000000000000000474131ccbdc29ab27a858c91619b912) // fixed_comms[23].x_hi
            mstore(add(payload, 0x2060), 0x27b8ad56db7ccbe3768c51351dcb2ffeb911a073cd24776073a9ffa3a2266891) // fixed_comms[23].x_lo
            mstore(add(payload, 0x2080), 0x00000000000000000000000000000000018d5131eec2672a0d25c2d9edeaacb9) // fixed_comms[23].y_hi
            mstore(add(payload, 0x20a0), 0x077006d285f3818b5382b4707284d329f88846444119d9e2977a11dfec3ce3b9) // fixed_comms[23].y_lo
            // Fixed-column commitment 24, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x20c0), 0x0000000000000000000000000000000013c1c6500722f17ae51f0b2d7a018e85) // fixed_comms[24].x_hi
            mstore(add(payload, 0x20e0), 0x7f524f152d3c26b6a41bcf05df4c5fa00ffaf073b4c174cdf0423400d5e875be) // fixed_comms[24].x_lo
            mstore(add(payload, 0x2100), 0x000000000000000000000000000000000d31b737efaa4afd9ef69664c26571f1) // fixed_comms[24].y_hi
            mstore(add(payload, 0x2120), 0x3c323469eb574ed28da6273ffdde43f235a85eb9498b9d17ee21ed6712ed4bd8) // fixed_comms[24].y_lo
            // Fixed-column commitment 25, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2140), 0x000000000000000000000000000000000ad6fe5a6973647c374aa49c7285bee2) // fixed_comms[25].x_hi
            mstore(add(payload, 0x2160), 0xf0caef88e86e0770b88c373d3ed03daf18832c6c1d1dcf0271fe77f0b3b13618) // fixed_comms[25].x_lo
            mstore(add(payload, 0x2180), 0x00000000000000000000000000000000024eecef4bf308a351ccf12f66d9decb) // fixed_comms[25].y_hi
            mstore(add(payload, 0x21a0), 0x61f6b06713b2fb5edfeeb8feddbf08a692ebf5eec543b15c1fe57f6359781400) // fixed_comms[25].y_lo
            // Fixed-column commitment 26, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x21c0), 0x0000000000000000000000000000000013c26f4b432c7a75a552c765fd1b0076) // fixed_comms[26].x_hi
            mstore(add(payload, 0x21e0), 0x52ae0d180471b27e0d2e422229cf43c02afd5feb6e69fcf2be31e7a0221c62b5) // fixed_comms[26].x_lo
            mstore(add(payload, 0x2200), 0x000000000000000000000000000000000cb99a7f57e64742184e30a0a0c55b06) // fixed_comms[26].y_hi
            mstore(add(payload, 0x2220), 0x773e1a1fef9b3fe4c04bfdfbff19d0bec79b41996623dfdcb2b9a9676cf082a4) // fixed_comms[26].y_lo
            // Fixed-column commitment 27, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2240), 0x000000000000000000000000000000000d068039b11217adcfad2d1db1f4ec33) // fixed_comms[27].x_hi
            mstore(add(payload, 0x2260), 0x532d533c9452250dd72c000191bc3bd67238cd84aa960df0ffa326fb23883536) // fixed_comms[27].x_lo
            mstore(add(payload, 0x2280), 0x00000000000000000000000000000000145ad2df2206ab499883d2d51aacfcad) // fixed_comms[27].y_hi
            mstore(add(payload, 0x22a0), 0x3775bfb3e745f3b379134f01278f0b21c0126cbd350733f484aa88a834fa108b) // fixed_comms[27].y_lo
            // Fixed-column commitment 28, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x22c0), 0x000000000000000000000000000000000c3563da6243a154de314f28e8327a4e) // fixed_comms[28].x_hi
            mstore(add(payload, 0x22e0), 0x3ec3b0647ceae3f60adacb2eaf477770687098160decd308a3ffae91605f91c3) // fixed_comms[28].x_lo
            mstore(add(payload, 0x2300), 0x000000000000000000000000000000000051195415932539eff2cf12e3be2a82) // fixed_comms[28].y_hi
            mstore(add(payload, 0x2320), 0x90cb3b922f15f25b8b8b966adf2fdb2055e3920880093457114f149b6c31ead6) // fixed_comms[28].y_lo
            // Fixed-column commitment 29, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2340), 0x0000000000000000000000000000000011d6d82796a8ff6aa7b3f0beb5cbbb31) // fixed_comms[29].x_hi
            mstore(add(payload, 0x2360), 0x525505ea49e2c4b13c6162a51bcc64d301e1ba029a6e167ca0cd11444cadabca) // fixed_comms[29].x_lo
            mstore(add(payload, 0x2380), 0x0000000000000000000000000000000000d265b52b585e53b8730cc4ae8b5f07) // fixed_comms[29].y_hi
            mstore(add(payload, 0x23a0), 0x7bc42981f9fe42389e8daf13d2bd76f397bea4cba77251bbbf548e338eb5ee79) // fixed_comms[29].y_lo
            // Fixed-column commitment 30, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x23c0), 0x000000000000000000000000000000000c0c1282a3a22c5b0ada9f4eed12c6bb) // fixed_comms[30].x_hi
            mstore(add(payload, 0x23e0), 0xaa98a95545df11b65f1949784c893706c4c0eb6d70e971a0bae91a9c11e72bfd) // fixed_comms[30].x_lo
            mstore(add(payload, 0x2400), 0x0000000000000000000000000000000016be9397f4c32d678573547f7a53c13f) // fixed_comms[30].y_hi
            mstore(add(payload, 0x2420), 0x9a89d6d4d24bf37c5a7c225a5fdb3f1e6f020fe122a86eb43f44566456adf417) // fixed_comms[30].y_lo
            // Fixed-column commitment 31, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2440), 0x00000000000000000000000000000000092e3dbc6934efcafe83377d8066c87b) // fixed_comms[31].x_hi
            mstore(add(payload, 0x2460), 0xac81d0e001e6b1fdfbb26ab8e6dd29d6d1362d71928925aa49e3a13067147324) // fixed_comms[31].x_lo
            mstore(add(payload, 0x2480), 0x000000000000000000000000000000000fe2b33d24506a33ec81c8728ac7569b) // fixed_comms[31].y_hi
            mstore(add(payload, 0x24a0), 0xa0bccdea400b7e456db0b01bdbd323ff12c5dc90e8ff893d1054094dea0a3c7e) // fixed_comms[31].y_lo
            // Fixed-column commitment 32, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x24c0), 0x000000000000000000000000000000000469b154b099013b20dd192dd29491a6) // fixed_comms[32].x_hi
            mstore(add(payload, 0x24e0), 0x7654be9daba9d18882828ad024fa2e288d14881da66930e085b79b940b724423) // fixed_comms[32].x_lo
            mstore(add(payload, 0x2500), 0x000000000000000000000000000000000675eced51a0715749d29e8ddc2ebce8) // fixed_comms[32].y_hi
            mstore(add(payload, 0x2520), 0x868c3f39a3f4dfe51abff72580fe22ee4d45503501d6d3a3b5313c436487b2f3) // fixed_comms[32].y_lo
            // Fixed-column commitment 33, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2540), 0x000000000000000000000000000000000dce16763ba1abbc37579785856e454c) // fixed_comms[33].x_hi
            mstore(add(payload, 0x2560), 0xe1b2a2b9adf890d87f7101289b73295630444edaf226ae4b6e5dab71892fe54e) // fixed_comms[33].x_lo
            mstore(add(payload, 0x2580), 0x000000000000000000000000000000000f57da7c136bef8523e566514282cb83) // fixed_comms[33].y_hi
            mstore(add(payload, 0x25a0), 0xccfe5cae21097f3df5490abc3669639c696766f73f8f14a85c9e29e93716b1a7) // fixed_comms[33].y_lo
            // Fixed-column commitment 34, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x25c0), 0x000000000000000000000000000000001625d486b7319368c512f1bacb2e8eb3) // fixed_comms[34].x_hi
            mstore(add(payload, 0x25e0), 0x6eced5cc13d30e77ae1cbe5d1421c5e47e40124c5e86cbb10d2637eafed5789e) // fixed_comms[34].x_lo
            mstore(add(payload, 0x2600), 0x00000000000000000000000000000000054a6338c414f3ec435c214cf745101f) // fixed_comms[34].y_hi
            mstore(add(payload, 0x2620), 0xbca4e319de3dfbbcb0604b594217bbe45065c141a0f046eafc60f155ed668380) // fixed_comms[34].y_lo
            // Fixed-column commitment 35, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2640), 0x0000000000000000000000000000000004954c6b379999727ad83f5c7b9b6cca) // fixed_comms[35].x_hi
            mstore(add(payload, 0x2660), 0x81a183c3aa9f4b25baa2d3997085568416340ea33b8c08f56c26ce7d2ec0d39b) // fixed_comms[35].x_lo
            mstore(add(payload, 0x2680), 0x000000000000000000000000000000000d8f77a75cc8219877f3853a8c41ea93) // fixed_comms[35].y_hi
            mstore(add(payload, 0x26a0), 0x861795447d53474e39ea2df0f19dbccc105e2b92b1328e740c4acfb1de9e7c4e) // fixed_comms[35].y_lo
            // Fixed-column commitment 36, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x26c0), 0x0000000000000000000000000000000003cd5e717eb04e40d14bb32a2d8256e0) // fixed_comms[36].x_hi
            mstore(add(payload, 0x26e0), 0xa5684aaf18e3c00b8e0aad2cfeb4d35833d34b44f22365495d96f76edbd6672b) // fixed_comms[36].x_lo
            mstore(add(payload, 0x2700), 0x000000000000000000000000000000001323be9264f2204727d2ea4842f3ff6b) // fixed_comms[36].y_hi
            mstore(add(payload, 0x2720), 0x2a4ca3a4f28cd1ad444854c0f9ac4a01a1cf86714003d0a172b83fdedafcc3b3) // fixed_comms[36].y_lo
            // Fixed-column commitment 37, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2740), 0x0000000000000000000000000000000004a1aad729d94917536651b1828013e0) // fixed_comms[37].x_hi
            mstore(add(payload, 0x2760), 0xc1fe7c03a8993c2909e813863241536b2a0c20b9e370b376ad43066ac20a42d9) // fixed_comms[37].x_lo
            mstore(add(payload, 0x2780), 0x0000000000000000000000000000000004b95d54d7957fd3724df7576aa3727f) // fixed_comms[37].y_hi
            mstore(add(payload, 0x27a0), 0xfeb3a92f48c8078977396f0250d77848d4efdaf15f475c9ecff6cac9d7e8eff3) // fixed_comms[37].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x27c0), 0x0000000000000000000000000000000015648ad57e9f06ae8f175c4e37243d36) // permutation_comms[0].x_hi
            mstore(add(payload, 0x27e0), 0x550ba164a32985d537c0372113d551e2242fd17d92e62c079e5edd60e942564e) // permutation_comms[0].x_lo
            mstore(add(payload, 0x2800), 0x000000000000000000000000000000000e7d5d5a1d8818f99624e8c372f60815) // permutation_comms[0].y_hi
            mstore(add(payload, 0x2820), 0xe61d8b84ef872035668aefb7d14e8ae2e84e03327372d29824bc09d01009beac) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2840), 0x000000000000000000000000000000000f0a2723c67ec9e0230bf82a86896020) // permutation_comms[1].x_hi
            mstore(add(payload, 0x2860), 0x1328871393fc137a0767a49e60a6f90d5560e086d7b6ae4801502a98888b9b79) // permutation_comms[1].x_lo
            mstore(add(payload, 0x2880), 0x0000000000000000000000000000000002420fdff1783c23bf2eab6685b54c27) // permutation_comms[1].y_hi
            mstore(add(payload, 0x28a0), 0x833d2ec03cc291f2d9038b095cc090767fa89cb48978eaa81112b61ede98759a) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x28c0), 0x00000000000000000000000000000000103a2f28a37ddeabee316a1603abdc6b) // permutation_comms[2].x_hi
            mstore(add(payload, 0x28e0), 0xde9a9ac0037aa1d8952d716dcaf55a644a1ec841249c0c6b3c2be5d64445e3f3) // permutation_comms[2].x_lo
            mstore(add(payload, 0x2900), 0x0000000000000000000000000000000006150ef50c71c3116ce4ed7386fe319c) // permutation_comms[2].y_hi
            mstore(add(payload, 0x2920), 0x5e03e7eb3c98f3e2487be79b909c714699bcec75eb0d7d08c3fd54aa4b1800b4) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2940), 0x000000000000000000000000000000001363c109737778d86d1875a060df41e9) // permutation_comms[3].x_hi
            mstore(add(payload, 0x2960), 0xcabea6972b617fc3937e93e65d9cdde2d8592742bdcdb1173ee6591ba2535303) // permutation_comms[3].x_lo
            mstore(add(payload, 0x2980), 0x00000000000000000000000000000000125ceaf57aa086a6c85180e3f673141d) // permutation_comms[3].y_hi
            mstore(add(payload, 0x29a0), 0xf0677afd8be7631dd9543ff1e9d218e942fc9505271622b7e590a4e26b6ee3f8) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x29c0), 0x00000000000000000000000000000000032651ce68558a2b3052108351032a97) // permutation_comms[4].x_hi
            mstore(add(payload, 0x29e0), 0xd376f02056f55387f8feab57f3721ca73e01d26534690e900c1558520efd5d23) // permutation_comms[4].x_lo
            mstore(add(payload, 0x2a00), 0x000000000000000000000000000000000a575bc7867f5b21f18eca2fcd6376b2) // permutation_comms[4].y_hi
            mstore(add(payload, 0x2a20), 0x2c545b12ab040f0396df2182a355c31e2668f2acfe30d9b0aac13e2ab956fc4a) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2a40), 0x0000000000000000000000000000000007a26582c4cfe7068449e5ac4789f5bb) // permutation_comms[5].x_hi
            mstore(add(payload, 0x2a60), 0xc4fb2eeba781f70e54e16a7e4a3633a526b928a6666f81317d801feb06f24d53) // permutation_comms[5].x_lo
            mstore(add(payload, 0x2a80), 0x000000000000000000000000000000000bfa72146bc027e34fa9755aeabb5dde) // permutation_comms[5].y_hi
            mstore(add(payload, 0x2aa0), 0x071b80f596c8f7c505765bd9fa375e1be5778bcf80fc89b4f3d25a2d9df44b49) // permutation_comms[5].y_lo
            // Permutation commitment 6, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2ac0), 0x00000000000000000000000000000000124eda5fd162904f0dcccbd27758b3a4) // permutation_comms[6].x_hi
            mstore(add(payload, 0x2ae0), 0x44665d36c1ca8b89be7b001dfcee9580128f658dd8698847db0776894f671ba5) // permutation_comms[6].x_lo
            mstore(add(payload, 0x2b00), 0x0000000000000000000000000000000006b996c259c4f9a16537008883be9a3f) // permutation_comms[6].y_hi
            mstore(add(payload, 0x2b20), 0x1c751bfd1d83b6757cc6b39cefb188e8e6d86de8f73620d5e4a61ec07ec06d4d) // permutation_comms[6].y_lo
            // Permutation commitment 7, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2b40), 0x0000000000000000000000000000000019322582ff9edec5306eca2012a82cf7) // permutation_comms[7].x_hi
            mstore(add(payload, 0x2b60), 0x4cb62589fd2c73825013e859a00b3661e047229e47ad94a4ab5f4ac2dc9cac75) // permutation_comms[7].x_lo
            mstore(add(payload, 0x2b80), 0x000000000000000000000000000000000e8aa3cfc808063a90e0c23aa111b94a) // permutation_comms[7].y_hi
            mstore(add(payload, 0x2ba0), 0xd45718cd3b1babeef26fb3e08653df9d7f5963e2be6da772f8d0eb95970a0125) // permutation_comms[7].y_lo
            // Permutation commitment 8, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2bc0), 0x00000000000000000000000000000000127c31117b5c79108721ecc9a5416e01) // permutation_comms[8].x_hi
            mstore(add(payload, 0x2be0), 0x477a9e0ae74b7c9ca5e6f505edd2f2a3c752266aa6630d5e4dfa95ba361d608a) // permutation_comms[8].x_lo
            mstore(add(payload, 0x2c00), 0x0000000000000000000000000000000016f19b435d2ed432454d569626117fe8) // permutation_comms[8].y_hi
            mstore(add(payload, 0x2c20), 0x4e4d7a6bd2b492bea4dff0b310c5a01af042541137263e155bf17af15b38d2de) // permutation_comms[8].y_lo
            // Permutation commitment 9, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2c40), 0x0000000000000000000000000000000013499aaf5f57021a59b82d1b5b66dff4) // permutation_comms[9].x_hi
            mstore(add(payload, 0x2c60), 0x751b1f2f88a4229ecb9d86af42f08b760c6294efbfa9d0ce63226b6953022437) // permutation_comms[9].x_lo
            mstore(add(payload, 0x2c80), 0x00000000000000000000000000000000077f97251fc2df3cf6c52eb73fee9c52) // permutation_comms[9].y_hi
            mstore(add(payload, 0x2ca0), 0x038781723057784869756bb6a601ccd3fda0ae5ae0ead210140bf987c5c5e4fc) // permutation_comms[9].y_lo
            // Permutation commitment 10, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2cc0), 0x0000000000000000000000000000000017c7937dee7031a9bdba97783a467440) // permutation_comms[10].x_hi
            mstore(add(payload, 0x2ce0), 0xa9544b221d1e07e98327eef309551aa01757df829903c12da1868828a4f29b53) // permutation_comms[10].x_lo
            mstore(add(payload, 0x2d00), 0x00000000000000000000000000000000073973ba63bb3fc32fb833a9fabfaf7b) // permutation_comms[10].y_hi
            mstore(add(payload, 0x2d20), 0x469ed78208304c6923e738976ae4510b9cea5be7733496cb2b3959dec713d6cc) // permutation_comms[10].y_lo
            // Permutation commitment 11, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2d40), 0x000000000000000000000000000000000f03ca124bd7da2f65f2427cae47e524) // permutation_comms[11].x_hi
            mstore(add(payload, 0x2d60), 0x8736a0633d01b49c9b4ee565cd3f6085cc16d64156a979c74fdcf0ab775864f3) // permutation_comms[11].x_lo
            mstore(add(payload, 0x2d80), 0x00000000000000000000000000000000140bb85b012f153b7b0af329625361bc) // permutation_comms[11].y_hi
            mstore(add(payload, 0x2da0), 0x649e2a3222bb3f5f24688945712e767d6b5836548527d77135702bf4d1b05a6e) // permutation_comms[11].y_lo
            // Permutation commitment 12, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2dc0), 0x0000000000000000000000000000000017d74635822068fde2b36247874907bf) // permutation_comms[12].x_hi
            mstore(add(payload, 0x2de0), 0x6f084a1f2742fd359587d024c763b3538cc2a45647c25c9bb9884e9d11226342) // permutation_comms[12].x_lo
            mstore(add(payload, 0x2e00), 0x000000000000000000000000000000000d4484a2241453468e9dad16d02d78c2) // permutation_comms[12].y_hi
            mstore(add(payload, 0x2e20), 0x4bb05d12f6f61f56c2657d6cb02ac3bda6769fe3a381ab77b8adc5c9ddae087f) // permutation_comms[12].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x2e41)
        }
    }
}