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
            mstore(add(payload, 0x0000), 0x12274627639fdcc6702be979754eafa67dee59beb4afa9bbbc878a347863ecb9) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000013) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000014) // k
            mstore(add(payload, 0x0060), 0x73eda0144f284aae5b6554d46c21576b363d4ec725be2bff1a400fff00001001) // n_inv
            mstore(add(payload, 0x0080), 0x03e1c54bcb947035a57a6e07cb98de4a2f69e02d265e09d9fece7e0e39898d4b) // omega
            mstore(add(payload, 0x00a0), 0x6c39442eade0092768ac033fa6f608750624a1bb17dbc026ef97c3573a28fc8c) // omega_inv
            mstore(add(payload, 0x00c0), 0x2a0ccbaa0613f093f2bb6e97859513f0b613d8587eaa92db9e5604b8d6b68d45) // omega_inv_to_l
            mstore(add(payload, 0x00e0), 0x0000000000000000000000000000000000000000000000000000000000000001) // has_accumulator
            mstore(add(payload, 0x0100), 0x000000000000000000000000000000000000000000000000000000000000000b) // acc_offset
            mstore(add(payload, 0x0120), 0x0000000000000000000000000000000000000000000000000000000000000007) // num_acc_limbs
            mstore(add(payload, 0x0140), 0x0000000000000000000000000000000000000000000000000000000000000038) // num_acc_limb_bits
            mstore(add(payload, 0x0160), 0xe62825976d0eeca512c64d0960812ac80fdde22b5592c25a7a530468eab0df81) // quotient_manifest_hash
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
            mstore(add(payload, 0x0420), 0x5e1d3dbecda6214343e24a47f45c5d033197ad01b65a730af95dc57e90c49140) // quotient_const
            mstore(add(payload, 0x0440), 0x6bd72f9cfc53af9d931896e77ea5c61244cb6d5fae8954f37dc7b9002f5aa78a) // quotient_const
            mstore(add(payload, 0x0460), 0x4997c5aa3a5fa07bcaf880a9054bef831effbd9cd58e46d9bb4fb88ef99de0db) // quotient_const
            mstore(add(payload, 0x0480), 0x00bbe1fbe9ef1e2d62490b03a82bf9ef10f5e9b2323033669cf6c50481f63e05) // quotient_const
            mstore(add(payload, 0x04a0), 0x0000000000000000000000000000000000000000000000000100000000000000) // quotient_const
            mstore(add(payload, 0x04c0), 0x0000000000000000000000000000000000010000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x04e0), 0x0000000000000000000000000000000000000000000000000000000400000000) // quotient_const
            mstore(add(payload, 0x0500), 0x0000000000000000000000000000000000000000040000000000000000000000) // quotient_const
            mstore(add(payload, 0x0520), 0x0000000000000000000000000000000000000000000000000000000000001000) // quotient_const
            mstore(add(payload, 0x0540), 0x0000000000000000000000000000000000000000000000100000000000000000) // quotient_const
            mstore(add(payload, 0x0560), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000) // quotient_const
            mstore(add(payload, 0x0580), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefeffffff00000001) // quotient_const
            mstore(add(payload, 0x05a0), 0x73eda753299d7d483339d80809a1d80553bca402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x05c0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffb00000001) // quotient_const
            mstore(add(payload, 0x05e0), 0x73eda753299d7d483339d80809a1d80553bda402fbfe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x0600), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffefffff001) // quotient_const
            mstore(add(payload, 0x0620), 0x73eda753299d7d483339d80809a1d80553bda402fffe5beeffffffff00000001) // quotient_const
            mstore(add(payload, 0x0640), 0x00000000000000000000000000000010ff0726c5de281020ad8016cf6f691213) // quotient_const
            mstore(add(payload, 0x0660), 0x0000000000000000000000000000002c64068790f917282347187665718b04c8) // quotient_const
            mstore(add(payload, 0x0680), 0x00000000000000000000000000000027241bb5338dce8a77499428839473bf3a) // quotient_const
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000002b7c4a26a1c7ae6fc4b499d04e4a463c4b) // quotient_const
            mstore(add(payload, 0x06c0), 0x000000000000000000000000000000274bc40fcf526be95333a8c22c79465298) // quotient_const
            mstore(add(payload, 0x06e0), 0x0000000000000000000000000000002a5ee6db49930276e2939d1c43ac82f744) // quotient_const
            mstore(add(payload, 0x0700), 0x73eda753299d7d483339d80809a1d7edd77e26c51c38afb5debf8afa00c15cc3) // quotient_const
            mstore(add(payload, 0x0720), 0x73eda753299d7d483339d80809a1d7c553bda402fffe5bfeffffffff00000002) // quotient_const
            mstore(add(payload, 0x0740), 0x73eda753299d7d483339d80809a1d80553bda402fffe53ebc627fffef6280001) // quotient_const
            mstore(add(payload, 0x0760), 0x0000000000000000000001000000000000000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0780), 0x0000000100000000000000000000000000000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x07a0), 0x6bc66e553973f396854f5626172ba135587d41e37a68209402355093fdcaaf6c) // quotient_const
            mstore(add(payload, 0x07c0), 0x63f31e3f446953960c9d6964474300df43ab29179970f642a28e39d6c883c74b) // quotient_const
            mstore(add(payload, 0x07e0), 0x73eda753299d7d483339d70809a1d80553bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x0800), 0x73eda752299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x0820), 0x082738fdf02989b1adea81e1f27636cffb40621f85963b6afdcaaf6b02355095) // quotient_const
            mstore(add(payload, 0x0840), 0x0ffa8913e53429b2269c6ea3c25ed72610127aeb668d65bc5d71c628377c38b6) // quotient_const
            mstore(add(payload, 0x0860), 0x01ec1c0519185dfe86132d479c76d0786e1e037d0b05ca47648a1c5d29492c9b) // quotient_const
            mstore(add(payload, 0x0880), 0x1e179025ca2470882b34e63940ccbd7ad9090bf414d43b696e093b5a8782528f) // quotient_const
            mstore(add(payload, 0x08a0), 0x4298bfee9a84c8ef8e83702075cb1abeb576f146636342e3db9ea6b0a4adf29d) // quotient_const
            mstore(add(payload, 0x08c0), 0x3c83b078e9abed278d042acc8f3bd21e228716f04be96af8025da860e2d1bba9) // quotient_const
            mstore(add(payload, 0x08e0), 0x427868260f487d1ef07edaadf37f5dbe705bd1318290f2577ae756b009c24f11) // quotient_const
            mstore(add(payload, 0x0900), 0x03020e6a35e595abd22838beeadc45cfcb0545d85ca0ab2c59d44c203fac84a7) // quotient_const
            mstore(add(payload, 0x0920), 0x000000000000000000000000000000000000000000000000d201000000010000) // quotient_const
            mstore(add(payload, 0x0940), 0x0000000100001b7c3f8d3fe3c5b448f1bdeb2ae34698b72d6ce966fc208c05ed) // quotient_const
            mstore(add(payload, 0x0960), 0x73eda753299d7d483339d80809a1d7fd4057a4c12f26d1c1778e3360a6820001) // quotient_const
            mstore(add(payload, 0x0980), 0x057797fa7060856f215654ff11006fe0acf6a437e9477bf6f782dfac86f2cf75) // quotient_const
            mstore(add(payload, 0x09a0), 0x0000000000000000000000000000000000000000000000000000000000000002) // quotient_const
            mstore(add(payload, 0x09c0), 0x0000000000000000000000000000000000000000000000000200000000000000) // quotient_const
            mstore(add(payload, 0x09e0), 0x0000000000000000000000000000000000020000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0a00), 0x73eda753299d7d483339d80809a1d7e13511a4044eaa5bff4600ffff00005556) // quotient_const
            mstore(add(payload, 0x0a20), 0x73eda753299d7d483339d80809a1d7c553bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x0a40), 0x73eda753299d7d483339d80809a1d7d340dd972492de594de627fffefcb80349) // quotient_const
            mstore(add(payload, 0x0a60), 0x73eda753299d7d483339d80809a1d7dbdc391ab4d8ac003bbd48021b82456c9b) // quotient_const
            mstore(add(payload, 0x0a80), 0x73eda753299d7d483339d80809a1d7d1448ee5caf5eefcffbc9fabc57759e23f) // quotient_const
            mstore(add(payload, 0x0aa0), 0x73eda753299d7d483339d80809a1d80418c74cc18bb28443d3978d1fd47ffce1) // quotient_const
            mstore(add(payload, 0x0ac0), 0x0000000000000000000000000000006425c019bcda40056233b00000068ff970) // quotient_const
            mstore(add(payload, 0x0ae0), 0x00000000000000000000000000000052ef09129c4ea4b786856ffbc6fb7526cc) // quotient_const
            mstore(add(payload, 0x0b00), 0x73eda753299d7d483339d80809a1d7d89a085d30fc8a7106a170ac2377c34ab9) // quotient_const
            mstore(add(payload, 0x0b20), 0x73eda753299d7d483339d80809a1d7f8ce65bb936f2d836012914aca65f077e1) // quotient_const
            mstore(add(payload, 0x0b40), 0x000000000000000000000000000000681e5d7c70141ebdfe86c0a873114c3b84) // quotient_const
            mstore(add(payload, 0x0b60), 0x000000000000000000000000000000297784894e27525bc342b7fde37dba9366) // quotient_const
            mstore(add(payload, 0x0b80), 0x0000000000000000000000000000000275ecae82e897af7658d0e5be57000640) // quotient_const
            mstore(add(payload, 0x0ba0), 0x000000000000000000000000000000013af65741744bd7bb2c6872df2b800320) // quotient_const
            mstore(add(payload, 0x0bc0), 0x00000000000000000000000000000059736a8da406e7d5f0bd1ea7b710796a90) // quotient_const
            mstore(add(payload, 0x0be0), 0x0000000000000000000000000000000c8557e86f90d0d89eed6eb5349a0f8820) // quotient_const
            mstore(add(payload, 0x0c00), 0x0453ae02a5f228d8f956b5eab4fc92bbeea5eb26b6ae4b42b4fdfcfdf026aa22) // quotient_const
            mstore(add(payload, 0x0c20), 0x0000000000000000000000000000000000000000000000000000000800000000) // quotient_const
            mstore(add(payload, 0x0c40), 0x0000000000000000000000000000000000000000080000000000000000000000) // quotient_const
            mstore(add(payload, 0x0c60), 0x0000000000000000000000000000000000000000000000000000000000002000) // quotient_const
            mstore(add(payload, 0x0c80), 0x0000000000000000000000000000000000000000000000200000000000000000) // quotient_const
            mstore(add(payload, 0x0ca0), 0x73eda753299d7d483339d80809a1d7f454b67d3d21d64bde527fe92f9096edee) // quotient_const
            mstore(add(payload, 0x0cc0), 0x73eda753299d7d483339d80809a1d7d8efb71c7206e733dbb8e789998e74fb39) // quotient_const
            mstore(add(payload, 0x0ce0), 0x73eda753299d7d483339d80809a1d7de2fa1eecf722fd187b66bd77b6b8c40c7) // quotient_const
            mstore(add(payload, 0x0d00), 0x73eda753299d7d483339d80809a1d7d9d7737d61384fec3a4b662fb0b5b9c3b6) // quotient_const
            mstore(add(payload, 0x0d20), 0x73eda753299d7d483339d80809a1d7de07f99433ad9272abcc573dd286b9ad69) // quotient_const
            mstore(add(payload, 0x0d40), 0x73eda753299d7d483339d80809a1d7daf4d6c8b96cfbe51c6c62e3bb537d08bd) // quotient_const
            mstore(add(payload, 0x0d60), 0x00000000000000000000000000000021fe0e4d8bbc5020415b002d9eded22426) // quotient_const
            mstore(add(payload, 0x0d80), 0x00000000000000000000000000000058c80d0f21f22e50468e30eccae3160990) // quotient_const
            mstore(add(payload, 0x0da0), 0x0000000000000000000000000000004e48376a671b9d14ee9328510728e77e74) // quotient_const
            mstore(add(payload, 0x0dc0), 0x00000000000000000000000000000056f8944d438f5cdf896933a09c948c7896) // quotient_const
            mstore(add(payload, 0x0de0), 0x0000000000000000000000000000004e97881f9ea4d7d2a667518458f28ca530) // quotient_const
            mstore(add(payload, 0x0e00), 0x73eda753299d7d4833351088b4af7508df8b737010b26e15294bfcbb9194fffd) // quotient_const
            mstore(add(payload, 0x0e20), 0x0000000000000000000002000000000000000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0e40), 0x0000000200000000000000000000000000000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x0e60), 0x639f3557494a69e4d764d44424b56a655d3cdfc3f4d1e529046aa128fb955ed7) // quotient_const
            mstore(add(payload, 0x0e80), 0x53f8952b5f3529e3e600fac084e429b93398ae2c32e39086451c73ae91078e95) // quotient_const
            mstore(add(payload, 0x0ea0), 0x72018b4e10851f49ad26aac06d2b078ce59fa085f4f891b79b75e3a1d6b6d366) // quotient_const
            mstore(add(payload, 0x0ec0), 0x55d6172d5f790cc00804f1cec8d51a8a7ab4980eeb2a209591f6c4a4787dad72) // quotient_const
            mstore(add(payload, 0x0ee0), 0x3154e7648f18b458a4b667e793d6bd469e46b2bc9c9b191b2461594e5b520d64) // quotient_const
            mstore(add(payload, 0x0f00), 0x3769f6da3ff19020a635ad3b7a6605e731368d12b414f106fda2579e1d2e4458) // quotient_const
            mstore(add(payload, 0x0f20), 0x31753f2d1a55002942bafd5a16227a46e361d2d17d6d69a78518a94ef63db0f0) // quotient_const
            mstore(add(payload, 0x0f40), 0x70eb98e8f3b7e79c61119f491ec5923588b85e2aa35db0d2a62bb3dec0537b5a) // quotient_const
            mstore(add(payload, 0x0f60), 0x03d8380a3230bbfd0c265a8f38eda0f0dc3c06fa160b948ec91438ba52925936) // quotient_const
            mstore(add(payload, 0x0f80), 0x3c2f204b9448e1105669cc7281997af5b21217e829a876d2dc1276b50f04a51e) // quotient_const
            mstore(add(payload, 0x0fa0), 0x1143d88a0b6c1496e9cd0838e1f45d7817303e89c6c829c8b73d4d62495be539) // quotient_const
            mstore(add(payload, 0x0fc0), 0x0519b99ea9ba5d06e6ce7d9114d5cc36f15089dd97d479f104bb50c2c5a37751) // quotient_const
            mstore(add(payload, 0x0fe0), 0x110328f8f4f37cf5adc3dd53dd5ce3778cf9fe60052388aff5cead6113849e21) // quotient_const
            mstore(add(payload, 0x1000), 0x057797fa7060856f215655ff11006fee9a1697597c277945ddaadfac83aad2c0) // quotient_const
            mstore(add(payload, 0x1020), 0x0000000000000000000000000000003212e00cde6d2002b119d800000347fcb8) // quotient_const
            mstore(add(payload, 0x1040), 0x000000000000000000000000000000340f2ebe380a0f5eff4360543988a61dc2) // quotient_const
            mstore(add(payload, 0x1060), 0x0000000000000000000000000000002cb9b546d20373eaf85e8f53db883cb548) // quotient_const
            mstore(add(payload, 0x1080), 0x0453ae02a5f228d8f956b6eab50092aaff9ec460d8863b22077de62a80bd8812) // quotient_const
            mstore(add(payload, 0x10a0), 0x73eda753299d7d4833351088b4af7508df8b737010b26601ef73fcbb87bd0000) // quotient_const
            mstore(add(payload, 0x10c0), 0x0aef2ff4e0c10ade42aca9fe2200e00159ed486fd28ef7edef05bf590de59ef3) // quotient_const
            mstore(add(payload, 0x10e0), 0x0000000000000000000000000000000000000000000000000000000000000006) // quotient_const
            mstore(add(payload, 0x1100), 0x0000000000000000000000000000000000000000000000000600000000000000) // quotient_const
            mstore(add(payload, 0x1120), 0x0000000000000000000000000000000000060000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x1140), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffffff) // quotient_const
            mstore(add(payload, 0x1160), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefdffffff00000001) // quotient_const
            mstore(add(payload, 0x1180), 0x73eda753299d7d483339d80809a1d80553bba402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x11a0), 0x0000000000000000000000000000000000000000000000000000000000000003) // quotient_const
            mstore(add(payload, 0x11c0), 0x0000000000000000000000000000000000030000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x11e0), 0x0000000000000000000000000000012c71404d368ec010269b10000013afec50) // quotient_const
            mstore(add(payload, 0x1200), 0x000000000000000000000000000000f8cd1b37d4ebee2693904ff354f25f7464) // quotient_const
            mstore(add(payload, 0x1220), 0x000000000000000000000000000001385b1875503c5c39fb9441f95933e4b28c) // quotient_const
            mstore(add(payload, 0x1240), 0x0000000000000000000000000000007c668d9bea75f71349c827f9aa792fba32) // quotient_const
            mstore(add(payload, 0x1260), 0x0000000000000000000000000000000761c60b88b9c70e630a72b13b050012c0) // quotient_const
            mstore(add(payload, 0x1280), 0x73eda753299d7d483339d80809a1d7a12dfd8a4625be569ccc4ffffef9700691) // quotient_const
            mstore(add(payload, 0x12a0), 0x73eda753299d7d483339d80809a1d7b264b49166b159a4787a900438048ad935) // quotient_const
            mstore(add(payload, 0x12c0), 0x00000000000000000000000000000003b0e305c45ce387318539589d82800960) // quotient_const
            mstore(add(payload, 0x12e0), 0x0000000000000000000000000000010c5a3fa8ec14b781d2375bf725316c3fb0) // quotient_const
            mstore(add(payload, 0x1300), 0x000000000000000000000000000000259007b94eb27289dcc84c1f9dce2e9860) // quotient_const
            mstore(add(payload, 0x1320), 0x73eda753299d7d483339d80809a1d79d35602792ebdf9e00793f578beeb3c47d) // quotient_const
            mstore(add(payload, 0x1340), 0x73eda753299d7d483339d80809a1d802ddd0f5801766ac88a72f1a40a8fff9c1) // quotient_const
            mstore(add(payload, 0x1360), 0x73eda753299d7d483339d80809a1d7abe053165ef916860e42e15847ef869571) // quotient_const
            mstore(add(payload, 0x1380), 0x73eda753299d7d483339d80809a1d7ec490dd323de5caac125229595cbe0efc1) // quotient_const
            mstore(add(payload, 0x13a0), 0x08a75c054be451b1f2ad6bd569f92577dd4bd64d6d5c968569fbf9fbe04d544d) // quotient_const
            mstore(add(payload, 0x13c0), 0x0000000000000000000000000000000000000000000000000000001800000000) // quotient_const
            mstore(add(payload, 0x13e0), 0x0000000000000000000000000000000000000000180000000000000000000000) // quotient_const
            mstore(add(payload, 0x1400), 0x0000000000000000000000000000000000000000000000000000000000006000) // quotient_const
            mstore(add(payload, 0x1420), 0x0000000000000000000000000000000000000000000000600000000000000000) // quotient_const
            mstore(add(payload, 0x1440), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffff700000001) // quotient_const
            mstore(add(payload, 0x1460), 0x73eda753299d7d483339d80809a1d80553bda402f7fe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x1480), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffe001) // quotient_const
            mstore(add(payload, 0x14a0), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bdeffffffff00000001) // quotient_const
            mstore(add(payload, 0x14c0), 0x73eda753299d7d483339d80809a1d7e355af567743ae3bbda4ffd260212ddbdb) // quotient_const
            mstore(add(payload, 0x14e0), 0x73eda753299d7d483339d80809a1d7ac8bb094e10dd00bb871cf13341ce9f671) // quotient_const
            mstore(add(payload, 0x1500), 0x73eda753299d7d483339d80809a1d7b70b86399be46147106cd7aef7d718818d) // quotient_const
            mstore(add(payload, 0x1520), 0x73eda753299d7d483339d80809a1d7ae5b2956bf70a17c7596cc5f626b73876b) // quotient_const
            mstore(add(payload, 0x1540), 0x73eda753299d7d483339d80809a1d7b6bc3584645b26895898ae7ba60d735ad1) // quotient_const
            mstore(add(payload, 0x1560), 0x73eda753299d7d483339d80809a1d7b095efed6fd9f96e39d8c5c777a6fa1179) // quotient_const
            mstore(add(payload, 0x1580), 0x00000000000000000000000000000065fa2ae8a334f060c4110088dc9c766c72) // quotient_const
            mstore(add(payload, 0x15a0), 0x00000000000000000000000000000000000000000c0000000000000000000000) // quotient_const
            mstore(add(payload, 0x15c0), 0x0000000000000000000000000000010a58272d65d68af0d3aa92c660a9421cb0) // quotient_const
            mstore(add(payload, 0x15e0), 0x0000000000000000000000000000000000000000000000300000000000000000) // quotient_const
            mstore(add(payload, 0x1600), 0x000000000000000000000000000000ead8a63f3552d73ecbb978f3157ab67b5c) // quotient_const
            mstore(add(payload, 0x1620), 0x000000000000000000000000000000852c1396b2eb457869d549633054a10e58) // quotient_const
            mstore(add(payload, 0x1640), 0x00000000000000000000000000000104e9bce7caae169e9c3b9ae1d5bda569c2) // quotient_const
            mstore(add(payload, 0x1660), 0x0000000000000000000000000000008274de73e5570b4f4e1dcd70eaded2b4e1) // quotient_const
            mstore(add(payload, 0x1680), 0x000000000000000000000000000000ebc6985edbee8777f335f48d0ad7a5ef90) // quotient_const
            mstore(add(payload, 0x16a0), 0x0000000000000000000000000000007f1cb491dcb90764a7bad754cb0588e5cc) // quotient_const
            mstore(add(payload, 0x16c0), 0x73eda753299d7d48333049095fbd120c6b5942dd2166802b5297f978232a0002) // quotient_const
            mstore(add(payload, 0x16e0), 0x0000000000000000000006000000000000000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x1700), 0x0000000600000000000000000000000000000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x1720), 0x4302515f88a4431e1fbaccbc5adc8f25703b5745de78f77d0d3fe37cf2c01c83) // quotient_const
            mstore(add(payload, 0x1740), 0x140e70dbca64831b4b8f40317b68cd20f34ec27e98adf994cf555b0db316abbd) // quotient_const
            mstore(add(payload, 0x1760), 0x73eda753299d7d483339d60809a1d80553bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x1780), 0x73eda751299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001) // quotient_const
            mstore(add(payload, 0x17a0), 0x104e71fbe05313635bd503c3e4ec6d9ff680c43f0b2c76d5fb955ed6046aa12a) // quotient_const
            mstore(add(payload, 0x17c0), 0x1ff51227ca6853644d38dd4784bdae4c2024f5d6cd1acb78bae38c506ef8716c) // quotient_const
            mstore(add(payload, 0x17e0), 0x70156f48f76cc14b27137d78d0b4371477819d08e9f2c77036ebc744ad6da6cb) // quotient_const
            mstore(add(payload, 0x1800), 0x37be870795549c37dcd00b9588085d0fa1ab8c1ad655e52c23ed8949f0fb5ae3) // quotient_const
            mstore(add(payload, 0x1820), 0x62a9cec91e3168b1496ccfcf27ad7a8d3c8d65793936323648c2b29cb6a41ac8) // quotient_const
            mstore(add(payload, 0x1840), 0x6ed3edb47fe320414c6b5a76f4cc0bce626d1a256829e20dfb44af3c3a5c88b0) // quotient_const
            mstore(add(payload, 0x1860), 0x62ea7e5a34aa00528575fab42c44f48dc6c3a5a2fadad34f0a31529dec7b61e0) // quotient_const
            mstore(add(payload, 0x1880), 0x6de98a7ebdd251f08ee9668a33e94c65bdb3185246bd05a64c5767be80a6f6b3) // quotient_const
            mstore(add(payload, 0x18a0), 0x0b88a81e969233f724730fadaac8e2d294b414ee4222bdac5b3caa2ef7b70ba2) // quotient_const
            mstore(add(payload, 0x18c0), 0x0000000300000000000000000000000000000000000000000000000000000000) // quotient_const
            mstore(add(payload, 0x18e0), 0x409fb98f933d25e8d0038d4f7b2a98dbc278a3b57cfb0879943764202d0def59) // quotient_const
            mstore(add(payload, 0x1900), 0x43fe0c177a010031bf648c1cc285529323863340cc562ac9e7aaad86598b55df) // quotient_const
            mstore(add(payload, 0x1920), 0x33cb899e22443dc4bd6718aaa5dd18684590bb9d54587d5a25b7e826dc13afab) // quotient_const
            mstore(add(payload, 0x1940), 0x5a46b0715e6d5198819eb2abc26638708b1b23dc3e7cb23c4a1bb20f9686f7ad) // quotient_const
            mstore(add(payload, 0x1960), 0x0f4d2cdbfd2f1714b46b78b33e8164a4d3f19d98c77d6dd30e31f24850ea65f3) // quotient_const
            mstore(add(payload, 0x1980), 0x419d6a1793664a2e73d2a85da4119e5513d7a0cde3bde4e90718f923a87532fa) // quotient_const
            mstore(add(payload, 0x19a0), 0x33097aeadeda76e1094b97fb9816aa66a6edfb200f6a9a0fe16c08233a8dda63) // quotient_const
            mstore(add(payload, 0x19c0), 0x09062b3ea1b0c1037678aa3cc094d16f610fd18915e201850d7ce460bf058df5) // quotient_const
            mstore(add(payload, 0x19e0), 0x0456a29a706afacf2158850711006fe0acf6a437e9477bf6f782dfac86f2cf7b) // quotient_const
            mstore(add(payload, 0x1a00), 0x0397cc06bc030aab970dabe70cd498bbeea8daaea65607bb6a872125fec74a10) // quotient_const
            mstore(add(payload, 0x1a20), 0x73eda753299d7d4833351088b4af7508df8b737010b26e15294bfcbb91950003) // quotient_const
            mstore(add(payload, 0x1a40), 0x058580108aa005862008060d000b0200010585401185401185400585a008060d) // quotient_program
            mstore(add(payload, 0x1a60), 0x000b0300000585601185601185600585c008060d000b03000105858011858011) // quotient_program
            mstore(add(payload, 0x1a80), 0x858005864008060d000b0300011b00001b000105862008108b40058540118540) // quotient_program
            mstore(add(payload, 0x1aa0), 0x1185a00d01060585601185601185c00d02060585801185801186400d03060d00) // quotient_program
            mstore(add(payload, 0x1ac0), 0x0b0300011b000221020403070002000085400585600685800785a00885c00085) // quotient_program
            mstore(add(payload, 0x1ae0), 0xe00586000686200986400a86600b86800c86a00d86c00e86e00f870010872011) // quotient_program
            mstore(add(payload, 0x1b00), 0x87400787600887800987a00a87c085400085e005860006862007876008878009) // quotient_program
            mstore(add(payload, 0x1b20), 0x87a00a87c085600585e00686000786200887600987800a87a01287c085800685) // quotient_program
            mstore(add(payload, 0x1b40), 0xe00786000886200987600a87801287a01387c085a00785e00886000986200a87) // quotient_program
            mstore(add(payload, 0x1b60), 0x601287801387a01487c085c00885e00986000a86201287601387801487a01587) // quotient_program
            mstore(add(payload, 0x1b80), 0xc086400985e00a86001286201387601487801587a01687c086600a85e0128600) // quotient_program
            mstore(add(payload, 0x1ba0), 0x1386201487601587801687a01787c01887e01988200b04000121021a03070001) // quotient_program
            mstore(add(payload, 0x1bc0), 0x000085400585600685801b85a01c85c00085e00586000686201d86401e86600b) // quotient_program
            mstore(add(payload, 0x1be0), 0x86800c86a00d86c01f86e02087002187202287401b87601c87801d87a01e87c0) // quotient_program
            mstore(add(payload, 0x1c00), 0x85400085e00586000686201b87601c87801d87a01e87c085600585e00686001b) // quotient_program
            mstore(add(payload, 0x1c20), 0x86201c87601d87801e87a02387c085800685e01b86001c86201d87601e878023) // quotient_program
            mstore(add(payload, 0x1c40), 0x87a02487c085a01b85e01c86001d86201e87602387802487a02587c085c01c85) // quotient_program
            mstore(add(payload, 0x1c60), 0xe01d86001e86202387602487802587a02687c086401d85e01e86002386202487) // quotient_program
            mstore(add(payload, 0x1c80), 0x602587802687a02787c086601e85e02386002486202587602687802787a02887) // quotient_program
            mstore(add(payload, 0x1ca0), 0xc02987e00b0400011b000321022a01000009000986400a86600b86800c86a00d) // quotient_program
            mstore(add(payload, 0x1cc0), 0x86c00e86e00f87000085400585600685800785a00885c01087201187401887e0) // quotient_program
            mstore(add(payload, 0x1ce0), 0x1988200b05000121022b01000008001d86401e86600b86800c86a00d86c01f86) // quotient_program
            mstore(add(payload, 0x1d00), 0xe02087000085400585600685801b85a01c85c02187202287402987e00b050001) // quotient_program
            mstore(add(payload, 0x1d20), 0x210388402c0000000b2b0b85400c85600d85802d85e02e86002f86200b86800c) // quotient_program
            mstore(add(payload, 0x1d40), 0x86a00d86c03087e03188000b854086800c854086a00d854086c00c856086800d) // quotient_program
            mstore(add(payload, 0x1d60), 0x856086a032856087400d85808680328580872033858087403285a087003385a0) // quotient_program
            mstore(add(payload, 0x1d80), 0x87203485a087403285c086e03385c087003485c087203585c087400085e085e0) // quotient_program
            mstore(add(payload, 0x1da0), 0x2e85e086002f85e08620068600860036860087c036862087a037862087c03286) // quotient_program
            mstore(add(payload, 0x1dc0), 0x4086c033864086e034864087003586408720388640874032866086a033866086) // quotient_program
            mstore(add(payload, 0x1de0), 0xc034866086e0358660870038866087203986608740368760878037876087a03a) // quotient_program
            mstore(add(payload, 0x1e00), 0x876087c03b878087803a878087a03c878087c03d87a087a03e87a087c03f87c0) // quotient_program
            mstore(add(payload, 0x1e20), 0x87c00d000b060000210388404003080002150b85400c85600d85800e85a00f85) // quotient_program
            mstore(add(payload, 0x1e40), 0xc02d85e02e86002f86201086401186600b86800c86a00d86c00e86e00f870010) // quotient_program
            mstore(add(payload, 0x1e60), 0x87201187404187604287804387a04487c085400b86800c86a00d86c00e86e00f) // quotient_program
            mstore(add(payload, 0x1e80), 0x870010872011874085600c86800d86a00e86c00f86e010870011872045874085) // quotient_program
            mstore(add(payload, 0x1ea0), 0x800d86800e86a00f86c01086e011870045872046874085a00e86800f86a01086) // quotient_program
            mstore(add(payload, 0x1ec0), 0xc01186e045870046872047874085c00f86801086a01186c04586e04687004787) // quotient_program
            mstore(add(payload, 0x1ee0), 0x2048874085e00085e02e86002f86204187604287804387a04487c08640108680) // quotient_program
            mstore(add(payload, 0x1f00), 0x1186a04586c04686e047870048872049874086601186804586a04686c04786e0) // quotient_program
            mstore(add(payload, 0x1f20), 0x4887004987204a87401887e01988200686008600418600862042860087604386) // quotient_program
            mstore(add(payload, 0x1f40), 0x00878044860087a04b860087c00886208620438620876044862087804b862087) // quotient_program
            mstore(add(payload, 0x1f60), 0xa04c862087c00a876087604b876087804c876087a04d876087c013878087804d) // quotient_program
            mstore(add(payload, 0x1f80), 0x878087a04e878087c01587a087a04f87a087c01787c087c00d000b0600012103) // quotient_program
            mstore(add(payload, 0x1fa0), 0x88405003080001150b85400c85600d85801f85a02085c02d85e02e86002f8620) // quotient_program
            mstore(add(payload, 0x1fc0), 0x2186402286600b86800c86a00d86c01f86e02087002187202287405187605287) // quotient_program
            mstore(add(payload, 0x1fe0), 0x805387a05487c085400b86800c86a00d86c01f86e02087002187202287408560) // quotient_program
            mstore(add(payload, 0x2000), 0x0c86800d86a01f86c02086e021870022872055874085800d86801f86a02086c0) // quotient_program
            mstore(add(payload, 0x2020), 0x2186e022870055872056874085a01f86802086a02186c02286e0558700568720) // quotient_program
            mstore(add(payload, 0x2040), 0x57874085c02086802186a02286c05586e056870057872058874085e00085e02e) // quotient_program
            mstore(add(payload, 0x2060), 0x86002f86205187605287805387a05487c086402186802286a05586c05686e057) // quotient_program
            mstore(add(payload, 0x2080), 0x870058872059874086602286805586a05686c05786e05887005987205a874029) // quotient_program
            mstore(add(payload, 0x20a0), 0x87e0068600860051860086205286008760538600878054860087a05b860087c0) // quotient_program
            mstore(add(payload, 0x20c0), 0x1c86208620538620876054862087805b862087a05c862087c01e876087605b87) // quotient_program
            mstore(add(payload, 0x20e0), 0x6087805c876087a05d876087c024878087805d878087a05e878087c02687a087) // quotient_program
            mstore(add(payload, 0x2100), 0xa05f87a087c02887c087c00d000b06000121038840600000000c390b85400c85) // quotient_program
            mstore(add(payload, 0x2120), 0x600d85803087e03188000088400088600588800688a00b89400c89600d898000) // quotient_program
            mstore(add(payload, 0x2140), 0x85e088600585e088800685e088a00b85e089400c85e089600d85e08980058600) // quotient_program
            mstore(add(payload, 0x2160), 0x8860068600888061860089200c860089400d860089603286008a000686208860) // quotient_program
            mstore(add(payload, 0x2180), 0x61862089003b862089200d8620894032862089e03386208a0000868088400586) // quotient_program
            mstore(add(payload, 0x21a0), 0xa088400686c0884061876088e03b87608900628760892032876089c033876089) // quotient_program
            mstore(add(payload, 0x21c0), 0xe03487608a0061878088c03b878088e062878089003d8780892032878089a033) // quotient_program
            mstore(add(payload, 0x21e0), 0x878089c034878089e03587808a006187a088a03b87a088c06287a088e03d87a0) // quotient_program
            mstore(add(payload, 0x2200), 0x89006387a089203287a089803387a089a03487a089c03587a089e03887a08a00) // quotient_program
            mstore(add(payload, 0x2220), 0x6187c088803b87c088a06287c088c03d87c088e06387c089003f87c089203287) // quotient_program
            mstore(add(payload, 0x2240), 0xc089603387c089803487c089a03587c089c03887c089e03987c08a000d000b07) // quotient_program
            mstore(add(payload, 0x2260), 0x00002103884064020f000a001988200088400088600588800688a00788c00888) // quotient_program
            mstore(add(payload, 0x2280), 0xe00989000a89200b89400c89600d89800e89a00f89c088400086800586a00686) // quotient_program
            mstore(add(payload, 0x22a0), 0xc00786e00887000987200a874088600085e00586000686200787600887800987) // quotient_program
            mstore(add(payload, 0x22c0), 0xa00a87c088800585e00686000786200887600987800a87a01287c088a00685e0) // quotient_program
            mstore(add(payload, 0x22e0), 0x0786000886200987600a87801287a01387c088c00785e00886000986200a8760) // quotient_program
            mstore(add(payload, 0x2300), 0x1287801387a01487c088e00885e00986000a86201287601387801487a01587c0) // quotient_program
            mstore(add(payload, 0x2320), 0x89000985e00a86001286201387601487801587a01687c089200a85e012860013) // quotient_program
            mstore(add(payload, 0x2340), 0x86201487601587801687a01787c085e00b89400c89600d89800e89a00f89c010) // quotient_program
            mstore(add(payload, 0x2360), 0x89e0118a0086000c89400d89600e89800f89a01089c01189e0458a0086200d89) // quotient_program
            mstore(add(payload, 0x2380), 0x400e89600f89801089a01189c04589e0468a0087600e89400f89601089801189) // quotient_program
            mstore(add(payload, 0x23a0), 0xa04589c04689e0478a0087800f89401089601189804589a04689c04789e0488a) // quotient_program
            mstore(add(payload, 0x23c0), 0x0087a01089401189604589804689a04789c04889e0498a0087c0118940458960) // quotient_program
            mstore(add(payload, 0x23e0), 0x4689804789a04889c04989e04a8a000b85400c85600d85800e85a00f85c01086) // quotient_program
            mstore(add(payload, 0x2400), 0x401186601887e01089e0118a000d000b0700012103884065020f000900008840) // quotient_program
            mstore(add(payload, 0x2420), 0x0088600588800688a01b88c01c88e01d89001e89200b89400c89600d89801f89) // quotient_program
            mstore(add(payload, 0x2440), 0xa02089c02189e088400086800586a00686c01b86e01c87001d87201e87408860) // quotient_program
            mstore(add(payload, 0x2460), 0x0085e00586000686201b87601c87801d87a01e87c088800585e00686001b8620) // quotient_program
            mstore(add(payload, 0x2480), 0x1c87601d87801e87a02387c088a00685e01b86001c86201d87601e87802387a0) // quotient_program
            mstore(add(payload, 0x24a0), 0x2487c088c01b85e01c86001d86201e87602387802487a02587c088e01c85e01d) // quotient_program
            mstore(add(payload, 0x24c0), 0x86001e86202387602487802587a02687c089001d85e01e860023862024876025) // quotient_program
            mstore(add(payload, 0x24e0), 0x87802687a02787c089201e85e02386002486202587602687802787a02887c085) // quotient_program
            mstore(add(payload, 0x2500), 0xe00b89400c89600d89801f89a02089c02189e0228a0086000c89400d89601f89) // quotient_program
            mstore(add(payload, 0x2520), 0x802089a02189c02289e0558a0086200d89401f89602089802189a02289c05589) // quotient_program
            mstore(add(payload, 0x2540), 0xe0568a0087601f89402089602189802289a05589c05689e0578a008780208940) // quotient_program
            mstore(add(payload, 0x2560), 0x2189602289805589a05689c05789e0588a0087a02189402289605589805689a0) // quotient_program
            mstore(add(payload, 0x2580), 0x5789c05889e0598a0087c02289405589605689805789a05889c05989e05a8a00) // quotient_program
            mstore(add(payload, 0x25a0), 0x0b85400c85600d85801f85a02085c02186402286602987e0228a000d000b0700) // quotient_program
            mstore(add(payload, 0x25c0), 0x0121038840660000000b2b6785406885606985806a85e06b86006c86206a8680) // quotient_program
            mstore(add(payload, 0x25e0), 0x6b86a06c86c03087e03188006d85408540688540856069854085806e85608560) // quotient_program
            mstore(add(payload, 0x2600), 0x6f856086606f8580864070858086606f85a085c07085a086407185a086607285) // quotient_program
            mstore(add(payload, 0x2620), 0xc085c07185c086407385c086606a85e086806b85e086a06c85e086c06b860086) // quotient_program
            mstore(add(payload, 0x2640), 0x806c860086a074860087406c8620868074862087207586208740768640864077) // quotient_program
            mstore(add(payload, 0x2660), 0x8640866078866086607486a087c07486c087a07586c087c07486e087807586e0) // quotient_program
            mstore(add(payload, 0x2680), 0x87a07986e087c07487008760758700878079870087a07a870087c07587208760) // quotient_program
            mstore(add(payload, 0x26a0), 0x79872087807a872087a07b872087c079874087607a874087807b874087a07c87) // quotient_program
            mstore(add(payload, 0x26c0), 0x4087c00d000b080000210388407d03080002156785406885606985807e85a07f) // quotient_program
            mstore(add(payload, 0x26e0), 0x85c06a85e06b86006c86208086408186606a86806b86a06c86c08286e0838700) // quotient_program
            mstore(add(payload, 0x2700), 0x8487208587408287608387808487a08587c085406d85406885606985807e85a0) // quotient_program
            mstore(add(payload, 0x2720), 0x7f85c080864081866085e06a86806b86a06c86c08286e0838700848720858740) // quotient_program
            mstore(add(payload, 0x2740), 0x86006b86806c86a08286c08386e084870085872086874086206c86808286a083) // quotient_program
            mstore(add(payload, 0x2760), 0x86c08486e085870086872087874087608286808386a08486c08586e086870087) // quotient_program
            mstore(add(payload, 0x2780), 0x872088874087808386808486a08586c08686e087870088872089874087a08486) // quotient_program
            mstore(add(payload, 0x27a0), 0x808586a08686c08786e08887008987208a874087c08586808686a08786c08886) // quotient_program
            mstore(add(payload, 0x27c0), 0xe08987008a87208b87401887e01988206e856085607e856085807f856085a080) // quotient_program
            mstore(add(payload, 0x27e0), 0x856085c081856086408c856086608d8580858080858085a081858085c08c8580) // quotient_program
            mstore(add(payload, 0x2800), 0x86408e858086608f85a085a08c85a085c08e85a086409085a086609185c085c0) // quotient_program
            mstore(add(payload, 0x2820), 0x9085c086409285c086609386408640948640866095866086600d000b08000121) // quotient_program
            mstore(add(payload, 0x2840), 0x0388409603080001156785406885606985809785a09885c06a85e06b86006c86) // quotient_program
            mstore(add(payload, 0x2860), 0x209986409a86606a86806b86a06c86c09b86e09c87009d87209e87409b87609c) // quotient_program
            mstore(add(payload, 0x2880), 0x87809d87a09e87c085406d85406885606985809785a09885c09986409a866085) // quotient_program
            mstore(add(payload, 0x28a0), 0xe06a86806b86a06c86c09b86e09c87009d87209e874086006b86806c86a09b86) // quotient_program
            mstore(add(payload, 0x28c0), 0xc09c86e09d87009e87209f874086206c86809b86a09c86c09d86e09e87009f87) // quotient_program
            mstore(add(payload, 0x28e0), 0x20a0874087609b86809c86a09d86c09e86e09f8700a08720a1874087809c8680) // quotient_program
            mstore(add(payload, 0x2900), 0x9d86a09e86c09f86e0a08700a18720a2874087a09d86809e86a09f86c0a086e0) // quotient_program
            mstore(add(payload, 0x2920), 0xa18700a28720a3874087c09e86809f86a0a086c0a186e0a28700a38720a48740) // quotient_program
            mstore(add(payload, 0x2940), 0x2987e06e85608560978560858098856085a099856085c09a85608640a5856086) // quotient_program
            mstore(add(payload, 0x2960), 0x60a68580858099858085a09a858085c0a585808640a785808660a885a085a0a5) // quotient_program
            mstore(add(payload, 0x2980), 0x85a085c0a785a08640a985a08660aa85c085c0a985c08640ab85c08660ac8640) // quotient_program
            mstore(add(payload, 0x29a0), 0x8640ad86408660ae866086600d000b08000121038840af0000000e1000854005) // quotient_program
            mstore(add(payload, 0x29c0), 0x85600685806a85e06b86006c86200086800586a00686c03087e0318800008860) // quotient_program
            mstore(add(payload, 0x29e0), 0x0588800688a00b85e085e06b85e086006c85e086200d8600860074860087c074) // quotient_program
            mstore(add(payload, 0x2a00), 0x862087a075862087c0748760878075876087a079876087c03387808780798780) // quotient_program
            mstore(add(payload, 0x2a20), 0x87a07a878087c03587a087a07b87a087c03987c087c00d000b09000021038840) // quotient_program
            mstore(add(payload, 0x2a40), 0xb004010002150085400585600685800785a00885c06a85e06b86006c86200986) // quotient_program
            mstore(add(payload, 0x2a60), 0x400a86600086800586a00686c00786e00887000987200a874082876083878084) // quotient_program
            mstore(add(payload, 0x2a80), 0x87a08587c00088600588800688a00788c00888e00989000a892085e00b85e06b) // quotient_program
            mstore(add(payload, 0x2aa0), 0x86006c86208287608387808487a08587c01887e01988200d8600860082860086) // quotient_program
            mstore(add(payload, 0x2ac0), 0x208386008760848600878085860087a086860087c00f86208620848620876085) // quotient_program
            mstore(add(payload, 0x2ae0), 0x8620878086862087a087862087c01187608760868760878087876087a0888760) // quotient_program
            mstore(add(payload, 0x2b00), 0x87c0468780878088878087a089878087c04887a087a08a87a087c04a87c087c0) // quotient_program
            mstore(add(payload, 0x2b20), 0x0d000b09000121038840b104010001150085400585600685801b85a01c85c06a) // quotient_program
            mstore(add(payload, 0x2b40), 0x85e06b86006c86201d86401e86600086800586a00686c01b86e01c87001d8720) // quotient_program
            mstore(add(payload, 0x2b60), 0x1e87409b87609c87809d87a09e87c00088600588800688a01b88c01c88e01d89) // quotient_program
            mstore(add(payload, 0x2b80), 0x001e892085e00b85e06b86006c86209b87609c87809d87a09e87c02987e00d86) // quotient_program
            mstore(add(payload, 0x2ba0), 0x0086009b860086209c860087609d860087809e860087a09f860087c020862086) // quotient_program
            mstore(add(payload, 0x2bc0), 0x209d862087609e862087809f862087a0a0862087c022876087609f87608780a0) // quotient_program
            mstore(add(payload, 0x2be0), 0x876087a0a1876087c05687808780a1878087a0a2878087c05887a087a0a387a0) // quotient_program
            mstore(add(payload, 0x2c00), 0x87c05a87c087c00d000b090001191f0000000000000000000000000000000000) // quotient_program
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2c20), 0x0000000000000000000000000000000014435b208f373cff04163c97f152f92c) // fixed_comms[0].x_hi
            mstore(add(payload, 0x2c40), 0xa4dc31d267c6a96b1117e6560b6f4ab52e25160dc25b1e92fbfea42dd4201c4f) // fixed_comms[0].x_lo
            mstore(add(payload, 0x2c60), 0x00000000000000000000000000000000108840158f8f0d1510d8b99af091e4b3) // fixed_comms[0].y_hi
            mstore(add(payload, 0x2c80), 0xe4c3960c4ab1847779efa24d0848a474968c250a6c11c66139cbeeec112112e4) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2ca0), 0x000000000000000000000000000000001192f15b17441c15d4e42d5c10efd974) // fixed_comms[1].x_hi
            mstore(add(payload, 0x2cc0), 0x2d1cbab32920a9807be61b7dcec14208fd4a17c091657d80015eebd251139d9b) // fixed_comms[1].x_lo
            mstore(add(payload, 0x2ce0), 0x0000000000000000000000000000000011869ff5fc706f8ebd9819cfe258a181) // fixed_comms[1].y_hi
            mstore(add(payload, 0x2d00), 0xff1cb774549656c4757c157d1d9870e3235e3fa39aae076f2aa989041fb3b52e) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2d20), 0x0000000000000000000000000000000016175f10f1296e2c4d75de8df8eb5f5a) // fixed_comms[2].x_hi
            mstore(add(payload, 0x2d40), 0xf6a5c1709997adb7e8d81c3a3f2263741db4f1ff820d0280e20bd1542e1c408e) // fixed_comms[2].x_lo
            mstore(add(payload, 0x2d60), 0x000000000000000000000000000000000836f2c79e3f5f9a45cd44e6ec739f3a) // fixed_comms[2].y_hi
            mstore(add(payload, 0x2d80), 0x0c1cda67a7994aa5f80f60cbf179131905796f7681f12f311be5e61c652ce624) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2da0), 0x00000000000000000000000000000000046692f6d1421814e3665737eca6b699) // fixed_comms[3].x_hi
            mstore(add(payload, 0x2dc0), 0x531a464b37e43f08db6adfc9e2b18d7fe79846fb5503d36d4b36e1bdd6cd3cae) // fixed_comms[3].x_lo
            mstore(add(payload, 0x2de0), 0x000000000000000000000000000000001706fc93f58cfacfd8937ee5ca0c825f) // fixed_comms[3].y_hi
            mstore(add(payload, 0x2e00), 0x4d92e1cfdfd51667b32808bb66b554fc6c130b5457ddc60c7b51ceea770fdf80) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2e20), 0x0000000000000000000000000000000002147957e478233f0a1cec897ae89a8a) // fixed_comms[4].x_hi
            mstore(add(payload, 0x2e40), 0x3dd5148a5198997b7ffbfe311542647a5e5e69539752025842baaf9f4e25fc16) // fixed_comms[4].x_lo
            mstore(add(payload, 0x2e60), 0x0000000000000000000000000000000015a2f59a5036293bae71a6c025418235) // fixed_comms[4].y_hi
            mstore(add(payload, 0x2e80), 0x878eef967737b42a22ece594cfd1e3d34ffd28fc626202143a2fa3e9f432e214) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2ea0), 0x0000000000000000000000000000000019617d1c4415cc6155e914049fc8edbf) // fixed_comms[5].x_hi
            mstore(add(payload, 0x2ec0), 0x1fa96f894c4f58e211a8de718470f4ec08f70e1095473394de72f5dfe32544b3) // fixed_comms[5].x_lo
            mstore(add(payload, 0x2ee0), 0x00000000000000000000000000000000131381f5abf9163766698f3cd1db261f) // fixed_comms[5].y_hi
            mstore(add(payload, 0x2f00), 0x491a12e66223ef55ce408cab79ede7857153629453ce2a40fe4a78f6fc286058) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2f20), 0x00000000000000000000000000000000100486a1d11267f038d28bd3e14f0420) // fixed_comms[6].x_hi
            mstore(add(payload, 0x2f40), 0x2bedc7f8922df92b8e727b441dcfee4f5e81204827d7695d66cd1ef762772cb4) // fixed_comms[6].x_lo
            mstore(add(payload, 0x2f60), 0x000000000000000000000000000000000ad0a88f59c1ddb661839090b100a7e9) // fixed_comms[6].y_hi
            mstore(add(payload, 0x2f80), 0x298b314c378ac9baedf944ecc8be954bf77af9a3cbf58f783f0778ca2a21b2e1) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x2fa0), 0x0000000000000000000000000000000011ddb474c8b6a51a109967019baa1622) // fixed_comms[7].x_hi
            mstore(add(payload, 0x2fc0), 0x099e227072d5f75334fe9fa1e2ce933dbbb10cd1d08b3df80ea417dd257998d4) // fixed_comms[7].x_lo
            mstore(add(payload, 0x2fe0), 0x0000000000000000000000000000000004aa9fbd0dc1ca8e62ebe2764bfb8c8c) // fixed_comms[7].y_hi
            mstore(add(payload, 0x3000), 0x752975e6b831acf2081ce5d26adc2846d47e054528f27d6f55a83aa6428808bc) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3020), 0x0000000000000000000000000000000003c7a3d2ad713631b0efdad0a0e34d4f) // fixed_comms[8].x_hi
            mstore(add(payload, 0x3040), 0x238d64419553f62b0da258a6788470f20cf07df185580f278737a6c4106999b4) // fixed_comms[8].x_lo
            mstore(add(payload, 0x3060), 0x0000000000000000000000000000000007d11fbc41d4270b2a773f72af3dc7a1) // fixed_comms[8].y_hi
            mstore(add(payload, 0x3080), 0x6799deefcfbaef9365bbe004333d9c22a1ec7a89dc136ffa43a27dc85763af38) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x30a0), 0x0000000000000000000000000000000006983c6d7ff6e7cedc534b8575ad951e) // fixed_comms[9].x_hi
            mstore(add(payload, 0x30c0), 0xd8d3927685f5ab810e7fbdbeef7eb33cdb1dfa66383229bc821ca4ff6f867458) // fixed_comms[9].x_lo
            mstore(add(payload, 0x30e0), 0x00000000000000000000000000000000073f1e80b7717814a40cf3631df597f3) // fixed_comms[9].y_hi
            mstore(add(payload, 0x3100), 0x9007d2acd521eb0114f6193118acf6ac20a0305bbefb13d8e77dca4c02b6f468) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3120), 0x000000000000000000000000000000000473451e80e37c991f479a1cd837804b) // fixed_comms[10].x_hi
            mstore(add(payload, 0x3140), 0xccd1efbcd885795c9351ddd5cd260dce490f345b3a31cfdff82d613fb7f0fbe5) // fixed_comms[10].x_lo
            mstore(add(payload, 0x3160), 0x0000000000000000000000000000000003aaee64471f48f76db3f8c757a60d8d) // fixed_comms[10].y_hi
            mstore(add(payload, 0x3180), 0x8e677f5e8d0ae63c308c8ca40190725be0fd826a627f3c157a0b34ce1687064c) // fixed_comms[10].y_lo
            // Fixed-column commitment 11, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x31a0), 0x00000000000000000000000000000000013bcd071cba83cd656e6afff4e6d7e7) // fixed_comms[11].x_hi
            mstore(add(payload, 0x31c0), 0x1e08b8680ac4d2bd6ad421aad8a1ad77b26d89abb2e1554e8bbdf4d86e17ceb7) // fixed_comms[11].x_lo
            mstore(add(payload, 0x31e0), 0x0000000000000000000000000000000013e2ade0f7a0953bdb3dcf9d207e9236) // fixed_comms[11].y_hi
            mstore(add(payload, 0x3200), 0xc56b27ca13b39b000c1c09a8394371e1e47c80d7cdc608dda6f8605d553c0027) // fixed_comms[11].y_lo
            // Fixed-column commitment 12, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3220), 0x000000000000000000000000000000000d33977f7ad32a0508f5baf8269ec5c6) // fixed_comms[12].x_hi
            mstore(add(payload, 0x3240), 0x74dced191624eba71f47198425bea8a51bd430ecac512d09f739add579b6007f) // fixed_comms[12].x_lo
            mstore(add(payload, 0x3260), 0x00000000000000000000000000000000134f8acd3f7b1bd4ddf1bbab27309586) // fixed_comms[12].y_hi
            mstore(add(payload, 0x3280), 0xdf883d3dfb664a87a7fddf307eeaa94cb7542e82e0044586d5631dde26ca5488) // fixed_comms[12].y_lo
            // Fixed-column commitment 13, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x32a0), 0x0000000000000000000000000000000019ac3d54506e35e05840ec18fc1b25e6) // fixed_comms[13].x_hi
            mstore(add(payload, 0x32c0), 0x82bf616b0a1f17999b34c5efbd47d192bc05cc714a5759049757bf178e3c695e) // fixed_comms[13].x_lo
            mstore(add(payload, 0x32e0), 0x00000000000000000000000000000000189bbac7da18bd81338015938f069210) // fixed_comms[13].y_hi
            mstore(add(payload, 0x3300), 0xf0f7fe0b70e721a71c54f0abd3e050a488d4e6b8f252466de3dfe4af967e8e5a) // fixed_comms[13].y_lo
            // Fixed-column commitment 14, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3320), 0x0000000000000000000000000000000002a8d46f094157cf69a96221dbe117d6) // fixed_comms[14].x_hi
            mstore(add(payload, 0x3340), 0x3149efd101ad68b70f83e951b23dbc41c73115e9093d2ac63ea4ea7a445fd240) // fixed_comms[14].x_lo
            mstore(add(payload, 0x3360), 0x00000000000000000000000000000000112b605d19c47240a10ca8a2bd018713) // fixed_comms[14].y_hi
            mstore(add(payload, 0x3380), 0x783dc9cc38d9d295a591cb54250426c7d28f5d9a37c5d3101498757d5c6a6769) // fixed_comms[14].y_lo
            // Fixed-column commitment 15, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x33a0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].x_hi
            mstore(add(payload, 0x33c0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].x_lo
            mstore(add(payload, 0x33e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].y_hi
            mstore(add(payload, 0x3400), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].y_lo
            // Fixed-column commitment 16, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3420), 0x000000000000000000000000000000000fcb852330356b2511c0aa86efb9ae98) // fixed_comms[16].x_hi
            mstore(add(payload, 0x3440), 0xa611110d872cbc65aa54bfb1f7aa7a7b1643f8026d6abc93c63bf3f9300aa3e0) // fixed_comms[16].x_lo
            mstore(add(payload, 0x3460), 0x00000000000000000000000000000000070f0a2f7e1a5603785f49f99cd5bf87) // fixed_comms[16].y_hi
            mstore(add(payload, 0x3480), 0xcce9adca5af042f9298afe7db5a3b024b3f9e89588f1a0ba4a8d725f40054e9c) // fixed_comms[16].y_lo
            // Fixed-column commitment 17, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x34a0), 0x0000000000000000000000000000000012b4936be456c42228a8006fa4589d5b) // fixed_comms[17].x_hi
            mstore(add(payload, 0x34c0), 0xdae0dec58835916402c5423ec68b47fdbfd44de94cac324c78ae182a26baab99) // fixed_comms[17].x_lo
            mstore(add(payload, 0x34e0), 0x0000000000000000000000000000000016111b9853236b2f0cf84de1284e6d3b) // fixed_comms[17].y_hi
            mstore(add(payload, 0x3500), 0x5ce89acd6ef0ff23ddc08a9a5210a8e37f0a121d153b3bbef200bf18d18c8731) // fixed_comms[17].y_lo
            // Fixed-column commitment 18, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3520), 0x000000000000000000000000000000000dd8d952a565148ac67084ddc9fa54dd) // fixed_comms[18].x_hi
            mstore(add(payload, 0x3540), 0x3dcd074d7a2439acd77d72109eed454bbae4821d2663c365af7db9ecf85be13f) // fixed_comms[18].x_lo
            mstore(add(payload, 0x3560), 0x0000000000000000000000000000000001b9e0ac861d67a90bdf50aa9c90ab49) // fixed_comms[18].y_hi
            mstore(add(payload, 0x3580), 0xa8bcf9b4258db284dd4e8e05a6acc9fcc8e31e196e2a0322be5d7cf54fab1fa4) // fixed_comms[18].y_lo
            // Fixed-column commitment 19, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x35a0), 0x00000000000000000000000000000000005c8b75e8c6bed72f08fa001d29944e) // fixed_comms[19].x_hi
            mstore(add(payload, 0x35c0), 0x759cbcc58bd8542c0105f943ed8688d2e9e64f0cf4b0782697dc2b714d67b6ca) // fixed_comms[19].x_lo
            mstore(add(payload, 0x35e0), 0x0000000000000000000000000000000005d993fd2816b4f7eb188b252609c548) // fixed_comms[19].y_hi
            mstore(add(payload, 0x3600), 0xe7a6d2fb750edbcc51cd47cdf82dffacec4dd66bb96a5e81ae54edb2928368de) // fixed_comms[19].y_lo
            // Fixed-column commitment 20, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3620), 0x000000000000000000000000000000000ce3d187a0947c654103a2a025c58c26) // fixed_comms[20].x_hi
            mstore(add(payload, 0x3640), 0x26273845108b694a64638eccc567e509f19cf097d5daa7917482e99c93361f47) // fixed_comms[20].x_lo
            mstore(add(payload, 0x3660), 0x0000000000000000000000000000000004db71eee853c37f7341b198ae200ef0) // fixed_comms[20].y_hi
            mstore(add(payload, 0x3680), 0x56fdb5a8f2d56d540bf67c4cc8c5bf8e07e38abcb1b1769c2a24bd8dbffdd0b3) // fixed_comms[20].y_lo
            // Fixed-column commitment 21, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x36a0), 0x000000000000000000000000000000000c3a88f16a942a6c1dbaaecfb6c1ea1c) // fixed_comms[21].x_hi
            mstore(add(payload, 0x36c0), 0xe60ff0e38717dd49864f317867ece0a98ae0962c764edc0cfc4e27dc01971813) // fixed_comms[21].x_lo
            mstore(add(payload, 0x36e0), 0x00000000000000000000000000000000008d62f59723b6cff3a8a582ea14c64c) // fixed_comms[21].y_hi
            mstore(add(payload, 0x3700), 0xce9729be672817dddd5c5c8be278353bd58ade6987051fe5d3dd72454340b00b) // fixed_comms[21].y_lo
            // Fixed-column commitment 22, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3720), 0x00000000000000000000000000000000122f34d669a4e170d15eab5413356b41) // fixed_comms[22].x_hi
            mstore(add(payload, 0x3740), 0x67426d7ae56af2cdda6191b352cefce1c6366f6aa30adb14c0c81175a25d6d2d) // fixed_comms[22].x_lo
            mstore(add(payload, 0x3760), 0x000000000000000000000000000000001201380432dcd4a823a3ed46fb79af20) // fixed_comms[22].y_hi
            mstore(add(payload, 0x3780), 0xa977c2590c49842b74386b84f37736a752210962b83c6db337df96a9a2e00b95) // fixed_comms[22].y_lo
            // Fixed-column commitment 23, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x37a0), 0x000000000000000000000000000000000cb7216287619391b928542ec6edb65a) // fixed_comms[23].x_hi
            mstore(add(payload, 0x37c0), 0xe813c253e21de443b81f015eeb2d84c394d6b9889545875fff1f02cdb7ac0fcf) // fixed_comms[23].x_lo
            mstore(add(payload, 0x37e0), 0x0000000000000000000000000000000004dc6e260a40d269a0ffe03a522a422c) // fixed_comms[23].y_hi
            mstore(add(payload, 0x3800), 0x0c32a3eafb7e55af7a271adadb072e7a8bb7b8b83c54e10da8882c931d606d3b) // fixed_comms[23].y_lo
            // Fixed-column commitment 24, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3820), 0x000000000000000000000000000000000826345f82ada9a3d95428220b2d758c) // fixed_comms[24].x_hi
            mstore(add(payload, 0x3840), 0x1cacea09802a2d8f071de92c37b84043286b332b6dce9375e5b965b6f8a9204e) // fixed_comms[24].x_lo
            mstore(add(payload, 0x3860), 0x00000000000000000000000000000000004827a01b6a8bf577c99d1d359647ba) // fixed_comms[24].y_hi
            mstore(add(payload, 0x3880), 0x1c79828205d8cc08f599a4e835a7ec2099105571909fe64e8dfdff4f2bbf3ebe) // fixed_comms[24].y_lo
            // Fixed-column commitment 25, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x38a0), 0x0000000000000000000000000000000000efb8dccc4657ece08a62dff229d423) // fixed_comms[25].x_hi
            mstore(add(payload, 0x38c0), 0x73755b400b5aadd5607f7345a20360f9e5d96e8ab2280fa2e41a7e83a3b7b97d) // fixed_comms[25].x_lo
            mstore(add(payload, 0x38e0), 0x000000000000000000000000000000000d2b65751c743cc8e7cac24f352eb43c) // fixed_comms[25].y_hi
            mstore(add(payload, 0x3900), 0x7819f8df47275c5c5f8f57ab0bd8a3c05749cc4d37a2539d38debfba1b2a628c) // fixed_comms[25].y_lo
            // Fixed-column commitment 26, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3920), 0x0000000000000000000000000000000018ac0754f2ab36120ab3ad9182e2e643) // fixed_comms[26].x_hi
            mstore(add(payload, 0x3940), 0xfe02f3fd16c3ff9a9ad69951aa52e5af5a769417785d9b5668a2331a475e4398) // fixed_comms[26].x_lo
            mstore(add(payload, 0x3960), 0x0000000000000000000000000000000005f90d7c62c3e023bfeccd4923a8f155) // fixed_comms[26].y_hi
            mstore(add(payload, 0x3980), 0x6b15acec06d921e41eb53f6cf01d2fe7f52e43e67ee519fb384dc31adf9d95fc) // fixed_comms[26].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x39a0), 0x000000000000000000000000000000001652c5bcc4a9ae7751c0ce8b4cd07b26) // permutation_comms[0].x_hi
            mstore(add(payload, 0x39c0), 0xd8a0d79574e5dac8774931df5b4e9c8117cfaf549efd720e841a0486049dd383) // permutation_comms[0].x_lo
            mstore(add(payload, 0x39e0), 0x0000000000000000000000000000000009fb99f5f388788a5707bf5d9ec719e4) // permutation_comms[0].y_hi
            mstore(add(payload, 0x3a00), 0x280ac06bb159576d36d2e315388f5d8a18e8e7301dc4acc661eb8c7651544556) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3a20), 0x0000000000000000000000000000000011baf7c6f1b329d02d80a6aa6508e73e) // permutation_comms[1].x_hi
            mstore(add(payload, 0x3a40), 0x36dc56d9a66a037c4f5eb05ae293594129d00411d91a40ee3734328da7af5887) // permutation_comms[1].x_lo
            mstore(add(payload, 0x3a60), 0x0000000000000000000000000000000007a14bc15d605e9a5325304b0a2fe5a1) // permutation_comms[1].y_hi
            mstore(add(payload, 0x3a80), 0xe5607457f2744cf8aa2be3bd2bb1ca4e89121f4cfd3e974b19ae642124382126) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3aa0), 0x000000000000000000000000000000000d6a394ae54700709c69978f5f28fc4b) // permutation_comms[2].x_hi
            mstore(add(payload, 0x3ac0), 0xb0b651e7526ac5ff1ad77c57fc976b4b066d4bcce73d415c92cff05cd2157359) // permutation_comms[2].x_lo
            mstore(add(payload, 0x3ae0), 0x000000000000000000000000000000000f961b8f144d4ac65141c8d33391e886) // permutation_comms[2].y_hi
            mstore(add(payload, 0x3b00), 0xd00eecda6fd75dd01e13a38a659caa678a76e388b100a282fa2c51f95cb0fec4) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3b20), 0x000000000000000000000000000000001764a92c1be11764a4d62018bf09b30f) // permutation_comms[3].x_hi
            mstore(add(payload, 0x3b40), 0x657a1dd992dc56f14a49c4fc4752c08b833750cacb108f11b81a8a1495e2a00a) // permutation_comms[3].x_lo
            mstore(add(payload, 0x3b60), 0x0000000000000000000000000000000006d39451b1c198e2df5c7336b4ad4111) // permutation_comms[3].y_hi
            mstore(add(payload, 0x3b80), 0x350df67a6fe0e0668000246f6ede4181eff61d09542760bdebdc54824bb8740c) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3ba0), 0x000000000000000000000000000000001054210ec0d27f1c4ea1a640758eb656) // permutation_comms[4].x_hi
            mstore(add(payload, 0x3bc0), 0xc77b770f8e324362c31c150bb71a0142832ae88f862d10081717eaa830d4bed6) // permutation_comms[4].x_lo
            mstore(add(payload, 0x3be0), 0x0000000000000000000000000000000013e950b107a32231e1723f3ed08fc18b) // permutation_comms[4].y_hi
            mstore(add(payload, 0x3c00), 0xa001618f2d3317249a97e5dc7821cbc1dec8110688ca3a0ca70335927d93f62d) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3c20), 0x0000000000000000000000000000000019f4dc49ff77ec4752af8a4eb2c62fce) // permutation_comms[5].x_hi
            mstore(add(payload, 0x3c40), 0xe65afb3487338999aebfb27e87729f2dc84e953118b90a1fec5967e2f9ed0913) // permutation_comms[5].x_lo
            mstore(add(payload, 0x3c60), 0x000000000000000000000000000000000c3bf4113755a985f69dedf4314c8ed0) // permutation_comms[5].y_hi
            mstore(add(payload, 0x3c80), 0xf2be20e8de3090a3d71b512367274d708eaedd490a64efbf9524e5f13c647ec5) // permutation_comms[5].y_lo
            // Permutation commitment 6, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3ca0), 0x00000000000000000000000000000000124eda5fd162904f0dcccbd27758b3a4) // permutation_comms[6].x_hi
            mstore(add(payload, 0x3cc0), 0x44665d36c1ca8b89be7b001dfcee9580128f658dd8698847db0776894f671ba5) // permutation_comms[6].x_lo
            mstore(add(payload, 0x3ce0), 0x0000000000000000000000000000000006b996c259c4f9a16537008883be9a3f) // permutation_comms[6].y_hi
            mstore(add(payload, 0x3d00), 0x1c751bfd1d83b6757cc6b39cefb188e8e6d86de8f73620d5e4a61ec07ec06d4d) // permutation_comms[6].y_lo
            // Permutation commitment 7, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3d20), 0x00000000000000000000000000000000049d9257719f067dc7876e696b7fe614) // permutation_comms[7].x_hi
            mstore(add(payload, 0x3d40), 0x9ceff59d2ce5c05a641f8e8afc8bfc1b4ab1a8fb0c52716dbc0b5229b442b997) // permutation_comms[7].x_lo
            mstore(add(payload, 0x3d60), 0x0000000000000000000000000000000000c6a912d4a2456ed05f0f041f8a2eae) // permutation_comms[7].y_hi
            mstore(add(payload, 0x3d80), 0xa6b517f8bceb427f3a4949c2cfe7514416ae20c44654174d1e8ae24e9e6c7425) // permutation_comms[7].y_lo
            // Permutation commitment 8, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3da0), 0x00000000000000000000000000000000125f8400900526eb57da65433ed5a52e) // permutation_comms[8].x_hi
            mstore(add(payload, 0x3dc0), 0x7b4bba1d36355402b6086f4b9d2c60a11a4d085304069ef67b68b8913243ba30) // permutation_comms[8].x_lo
            mstore(add(payload, 0x3de0), 0x000000000000000000000000000000001689526162763ec008bebe96bb4593aa) // permutation_comms[8].y_hi
            mstore(add(payload, 0x3e00), 0x8c39347c7b9e09bea581ce936c5975cdf56f605e13b48f9d251b8f7eecda3e3e) // permutation_comms[8].y_lo
            // Permutation commitment 9, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3e20), 0x000000000000000000000000000000000f356e22a1812e75782fd971eff6e4b8) // permutation_comms[9].x_hi
            mstore(add(payload, 0x3e40), 0xf19ec07a63c3ddc57c95b8e9ea6dfcac9f42d0146d9626b5c68701568e223b14) // permutation_comms[9].x_lo
            mstore(add(payload, 0x3e60), 0x0000000000000000000000000000000012a42aa9769475c448735287cf37e99f) // permutation_comms[9].y_hi
            mstore(add(payload, 0x3e80), 0x55a44a374e341e0510ccfafa09162ced050f172459d52381f7bc48df380f6b34) // permutation_comms[9].y_lo
            // Permutation commitment 10, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3ea0), 0x000000000000000000000000000000000774cfe82f597ab68b1849df795ec5bc) // permutation_comms[10].x_hi
            mstore(add(payload, 0x3ec0), 0x2181b31105270ca5fec5b952abcda138941391862a649eb55284860ea35fb443) // permutation_comms[10].x_lo
            mstore(add(payload, 0x3ee0), 0x000000000000000000000000000000000da477026a915080622f4cbab8e4b56d) // permutation_comms[10].y_hi
            mstore(add(payload, 0x3f00), 0x23ba946f70ca99552a7e5fbdcf6d81c2f36800a9e58ccb6c1d102e253b5edd3b) // permutation_comms[10].y_lo
            // Permutation commitment 11, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3f20), 0x00000000000000000000000000000000101ea9ea337774b018f4f2e39c096cb8) // permutation_comms[11].x_hi
            mstore(add(payload, 0x3f40), 0x367a0d38b4aba6ff3a6e050471f7af29522f79d7657c3ab7970720448018e755) // permutation_comms[11].x_lo
            mstore(add(payload, 0x3f60), 0x0000000000000000000000000000000006f370194f948f3dda1030f5b04e7ff7) // permutation_comms[11].y_hi
            mstore(add(payload, 0x3f80), 0x9bed019e1e82100a49f1fa8083e93c86123afda59e481de14cd06b8a6081e5a8) // permutation_comms[11].y_lo
            // Permutation commitment 12, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x3fa0), 0x00000000000000000000000000000000175c1c1ab1c7042c0cc8b4f4b8f96394) // permutation_comms[12].x_hi
            mstore(add(payload, 0x3fc0), 0x4628b177d8d3d2d7a1e0a9e1dfdb841cc02c7dd50e9da5a11417825886e8cff7) // permutation_comms[12].x_lo
            mstore(add(payload, 0x3fe0), 0x0000000000000000000000000000000015ecec653e154b9c90a18bfa1574137e) // permutation_comms[12].y_hi
            mstore(add(payload, 0x4000), 0x2b48663abd6abcf8c696d1a364735137902bcf6b49b0e0f0ec831e0a2feba97d) // permutation_comms[12].y_lo
            // Permutation commitment 13, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x4020), 0x0000000000000000000000000000000009f54f7486d58a94b5300d16f96b99e1) // permutation_comms[13].x_hi
            mstore(add(payload, 0x4040), 0x14fb91bf0ebdc47688c8a87804298d1fdf4d0f9fd5b4b2bb9c08d8ebde204646) // permutation_comms[13].x_lo
            mstore(add(payload, 0x4060), 0x0000000000000000000000000000000010d2c74d28dbc0cd5551f53e21d309a4) // permutation_comms[13].y_hi
            mstore(add(payload, 0x4080), 0x42741309a56f937f62ec6e3270c04ec1d769e45a53168b183ba2c14868c2b2fe) // permutation_comms[13].y_lo
            // Permutation commitment 14, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x40a0), 0x00000000000000000000000000000000004b0e64321d3bc0b297b7891fa6a24a) // permutation_comms[14].x_hi
            mstore(add(payload, 0x40c0), 0xbe4ac5e2d6e74892e8129052af3fb704dd2a252a1fb73d1568e9def4a4bf8790) // permutation_comms[14].x_lo
            mstore(add(payload, 0x40e0), 0x000000000000000000000000000000001275a69091f76087f4ad4298cbb52d4e) // permutation_comms[14].y_hi
            mstore(add(payload, 0x4100), 0x0e2edebc4df0aea6273c663b774f459e68183d116aef123fa7d774e69e3b371b) // permutation_comms[14].y_lo
            // Permutation commitment 15, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x4120), 0x000000000000000000000000000000001602526801c9ce1743380a7b873d4416) // permutation_comms[15].x_hi
            mstore(add(payload, 0x4140), 0xfcbf0d46c0a1d607638f1111831bf10419276a99df58694778eb1e9b5b28ee1e) // permutation_comms[15].x_lo
            mstore(add(payload, 0x4160), 0x0000000000000000000000000000000002998a8fb915f05d36c416a2853258d4) // permutation_comms[15].y_hi
            mstore(add(payload, 0x4180), 0xf9503c9cbecf0546d6b56e9dddb6fe242b8da207222ff0bd9f0bd45b37829403) // permutation_comms[15].y_lo
            // Permutation commitment 16, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x41a0), 0x00000000000000000000000000000000144bf350086fb366482d44ae510b3f05) // permutation_comms[16].x_hi
            mstore(add(payload, 0x41c0), 0x43e7d2dcffcda4f1f5100806568dd74e70eeb5ae876674ece84efa23708d8d58) // permutation_comms[16].x_lo
            mstore(add(payload, 0x41e0), 0x00000000000000000000000000000000036969a05060b4752f19c523bbda3153) // permutation_comms[16].y_hi
            mstore(add(payload, 0x4200), 0x4987230267df5be47ffaefa1eeb8a44a972d17d3742ea08df2759ad61f3ef822) // permutation_comms[16].y_lo
            // Permutation commitment 17, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x4220), 0x000000000000000000000000000000000e4a5fd86ccac550f23dfa2a6f7fc281) // permutation_comms[17].x_hi
            mstore(add(payload, 0x4240), 0x42a3dd4f079c114125822ee7413a8de8c9c90d7331a33a8761956e52d9679412) // permutation_comms[17].x_lo
            mstore(add(payload, 0x4260), 0x000000000000000000000000000000000b01a3dee22996e780b8122eaa446fc1) // permutation_comms[17].y_hi
            mstore(add(payload, 0x4280), 0x693c05363812322e7adbd966730d1dd6542d5b973f2aa963d6ab531fa133ee5a) // permutation_comms[17].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x42a1)
        }
    }
}