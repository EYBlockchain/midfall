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
            mstore(add(payload, 0x0000), 0x0d1744d695b5d4c3f0bdef0c15dcae14dad8312bcc970c6efeb0a380b7ca7c3a) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000003) // num_instances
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
            mstore(add(payload, 0x0400), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffff7b) // QC_0 = (-134)
            mstore(add(payload, 0x0420), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffffb4) // QC_1 = (-77)
            mstore(add(payload, 0x0440), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffffea) // QC_2 = (-23)
            mstore(add(payload, 0x0460), 0x6bccfbf7a0064cce68735792d610105e576d83eb4ee84a1c60355e587c74ea61) // QC_3 = 0x6bccfbf7a0064cce68735792d610105e576d83eb4ee84a1c60355e587c74ea61
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0480), 0x0000000000000000000000000000000002161a499d30ad1562ee1420e61c93a0) // fixed_comms[0].x_hi
            mstore(add(payload, 0x04a0), 0xe633ce84060f09a676cb34d6c6bb1d5837995b71644df420aea6ff1d471b1e7d) // fixed_comms[0].x_lo
            mstore(add(payload, 0x04c0), 0x0000000000000000000000000000000011f6522e68e37b5b7d58f29edee454ad) // fixed_comms[0].y_hi
            mstore(add(payload, 0x04e0), 0xc5844578119dcff03a5ad3ce3e7ee06eaa05e6abc0fbd16d7b854f4c6e5f8112) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0500), 0x0000000000000000000000000000000004b50595b01a55163334ce3aee9a60f3) // fixed_comms[1].x_hi
            mstore(add(payload, 0x0520), 0x795c5aed31521437404971fad94f74543d28155483280c87d52e40ac3a27c80e) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0540), 0x0000000000000000000000000000000015918499fa185f20a99f9ec6da7c053b) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0560), 0x1427cbf8929f116ac75de439ec95d5b11e278fd8f3c12b78e29041e03075c366) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0580), 0x00000000000000000000000000000000110de8e80efc86e90b587119a021fa85) // fixed_comms[2].x_hi
            mstore(add(payload, 0x05a0), 0x134b208f1b3d3de285eb248638003979884b368eb3ffcc48c6c559aa1d791667) // fixed_comms[2].x_lo
            mstore(add(payload, 0x05c0), 0x000000000000000000000000000000000578bd93776221a743d2bfdc357965c8) // fixed_comms[2].y_hi
            mstore(add(payload, 0x05e0), 0xb37f957e97aafa4bb816c3d9bcccf65a2985b81485631c507e3b27a329a2cb45) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0600), 0x0000000000000000000000000000000010d8404667a639c88c41f93b15a45abc) // fixed_comms[3].x_hi
            mstore(add(payload, 0x0620), 0xc3659203632a7e29d9ce4ddba26e4f96c1e190336c619105903ade60998d0f94) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0640), 0x000000000000000000000000000000000a7251062ba611ec9d1e1653519ca459) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0660), 0x60b92aee8845ff48c78ecfee917a281cc6a865c251f696334a4fe2fae93b9bdc) // fixed_comms[3].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0680), 0x000000000000000000000000000000000fe1e7b8680707f4acb412d12226e069) // permutation_comms[0].x_hi
            mstore(add(payload, 0x06a0), 0x174b749dade04cd1b567bdf10544cb195608a8e69397e3baa853ae6debfc47c0) // permutation_comms[0].x_lo
            mstore(add(payload, 0x06c0), 0x000000000000000000000000000000000abd4984417adb47cbdecbdb8d4c22b4) // permutation_comms[0].y_hi
            mstore(add(payload, 0x06e0), 0x378249097102fe8a17fa8ecb7b0756aa50703ced5926bd432162327e0a46e4da) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0700), 0x0000000000000000000000000000000010169c3170aa469aaca57ee2f4296598) // permutation_comms[1].x_hi
            mstore(add(payload, 0x0720), 0x24198cb9aab02534e6b513c081779ccb1c14495b3d3e6d5c01389ce130094847) // permutation_comms[1].x_lo
            mstore(add(payload, 0x0740), 0x00000000000000000000000000000000027ca0d0fe8fb583a23c0b2ca65ead44) // permutation_comms[1].y_hi
            mstore(add(payload, 0x0760), 0x37e3ce7d093709bbf2fb757e0fc190a22a04d91c9937c30aa2f6e6a625bea2e5) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0780), 0x000000000000000000000000000000000a54d9abb1c75024bb2d6b9a396ecdd7) // permutation_comms[2].x_hi
            mstore(add(payload, 0x07a0), 0x395c67de8c05e907733e2c0ef741b305b19fe7b7844bf02e0b288fe54ac81908) // permutation_comms[2].x_lo
            mstore(add(payload, 0x07c0), 0x00000000000000000000000000000000033e6a56ae9b629892c9a9dca711db4e) // permutation_comms[2].y_hi
            mstore(add(payload, 0x07e0), 0xb3f9a38a3d3918d9eec392b23b3e9128b8ddb0b008fa5db220c69a477aba904c) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0800), 0x00000000000000000000000000000000071ac31b78c9dd88056fb717dca91c7b) // permutation_comms[3].x_hi
            mstore(add(payload, 0x0820), 0xa73f7acf0e504ab041ca508fc0486ae49f6a80603a66b58007c0accdf0ab718c) // permutation_comms[3].x_lo
            mstore(add(payload, 0x0840), 0x00000000000000000000000000000000040dde272bf4d3f6530561ca2722e375) // permutation_comms[3].y_hi
            mstore(add(payload, 0x0860), 0x387b5d365f33a972d93353f37a3fabd8c8b4075048be8b1cde2fab2414595fdb) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0880), 0x000000000000000000000000000000000dd75943b228fb75e92eed847d9cc8b3) // permutation_comms[4].x_hi
            mstore(add(payload, 0x08a0), 0x82798fb946eeacac21043ac5104d704f1b38a7978f05bc7aa5cca10ada534f69) // permutation_comms[4].x_lo
            mstore(add(payload, 0x08c0), 0x000000000000000000000000000000000c237cf813c0191cd3a01cb99492c1d6) // permutation_comms[4].y_hi
            mstore(add(payload, 0x08e0), 0x86e1bcd1391c67961f0f0651aa21e792be5f7deb646a37371b0625a2e7f7c0b0) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0900), 0x000000000000000000000000000000000fe9dfc6066e7cb2746cfdf3431c75e7) // permutation_comms[5].x_hi
            mstore(add(payload, 0x0920), 0xe35e464c80d47e4eb1d04fcb2d2cd9da6ec72c1526ea63102f525287a0711746) // permutation_comms[5].x_lo
            mstore(add(payload, 0x0940), 0x0000000000000000000000000000000014da3a9060f157ea6378c42c4b3081e8) // permutation_comms[5].y_hi
            mstore(add(payload, 0x0960), 0x35a0f31ddbaa3bb72a558ad934cd5b6949273aa40a8cf5610f208c557891337e) // permutation_comms[5].y_lo
            // Permutation commitment 6, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0980), 0x00000000000000000000000000000000124eda5fd162904f0dcccbd27758b3a4) // permutation_comms[6].x_hi
            mstore(add(payload, 0x09a0), 0x44665d36c1ca8b89be7b001dfcee9580128f658dd8698847db0776894f671ba5) // permutation_comms[6].x_lo
            mstore(add(payload, 0x09c0), 0x0000000000000000000000000000000006b996c259c4f9a16537008883be9a3f) // permutation_comms[6].y_hi
            mstore(add(payload, 0x09e0), 0x1c751bfd1d83b6757cc6b39cefb188e8e6d86de8f73620d5e4a61ec07ec06d4d) // permutation_comms[6].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x0a01)
        }
    }
}