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
            mstore(add(payload, 0x0000), 0x60ab62bd19c954078a05a7aab07481c6ca8b5e0857c934fb6f5961c21a15f4bf) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000002) // num_instances
            mstore(add(payload, 0x0040), 0x0000000000000000000000000000000000000000000000000000000000000008) // k
            mstore(add(payload, 0x0060), 0x7379b9abd673dfcaeb069e300198362d4e69e65efcfe5da300ffffff01000001) // n_inv
            mstore(add(payload, 0x0080), 0x4f9b4098e2e9f12e6b368121ac0cf4ad0a0865a899e8deff4935bd2f817f694b) // omega
            mstore(add(payload, 0x00a0), 0x18ba7658084c71a467e701a945e9b713df7b4ee66e4caccb7d01866add958780) // omega_inv
            mstore(add(payload, 0x00c0), 0x5e73ed8c432405d0ae25b21df6c52b2a6c7876bf0928e68fae34a81e1cfca2ec) // omega_inv_to_l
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
            mstore(add(payload, 0x0400), 0x0703a40bf9b4dd8e8d35787cf71b8b0c6b14fa46752ceb48129c956343ed35a2) // QC_0 = 0x703a40bf9b4dd8e8d35787cf71b8b0c6b14fa46752ceb48129c956343ed35a2
            mstore(add(payload, 0x0420), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000000) // QC_1 = (-1)
            mstore(add(payload, 0x0440), 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfefffffffeffffff3e) // QC_2 = (-195)
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0460), 0x000000000000000000000000000000000eadd1f82d9a8db1b9b516b952df2c7d) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0480), 0x732282fffa2e2e62900101f4c23f7f17ac7b65159ba583ce79dad0d1ec9b99f0) // fixed_comms[0].x_lo
            mstore(add(payload, 0x04a0), 0x0000000000000000000000000000000012c449d290574dc5f383537ecfbab77c) // fixed_comms[0].y_hi
            mstore(add(payload, 0x04c0), 0xc8cd8566924915bf84c03c45d3b8142f326e5c2bdc22e994be7056758ead280c) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04e0), 0x00000000000000000000000000000000014893fb290d6d2dcbac6708c04e1762) // fixed_comms[1].x_hi
            mstore(add(payload, 0x0500), 0x8a4d5d53cd6feb9ead1a2faf6212ad83194d4c3913e207a580e843958b5e9b20) // fixed_comms[1].x_lo
            mstore(add(payload, 0x0520), 0x0000000000000000000000000000000010249a1f73c9c506fa7f13f995c76a40) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0540), 0x51d708f255eb52ed885923bf80759e8dde0d1de13d04d2da9dc6a69de27ddbd7) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0560), 0x00000000000000000000000000000000071aad391c70747fb06ca10cf5a9b402) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0580), 0xd685ef99f2f1cc00bec3952edf98a388307b96d3bcd57c97aa33b1f717c4969b) // fixed_comms[2].x_lo
            mstore(add(payload, 0x05a0), 0x00000000000000000000000000000000059fd493da4233275bcca912fd8c50cc) // fixed_comms[2].y_hi
            mstore(add(payload, 0x05c0), 0xf27b20da208f5a0da4e34cea15d8e951ba502f578cd293c38518b7fafc88d60c) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05e0), 0x000000000000000000000000000000001231ba1eb1366018043974892dc6b508) // fixed_comms[3].x_hi
            mstore(add(payload, 0x0600), 0x14b94739d7f4756cc0abb4d8b3f85810072a3b4448a9ee8aa6ff34e15c82a4ce) // fixed_comms[3].x_lo
            mstore(add(payload, 0x0620), 0x0000000000000000000000000000000015e9f9f5aa37e82772df305ac97dcb44) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0640), 0xec66a91e94545d489d4f44be002dc48ca47058dc5c69276993beac5f569be5ce) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0660), 0x00000000000000000000000000000000017a8994b515ed1b9fcc310bffe5fcb1) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0680), 0x3ca8759d019b18c7f4a646bfe57b721cecf60e266b37f9bc6aae54dd46272a28) // fixed_comms[4].x_lo
            mstore(add(payload, 0x06a0), 0x0000000000000000000000000000000007511386a6c864dc2d1bd981b04cf832) // fixed_comms[4].y_hi
            mstore(add(payload, 0x06c0), 0x21118cfdd834d9c865f4ebfb5f4f625e7e5530354d126acb0f58fab770fdcf6b) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06e0), 0x0000000000000000000000000000000007f044bc11031123d648d1080e3b8c5e) // fixed_comms[5].x_hi
            mstore(add(payload, 0x0700), 0xc47e5d61375f36b9fe5f33c559179d29c38733f4b9fae1c7579851d22bd8113a) // fixed_comms[5].x_lo
            mstore(add(payload, 0x0720), 0x00000000000000000000000000000000058d5433e92acfa4354d0e5cfecca38b) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0740), 0x874b78d34348a9b8d544ef6c1715809b4893757ac342775a360cfe51b5f24f54) // fixed_comms[5].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0760), 0x0000000000000000000000000000000017a95325ca9dda2c60d4e35c7ac600a6) // permutation_comms[0].x_hi
            mstore(add(payload, 0x0780), 0xe7b46f05b6e59a937086100a4b50dad035da57c8e044206612f6f3a80f969202) // permutation_comms[0].x_lo
            mstore(add(payload, 0x07a0), 0x000000000000000000000000000000000958c61d572d97e60551a9fd8dc45bc5) // permutation_comms[0].y_hi
            mstore(add(payload, 0x07c0), 0x7be35364723e9cac0c785c8659c79d59b38ea7984629b7afb6b5a9114a5f99a5) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07e0), 0x000000000000000000000000000000000bf3718dc2c974b25dd1a6651ca97379) // permutation_comms[1].x_hi
            mstore(add(payload, 0x0800), 0x751ff68b73ee511c8420490f95a952e324c73371626b5d6fd77ea22161a47232) // permutation_comms[1].x_lo
            mstore(add(payload, 0x0820), 0x000000000000000000000000000000000d5f928124aa1ecf62828a71616236d1) // permutation_comms[1].y_hi
            mstore(add(payload, 0x0840), 0xb3098d5146f72e1b3a31449e260948788a61ad6fcda61f04353e718efc2bea0b) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0860), 0x000000000000000000000000000000000a54d9abb1c75024bb2d6b9a396ecdd7) // permutation_comms[2].x_hi
            mstore(add(payload, 0x0880), 0x395c67de8c05e907733e2c0ef741b305b19fe7b7844bf02e0b288fe54ac81908) // permutation_comms[2].x_lo
            mstore(add(payload, 0x08a0), 0x00000000000000000000000000000000033e6a56ae9b629892c9a9dca711db4e) // permutation_comms[2].y_hi
            mstore(add(payload, 0x08c0), 0xb3f9a38a3d3918d9eec392b23b3e9128b8ddb0b008fa5db220c69a477aba904c) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08e0), 0x00000000000000000000000000000000071ac31b78c9dd88056fb717dca91c7b) // permutation_comms[3].x_hi
            mstore(add(payload, 0x0900), 0xa73f7acf0e504ab041ca508fc0486ae49f6a80603a66b58007c0accdf0ab718c) // permutation_comms[3].x_lo
            mstore(add(payload, 0x0920), 0x00000000000000000000000000000000040dde272bf4d3f6530561ca2722e375) // permutation_comms[3].y_hi
            mstore(add(payload, 0x0940), 0x387b5d365f33a972d93353f37a3fabd8c8b4075048be8b1cde2fab2414595fdb) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0960), 0x000000000000000000000000000000000dd75943b228fb75e92eed847d9cc8b3) // permutation_comms[4].x_hi
            mstore(add(payload, 0x0980), 0x82798fb946eeacac21043ac5104d704f1b38a7978f05bc7aa5cca10ada534f69) // permutation_comms[4].x_lo
            mstore(add(payload, 0x09a0), 0x000000000000000000000000000000000c237cf813c0191cd3a01cb99492c1d6) // permutation_comms[4].y_hi
            mstore(add(payload, 0x09c0), 0x86e1bcd1391c67961f0f0651aa21e792be5f7deb646a37371b0625a2e7f7c0b0) // permutation_comms[4].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x09e1)
        }
    }
}