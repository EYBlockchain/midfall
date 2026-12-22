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
            mstore(add(payload, 0x0000), 0x5d9f7e45cae2f0442d381471db189223897230e683d6bdfeba0154f334a909ae) // vk_digest
            mstore(add(payload, 0x0020), 0x0000000000000000000000000000000000000000000000000000000000000001) // num_instances
            mstore(add(payload, 0x0040), 0x000000000000000000000000000000000000000000000000000000000000000b) // k
            mstore(add(payload, 0x0060), 0x73df299e3f3849988a3370cd08a0a3ca53132c4e7f9e5c33801fffff00200001) // n_inv
            mstore(add(payload, 0x0080), 0x6d031f1b5c49c83409f1ca610a08f16655ea6811be9c622d4a838b5d59cd79e5) // omega
            mstore(add(payload, 0x00a0), 0x55612c879036d62fae65b5bdd485b39aa954d02ff707ac89dc982deab639eb06) // omega_inv
            mstore(add(payload, 0x00c0), 0x18ba7658084c71a467e701a945e9b713df7b4ee66e4caccb7d01866add958780) // omega_inv_to_l
            mstore(add(payload, 0x00e0), 0x0000000000000000000000000000000000000000000000000000000000000000) // has_accumulator
            mstore(add(payload, 0x0100), 0x0000000000000000000000000000000000000000000000000000000000000000) // acc_offset
            mstore(add(payload, 0x0120), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limbs
            mstore(add(payload, 0x0140), 0x0000000000000000000000000000000000000000000000000000000000000000) // num_acc_limb_bits
            mstore(add(payload, 0x0160), 0x1c44f980ed79f8b50afc33bbdce59e876ab9d01bb99e062798e9352891f61963) // quotient_manifest_hash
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
            mstore(add(payload, 0x0400), 0x1b0000191f000000000000000000000000000000000000000000000000000000) // quotient_program
            // Fixed-column commitment 0, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0420), 0x0000000000000000000000000000000014c08f09f305e5ef3ec5eb2dc8ec8d0b) // fixed_comms[0].x_hi
            mstore(add(payload, 0x0440), 0x11995b8d463cd41a639b1f7405c70827ab236d9b9e42940c6553512652cb373b) // fixed_comms[0].x_lo
            mstore(add(payload, 0x0460), 0x000000000000000000000000000000001639ec82e8a4354bbee4deb5e99582ad) // fixed_comms[0].y_hi
            mstore(add(payload, 0x0480), 0xf298d6d03b2e2020fa85bd08fe9e53b3430c378edcaf9232c2b074ac540d39ce) // fixed_comms[0].y_lo
            // Fixed-column commitment 1, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x04a0), 0x000000000000000000000000000000000cc653d8c9577da47624bd0454405dee) // fixed_comms[1].x_hi
            mstore(add(payload, 0x04c0), 0x61655a6feafb0a3f0c856849c126090aa0d6c0d72353458606a3900362f67861) // fixed_comms[1].x_lo
            mstore(add(payload, 0x04e0), 0x000000000000000000000000000000000ea8626baa1ac45fd9f686a422dac9fc) // fixed_comms[1].y_hi
            mstore(add(payload, 0x0500), 0x3770b8bc3345db58e7ff7c40ed30d3bdf22c5a3d240889cac17b73087ab76069) // fixed_comms[1].y_lo
            // Fixed-column commitment 2, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0520), 0x000000000000000000000000000000000805c54602a4b2dbecbf65bf1f1087a0) // fixed_comms[2].x_hi
            mstore(add(payload, 0x0540), 0x15a0b4b2443e87a6eec7397f3b55808210c26b15ae9bdd21b5da83db505f9284) // fixed_comms[2].x_lo
            mstore(add(payload, 0x0560), 0x000000000000000000000000000000000c4ac289ef76da56a0b816610dbce681) // fixed_comms[2].y_hi
            mstore(add(payload, 0x0580), 0x14f634c78d431486580dd5be050710ee3ed0e00917286b6802e45350bf431dc9) // fixed_comms[2].y_lo
            // Fixed-column commitment 3, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x05a0), 0x000000000000000000000000000000000071be12872aa1b36daaf49e10a68d5c) // fixed_comms[3].x_hi
            mstore(add(payload, 0x05c0), 0x268409f5a51ba6770a89c6ec85e677d44fa5d3153cc138e6480d7a1dca67fc86) // fixed_comms[3].x_lo
            mstore(add(payload, 0x05e0), 0x0000000000000000000000000000000003681ce4e95133c99b724ee63b7acf37) // fixed_comms[3].y_hi
            mstore(add(payload, 0x0600), 0x213e8e977d127f7e88c3a34fa4abd0c5310057c69ec476f9ae49446bf8dd480d) // fixed_comms[3].y_lo
            // Fixed-column commitment 4, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0620), 0x00000000000000000000000000000000182f3858af849636d7de633a421b5090) // fixed_comms[4].x_hi
            mstore(add(payload, 0x0640), 0x34903f34a948d13eeab1fdd0431f4f5932e1971e49f2eb1264b913240f92a7d3) // fixed_comms[4].x_lo
            mstore(add(payload, 0x0660), 0x0000000000000000000000000000000016355773e67cc559951c3edba72bf3eb) // fixed_comms[4].y_hi
            mstore(add(payload, 0x0680), 0x506254ba9a7d5694fec39fb0c25d5701b74b64fce8f02677a3d08c661e369dde) // fixed_comms[4].y_lo
            // Fixed-column commitment 5, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x06a0), 0x000000000000000000000000000000001822035364070c8dd43619af5f7deda3) // fixed_comms[5].x_hi
            mstore(add(payload, 0x06c0), 0x4b7e83d72368eec757d454d591fa457713e482b655f689685fdc394b2159dc1a) // fixed_comms[5].x_lo
            mstore(add(payload, 0x06e0), 0x00000000000000000000000000000000012fd5d7a391e2ba2f90e2d7b0ce749c) // fixed_comms[5].y_hi
            mstore(add(payload, 0x0700), 0xbbf0503d13a60fc4808c8d3bd34fd81053c3d6f6e9c28002ca7626c3cd54ecdc) // fixed_comms[5].y_lo
            // Fixed-column commitment 6, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0720), 0x000000000000000000000000000000000b82f789d2cccee0552686ece53aed8e) // fixed_comms[6].x_hi
            mstore(add(payload, 0x0740), 0x159fcea56a6563518f8f45ed85821f20700df9ba19418b72dbf82f6bb20fa0a1) // fixed_comms[6].x_lo
            mstore(add(payload, 0x0760), 0x000000000000000000000000000000000878be834a387ae5de2d5470a9b2b35b) // fixed_comms[6].y_hi
            mstore(add(payload, 0x0780), 0x8875575cb98d6d078b55b747f45c98883d9795afb659edb11f2dddab04cdcb15) // fixed_comms[6].y_lo
            // Fixed-column commitment 7, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x07a0), 0x000000000000000000000000000000000521a1e885577336d4a4508a7058b865) // fixed_comms[7].x_hi
            mstore(add(payload, 0x07c0), 0x8c9112f086aa4c0b37168134a6f3ee27ddac9bffe4eceb75911bda6daadf24b4) // fixed_comms[7].x_lo
            mstore(add(payload, 0x07e0), 0x000000000000000000000000000000000bf739e94820129a0417fcf584f08c54) // fixed_comms[7].y_hi
            mstore(add(payload, 0x0800), 0xb46a3cc84f597072c8439d243d156ed19bde167abc72cf27b83e207d7961f29e) // fixed_comms[7].y_lo
            // Fixed-column commitment 8, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0820), 0x0000000000000000000000000000000001f5badd950344b4dbe122c4789c5c03) // fixed_comms[8].x_hi
            mstore(add(payload, 0x0840), 0xf8d78ff93da8c13bf0124c4a0094e8d712a174d5171bda1a6a9d09fe2dde2d1d) // fixed_comms[8].x_lo
            mstore(add(payload, 0x0860), 0x0000000000000000000000000000000009181cc111844b5e522e23195ccb5c50) // fixed_comms[8].y_hi
            mstore(add(payload, 0x0880), 0xd979ab7dfd0888aca1a9cc4c476a0123fc2007bab3c4ac67be9d48f9307303e2) // fixed_comms[8].y_lo
            // Fixed-column commitment 9, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x08a0), 0x000000000000000000000000000000000183b074d4e7762d6a348bb9bed05482) // fixed_comms[9].x_hi
            mstore(add(payload, 0x08c0), 0xe1dd54773e7124c5d710e51227c8b8e1e8ee7148b17857b05242319c0d6a78ef) // fixed_comms[9].x_lo
            mstore(add(payload, 0x08e0), 0x00000000000000000000000000000000048683c42cfc3a1c4fe15c43bf764964) // fixed_comms[9].y_hi
            mstore(add(payload, 0x0900), 0x592de8dff28cf5fd81af6a071f9e0ae5bdc25267115264790e0cbab2b954c364) // fixed_comms[9].y_lo
            // Fixed-column commitment 10, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0920), 0x000000000000000000000000000000001234d6531f0cf8bfa75cdd60bcc07882) // fixed_comms[10].x_hi
            mstore(add(payload, 0x0940), 0x74864c2f743decd220a34651500b90fc047cbd6602ec89a7ecee0fe20e1344ab) // fixed_comms[10].x_lo
            mstore(add(payload, 0x0960), 0x00000000000000000000000000000000043279c302629556081f1997128b1440) // fixed_comms[10].y_hi
            mstore(add(payload, 0x0980), 0x4a5dc0da285d4c093b4ff0e23f4bc0b24187190cf4bcdccd9ad7d56cc7128ad0) // fixed_comms[10].y_lo
            // Fixed-column commitment 11, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x09a0), 0x000000000000000000000000000000000aa71895893cccd3243ca80886ae3531) // fixed_comms[11].x_hi
            mstore(add(payload, 0x09c0), 0x520f61568a5f828adf51a4c629f0ae7c07f6b6d919d1345359b24c39f4ea969f) // fixed_comms[11].x_lo
            mstore(add(payload, 0x09e0), 0x00000000000000000000000000000000145b4b5767f8f9860df450669e6daff3) // fixed_comms[11].y_hi
            mstore(add(payload, 0x0a00), 0xf32d4d0a84d06fa3e73242f8bb4adc7fe1a07910561429d2415656d4a0cf238e) // fixed_comms[11].y_lo
            // Fixed-column commitment 12, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0a20), 0x0000000000000000000000000000000011619d7c3bc0d178b59be370072c3edb) // fixed_comms[12].x_hi
            mstore(add(payload, 0x0a40), 0xea7839ffa52471951c902277eeb2e8f9d1cfa7c711d9ebff295253b5dabc9781) // fixed_comms[12].x_lo
            mstore(add(payload, 0x0a60), 0x000000000000000000000000000000000bc314bb069a5741aa095fe7554ca986) // fixed_comms[12].y_hi
            mstore(add(payload, 0x0a80), 0x775f1ef4e0c169a1564704af3872c2b9c3a77147fcd2b1a7ca03d517a8211494) // fixed_comms[12].y_lo
            // Fixed-column commitment 13, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0aa0), 0x00000000000000000000000000000000046571118b7e78c29314ff1998f3a9a5) // fixed_comms[13].x_hi
            mstore(add(payload, 0x0ac0), 0xc0a892c7361b08a061589590f36d19bbcdc14c09884b818bc51bdf84dfa01249) // fixed_comms[13].x_lo
            mstore(add(payload, 0x0ae0), 0x00000000000000000000000000000000080de0cc712de93a04d0306bc388c7e8) // fixed_comms[13].y_hi
            mstore(add(payload, 0x0b00), 0x976835f87c7c26bca7f50277d0b25503f51e66fde3f74f417fbe810d5d2dfce2) // fixed_comms[13].y_lo
            // Fixed-column commitment 14, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0b20), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].x_hi
            mstore(add(payload, 0x0b40), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].x_lo
            mstore(add(payload, 0x0b60), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].y_hi
            mstore(add(payload, 0x0b80), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[14].y_lo
            // Fixed-column commitment 15, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ba0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].x_hi
            mstore(add(payload, 0x0bc0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].x_lo
            mstore(add(payload, 0x0be0), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].y_hi
            mstore(add(payload, 0x0c00), 0x0000000000000000000000000000000000000000000000000000000000000000) // fixed_comms[15].y_lo
            // Fixed-column commitment 16, stored as one
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0c20), 0x0000000000000000000000000000000007ab257e4c8eca9a51a481d817ffabfe) // fixed_comms[16].x_hi
            mstore(add(payload, 0x0c40), 0x7d8596dbcc30ef499c1c266260827e3db7ae3e561b3907b0c0738f978e3041a9) // fixed_comms[16].x_lo
            mstore(add(payload, 0x0c60), 0x0000000000000000000000000000000015c80acb7578771b9ad67c64c772d778) // fixed_comms[16].y_hi
            mstore(add(payload, 0x0c80), 0xc5dc0cd42f3da95b07c1838b01b21d728c33033b8c0c2fd94a6aa6660f56e39d) // fixed_comms[16].y_lo
            // Permutation commitment 0, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ca0), 0x00000000000000000000000000000000087d7b7987629afbf0d843f0ad73f8d9) // permutation_comms[0].x_hi
            mstore(add(payload, 0x0cc0), 0xb791dd5e137f91b3277e1c26110efc44cd367e890469ce2deab83cac4fe80c3f) // permutation_comms[0].x_lo
            mstore(add(payload, 0x0ce0), 0x0000000000000000000000000000000013cf7f63bde235b03df472452b769542) // permutation_comms[0].y_hi
            mstore(add(payload, 0x0d00), 0x0c627de16ee6058a085ff07ec60757388dfd7a1d4df70ff37f30233ab7a6b2d2) // permutation_comms[0].y_lo
            // Permutation commitment 1, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0d20), 0x0000000000000000000000000000000004b55bfaa79595b7ecb5494e9d7bd3ee) // permutation_comms[1].x_hi
            mstore(add(payload, 0x0d40), 0x590dfd21f1591b7195a42f05cd2d8cf623d2e3f1ba0f393dd3570c22de2a0f22) // permutation_comms[1].x_lo
            mstore(add(payload, 0x0d60), 0x0000000000000000000000000000000019439fc86b0c7b0087c0bae476673489) // permutation_comms[1].y_hi
            mstore(add(payload, 0x0d80), 0xddddd98113b5b5699d48f3ce99882ce3552a2045c9093c67ad50f4652d26b12b) // permutation_comms[1].y_lo
            // Permutation commitment 2, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0da0), 0x000000000000000000000000000000000aeadfaa90353b6694a03d8c685d83d4) // permutation_comms[2].x_hi
            mstore(add(payload, 0x0dc0), 0xe33863f5f203d57df469c81556429638a39282636a9f4c5bc72e56c208e7f1c4) // permutation_comms[2].x_lo
            mstore(add(payload, 0x0de0), 0x00000000000000000000000000000000186e72d92472696e8a56d09482357af7) // permutation_comms[2].y_hi
            mstore(add(payload, 0x0e00), 0x263b5bf8bfc48a410abd17f15a89809aa95b35a7801e92951a29b4422afda762) // permutation_comms[2].y_lo
            // Permutation commitment 3, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0e20), 0x000000000000000000000000000000001151cccf8c6f020bdaec7aef225117cb) // permutation_comms[3].x_hi
            mstore(add(payload, 0x0e40), 0x4b3fac45d9571f30a3aba2f62f3d3571e8d9bd5ccd997c8ba6ce62683cdb2c48) // permutation_comms[3].x_lo
            mstore(add(payload, 0x0e60), 0x000000000000000000000000000000000b3697e2a24d5d08fc111321c6fb4681) // permutation_comms[3].y_hi
            mstore(add(payload, 0x0e80), 0x91ce63a2edd51fdf5573823bc5e2fc26e2ac900947eb4a499e792b2ef04e8d71) // permutation_comms[3].y_lo
            // Permutation commitment 4, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0ea0), 0x0000000000000000000000000000000003baa9786a2c1e9effb4ef54ea5293eb) // permutation_comms[4].x_hi
            mstore(add(payload, 0x0ec0), 0x6a3d6214b528d7913e901843d1aa83df21fbc393b53a1ccf4d5e2940bd7e8a8c) // permutation_comms[4].x_lo
            mstore(add(payload, 0x0ee0), 0x000000000000000000000000000000000ffbb4696f002d7bd64739cc38686f01) // permutation_comms[4].y_hi
            mstore(add(payload, 0x0f00), 0x93e7d5b2491a24c838da445179a5ed8fe4c8db3888745ec341277af11e0a939c) // permutation_comms[4].y_lo
            // Permutation commitment 5, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0f20), 0x00000000000000000000000000000000142d07823abeb5c02ffbaf1689f4e29f) // permutation_comms[5].x_hi
            mstore(add(payload, 0x0f40), 0x530b7473cb6ae7b53485592ad9e1c52d440d801e45d9460cd164fbb283e34097) // permutation_comms[5].x_lo
            mstore(add(payload, 0x0f60), 0x00000000000000000000000000000000120dc7b8f6078ac67f06998f1fb700f6) // permutation_comms[5].y_hi
            mstore(add(payload, 0x0f80), 0xbe409779ba21ed2fd10a729cbf5d2057f07f64e6f6d69493acf80b661bccbeee) // permutation_comms[5].y_lo
            // Permutation commitment 6, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x0fa0), 0x00000000000000000000000000000000124eda5fd162904f0dcccbd27758b3a4) // permutation_comms[6].x_hi
            mstore(add(payload, 0x0fc0), 0x44665d36c1ca8b89be7b001dfcee9580128f658dd8698847db0776894f671ba5) // permutation_comms[6].x_lo
            mstore(add(payload, 0x0fe0), 0x0000000000000000000000000000000006b996c259c4f9a16537008883be9a3f) // permutation_comms[6].y_hi
            mstore(add(payload, 0x1000), 0x1c751bfd1d83b6757cc6b39cefb188e8e6d86de8f73620d5e4a61ec07ec06d4d) // permutation_comms[6].y_lo
            // Permutation commitment 7, also a 4-word
            // EIP-2537 padded uncompressed G1 slot.
            mstore(add(payload, 0x1020), 0x000000000000000000000000000000001022d0af5f6884641e6e487373d762aa) // permutation_comms[7].x_hi
            mstore(add(payload, 0x1040), 0x4a8ef7323c3d94ce2dfbf914ed5f2b4bfbe56fcfbda5a8589925a941d87ed3ef) // permutation_comms[7].x_lo
            mstore(add(payload, 0x1060), 0x000000000000000000000000000000000c877e1d43ff26d05e1b35c4d2899b2e) // permutation_comms[7].y_hi
            mstore(add(payload, 0x1080), 0x13e0ceac04f7d2faffaf4714c96b4cbb3f34f435f43d3f06011c0869eb64a251) // permutation_comms[7].y_lo

            // Return exactly the INVALID prefix plus the generated payload. The
            // linked verifier pins this byte length and the resulting codehash.
            return(runtime, 0x10a1)
        }
    }
}