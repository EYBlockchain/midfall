import Midfall.Conformance.Bundle

/-! Independent public-test F2 inputs from the two-leaf native export. These values are unsuitable for production. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall

namespace Export

/-- Captured by `scripts/ivc_inputs` with the public test seed.
The verification key has file SHA-256
`61c955a4c8142f3388420c736e4a50cc505a4cf10e135006c86fba09746dd620`.
No generated contract or verifier outcome enters this input. -/
def keyText : String := r###"{
  "advice_column_phase": [
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ],
  "advice_queries": [
    [
      0,
      0
    ],
    [
      1,
      0
    ],
    [
      2,
      0
    ],
    [
      3,
      0
    ],
    [
      4,
      0
    ],
    [
      0,
      1
    ],
    [
      1,
      1
    ],
    [
      2,
      1
    ],
    [
      5,
      0
    ],
    [
      6,
      0
    ],
    [
      7,
      0
    ],
    [
      8,
      0
    ],
    [
      9,
      0
    ],
    [
      10,
      0
    ],
    [
      11,
      0
    ],
    [
      12,
      0
    ],
    [
      13,
      0
    ],
    [
      3,
      1
    ],
    [
      4,
      1
    ],
    [
      5,
      1
    ],
    [
      6,
      1
    ],
    [
      7,
      1
    ],
    [
      8,
      1
    ],
    [
      9,
      1
    ],
    [
      10,
      1
    ],
    [
      0,
      -1
    ],
    [
      1,
      -1
    ],
    [
      2,
      -1
    ],
    [
      3,
      -1
    ],
    [
      4,
      -1
    ],
    [
      5,
      -1
    ],
    [
      6,
      -1
    ],
    [
      7,
      -1
    ],
    [
      8,
      -1
    ],
    [
      9,
      -1
    ],
    [
      10,
      -1
    ],
    [
      11,
      -1
    ],
    [
      12,
      -1
    ],
    [
      13,
      -1
    ],
    [
      14,
      0
    ]
  ],
  "blinding_factors": 9,
  "cs_degree": 5,
  "extended_k": 22,
  "fixed_commitments_compressed_hex": [
    "a140e672ba20ba45ff28c3ea1adac489700f10439e3b0620a5bff6d7a806003ea7bf7b7232528f29951fa2ef74b3aa49",
    "8f90ea96edccb4e100048639445c20ca9f176277579ad3bd2e19a85cad4d1d92984cbda2b853c13ac9cf8c3a57c8c3c5",
    "890dca34197eb324ecd8ff4204ae1839cd3c5007cfb35aeb31a90c5b7809e49d3d1f07facb665fe601a390ef4fce2b9e",
    "ad0f3b0126d299e492dd54d3bd06046ca3cebfc82060b9df3b37e84510b974184098f84355922d1f100ad3a9e71237aa",
    "834a2d9d9f0d352a47afffc520272677689d6f5173ebf3de4ca6d3bf6d2eff8435a37917fbf9e1444fad9b303d9b0cdc",
    "b9e10a4040e5b823291e345d0a4e13aa33bcd4dd7be6faf6f91da2f3a57ad876ec7a87b972c9d91f2b4fd0b2db861091",
    "93d37a6925ffb900fcdf34f450a5be48ae17da5b5891876cb330d0b7c562a1bb86f7837a60976af45dac9225fa53fbaf",
    "b51bea50023a7f03fe164096480ff4d69bd21a9c870323aef378727d97d02293ca13f510ac73861416ad376e8ff50449",
    "91176e263a6f929a9ebf30ec58d589f96a4fa418c1260bd5aa5775341616d64e7d53c74391bd15c67db6d50d420f7523",
    "a2a38f6c8a66fce295ed971664d7ec987894ca6cce5d9be4e6352ee7215b6e7c0946c1c826899bb75bc04e87044b113d",
    "80b53c94b6bc7152b7201101e450d13ce816633c5da2fb87c0b8a04cb993663961ac5cd229701e4f8470cfa1eda5ee87",
    "8e8d7ef71259038ee8e07e04b637116258967c0fba1f3b8824a8fd2ac18184e60269321d32d5fca07f283f8b86825487",
    "814802bfc097f15a2fd14245ca78ac4245b1e14ceadfc63e2044e497bf6518747244bfd7fb2f113641b5aa2e21a98bf7",
    "8dbab6fe26ec3c936618fc0407f9e496981c109a5d6bbb58190fa8c7b35f1d8365d31e017f247e61e968067ea2941fd0",
    "92afc72741032b4e9f04853831c8ecb03953080ee89ce9d0ec4912a7311dfe90fa3313dfaea7e6276eddccf120514723",
    "c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
    "b99e011bfc0151076c35b018e781ae12a6d2551d08dbc440e69eb360050f027ec8c8bd276ab68d1f5213edffe07d9514",
    "8f5b9eecc23be5f9c6910729decd094f81ea9a5e86a20899973f7008cb30938a6fda8ecb325c211406989732806d00ad",
    "ac80a5ed810b13c5de0d4b1b5aa77d387316e7c9ba8c10bb9c35c707e0370f750cac7ec129ff11e4b4d76697b5778c5a",
    "a226b1c4a08b071b1c901021a57efc19e23d4b1e71d8e1f9b6909eb721ebe3e79b82fe6667d2f59612196cdd472c6564",
    "87135cc4ef7975d6cc9402c89610cd2eee3ac154b1c94c42c54cc68734e5574622bebd2b67c7a102fb768ba2009f034c",
    "8a803a40f5addef5b9ceb3d60eb919e076b2c4abfcd6c362d76e1a9757db23cf801ccb104480029b5d2f89c0d5e255ae",
    "b9f810b3de6e10d25dedcbb0f0bdecfccf82c0d11e040e9b1dd79aed6ff2095fa869d9ba8f005b39b4cc259db01ac138",
    "8b23544aa1da6e5a473a63b01023b39d98c152132198b700f6621907015bbcaaf6d88de63a43763fde26b8d0b62c9a23",
    "94a9dde5442ed04fb6b39d757aa68a0789a14aa731bcec252fa88e827cf59d77d28a1b6cccff287b5ea2f88a89f838d8",
    "965e8e531d06228cbff86574b38a0caedf8bd8768306729107627326d7785a6f3926e31d1b61f25bebb43b10fafd3de4",
    "861550037e125e56b8e2bf73ecd9f7b026582e989b4a0800c672cbf9e51e84149c8b85ea0b718f64f1f8cbbef93dc425"
  ],
  "fixed_queries": [
    [
      9,
      0
    ],
    [
      4,
      0
    ],
    [
      5,
      0
    ],
    [
      6,
      0
    ],
    [
      7,
      0
    ],
    [
      8,
      0
    ],
    [
      0,
      0
    ],
    [
      1,
      0
    ],
    [
      2,
      0
    ],
    [
      3,
      0
    ],
    [
      10,
      0
    ],
    [
      11,
      0
    ],
    [
      12,
      0
    ],
    [
      13,
      0
    ],
    [
      14,
      0
    ],
    [
      15,
      0
    ],
    [
      16,
      0
    ],
    [
      17,
      0
    ],
    [
      18,
      0
    ],
    [
      19,
      0
    ],
    [
      20,
      0
    ],
    [
      21,
      0
    ],
    [
      22,
      0
    ],
    [
      23,
      0
    ],
    [
      24,
      0
    ],
    [
      25,
      0
    ],
    [
      26,
      0
    ]
  ],
  "instance_queries": [
    [
      0,
      0
    ],
    [
      1,
      0
    ]
  ],
  "k": 20,
  "n": 1048576,
  "nb_public_inputs": 16,
  "num_advice_columns": 15,
  "num_challenges": 0,
  "num_committed_instances": 1,
  "num_fixed_columns": 27,
  "num_instance_columns": 2,
  "num_lookups": 2,
  "num_trashcans": 1,
  "omega_be_hex": "03e1c54bcb947035a57a6e07cb98de4a2f69e02d265e09d9fece7e0e39898d4b",
  "omega_inv_be_hex": "6c39442eade0092768ac033fa6f608750624a1bb17dbc026ef97c3573a28fc8c",
  "permutation_commitments_compressed_hex": [
    "926b6d3a1a2837fdb573e2aba592c1057f54457fd90b55173eff8e774b6144913a98e3860a9914bd22ffb8a1bf4c1bb4",
    "acd18ec07550a6cb221fc6c1bd159dcaea6220fe2bb0da7e9e1d32602df5fd312fcab8364758a63b65af2f9b339d75d3",
    "b36b17617b6081bc89c4a17f7ca7a2938516103dc32452ecd625d496101cfb2cd1c49a746c38c3c4b314872f29ae00c8",
    "a8d0c35dd239c03e3a5ec0f3100312281e863bc569e3c400de43a3d4fc570705d31e314f6e4cdb80eb6561c4011f1da1",
    "b9d7175647552854bb7085a5e2ff048574449a5236aa72e65c94b8ec2cfe36fe89ef65eeba4c2a3e3758bb4a31c1b080",
    "a21f3bc7d95e140b799b372f8fad087a808849f017e77cd79af3ca38a6cf1ed9eed92d6ad3fc7db72d1aa2769d44b5ce",
    "9952ed4f6125c3695821cfba6c82731e6c8f30110d6b3d2f7abad1cb0816dcc6130c71e589c3434ce56705ee00706d83",
    "b0fd9ae099af9b721c666f8fec605f448478440ab4d7dd027db8b8431a0d762c319c1cd7123675e59a6dadbc9d7d0708",
    "8368c468fd6118cce3bbe930bc1b931b1fb76a8a2331fd0ac16d20920f6e9bae2c37a10b26c428295c3cf665679812fb",
    "8d47749df9a48dc068a1fbef7725db2228e81982edfd41a50d9bebf7e9d1a1415231f8bfff645b8467ca7d08e3f791ff",
    "9648c47075d5d3efbd22a1a25e108c3fdd72df577629d5b947ef65624c356635765a1363d6e0f887a1c8499db8970e9c",
    "86ee3fc54166247c211cec770b5c3c8772979d9cc3108d07048d39446e16b4d5e1f3bc1858cb6ad08990fd0abb6f9cd2",
    "b78103d291f1140801aa09468dd08127a928a846377afa0941fe3ce9e1efec0c8644c0d4adaa20bff3bdfc74253498bd",
    "a8a6ae1ead793e0215dec5af55688a7c8d493ebc5ac6f764102c4dd3c179b0322e4df8cc3e7a87265b246ac36d85a7a1",
    "8e6755e22c502d4b7c29abcbcc4776a181172f9700f3651b031e9c7416494450ded103dea52cd32a40ecce290eb73734",
    "a9532658f4612fc73dd1965af08e518496b41922ffea60aac7a7c8ceb37be8f74266de75ef8d364257c046a3060ffe05",
    "a107b663c92b9236ace2c9e544a5408b05b8979c2518645a2f2bb213864bad007c96f5c43f9302f2604fe6f73f8e7f54",
    "b3908ed024e722d2eae7c991ee3cc080043ef65b0486487cb9f603a26b22fe7603f77b539cec9717403a6f986221db2c"
  ],
  "quotient_poly_degree": 4,
  "scalar_num_bits": 255,
  "schema": 1,
  "selector_flags": [
    {
      "col_idx": 0,
      "is_simple": false
    },
    {
      "col_idx": 1,
      "is_simple": false
    },
    {
      "col_idx": 2,
      "is_simple": false
    },
    {
      "col_idx": 3,
      "is_simple": false
    },
    {
      "col_idx": 4,
      "is_simple": false
    },
    {
      "col_idx": 5,
      "is_simple": false
    },
    {
      "col_idx": 6,
      "is_simple": false
    },
    {
      "col_idx": 7,
      "is_simple": false
    },
    {
      "col_idx": 8,
      "is_simple": false
    },
    {
      "col_idx": 9,
      "is_simple": false
    },
    {
      "col_idx": 10,
      "is_simple": false
    },
    {
      "col_idx": 11,
      "is_simple": false
    },
    {
      "col_idx": 12,
      "is_simple": false
    },
    {
      "col_idx": 13,
      "is_simple": false
    },
    {
      "col_idx": 14,
      "is_simple": true
    },
    {
      "col_idx": 15,
      "is_simple": true
    },
    {
      "col_idx": 16,
      "is_simple": true
    },
    {
      "col_idx": 17,
      "is_simple": false
    },
    {
      "col_idx": 18,
      "is_simple": true
    },
    {
      "col_idx": 19,
      "is_simple": false
    },
    {
      "col_idx": 20,
      "is_simple": true
    },
    {
      "col_idx": 21,
      "is_simple": true
    },
    {
      "col_idx": 22,
      "is_simple": true
    },
    {
      "col_idx": 23,
      "is_simple": true
    },
    {
      "col_idx": 24,
      "is_simple": true
    },
    {
      "col_idx": 25,
      "is_simple": true
    },
    {
      "col_idx": 26,
      "is_simple": false
    }
  ],
  "transcript_repr_be_hex": "6fef609b88a9184d226d6f5e9cbd462895e110f445e28ee6bedc3ac2a0225ba5",
  "truncated_challenges": true
}"###

/-- Public setup and accumulator profile, SHA-256
`6fab0668da312f946e8029f4c9d71a7764cc755436242b80e83bc4c0e90b2e21`. -/
def paramsText : String := r###"{
  "accumulator": {
    "fixed_scalar_tail": [],
    "kind": "pointAndScalar",
    "limb_bits": 56,
    "num_limbs": 7,
    "offset": 4,
    "payload_words": 12
  },
  "curve": "BLS12-381",
  "final_acc_offset": 4,
  "format": "compressed",
  "g1_compressed_hex": "97f1d3a73197d7942695638c4fa9ac0fc3688c4f9774b905a14e3a3f171bac586c55e83ff97a1aeffb3af00adb22c6bb",
  "g2_compressed_hex": "93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8",
  "ivc_g2_compressed_hex": "93e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8",
  "ivc_k": 19,
  "ivc_max_k": 19,
  "ivc_s_g2_compressed_hex": "b1f587467849b0e26733d6b5d1a454852ffd77ccafd3cc5abe5159bff099d9df8ea12897be6d79cfec483f0dd515917a183656c23a397cfa224f560cee68e24f7774e7d5988d66e8487674d4829c9eae48f54daf9fcaca151a6dc8bc03168c14",
  "ivc_srs_sha256": "5e427b6c739021e908be00f8858b4c3f2b84a962b310d86dcabbe05145b105d8",
  "k": 20,
  "max_k": 20,
  "n_g2_compressed_hex": "b3e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8",
  "num_instances": 16,
  "rng": "rand_chacha::ChaCha20Rng",
  "s_g2_compressed_hex": "b1f587467849b0e26733d6b5d1a454852ffd77ccafd3cc5abe5159bff099d9df8ea12897be6d79cfec483f0dd515917a183656c23a397cfa224f560cee68e24f7774e7d5988d66e8487674d4829c9eae48f54daf9fcaca151a6dc8bc03168c14",
  "schema": 1,
  "schema_extension": 2,
  "seed_hex": "6d696466616c6c3a6976633a7075626c69633a746573743a7372733a76312121",
  "srs_kind": "public-test-only",
  "srs_sha256": "4c4c145af86afc6975e7e65947a2c23b9fd70e247b2953502f97cf2465e57c96",
  "trapdoor_note": "PUBLIC TEST SETUP. Never use for production.",
  "trapdoor_s_be_hex": "030046042aec24038b6b29e71ebca59dba2a66c1fcd6a3e86a1a9f331ebf38fb"
}"###

/-- The captured constraint-system file differs from the checked-in
export only in the provenance string. This reproduces the exact test
bytes, SHA-256 `6b8c0bff6c620287bd4514aa67736502ccbf4bf75cd3a79d7741ea4efdb94460`. -/
def systemText : String :=
  (include_str "../../../../fixtures/conformance/ivc/cs.json").replace
    "(WID.3 decider export)" "(I1 test setup)"

open Midfall.Conformance

def commitments : Except String (Array Bytes) := do
  let v ← jParse keyText
  let fixed ← jHexArr v "fixed_commitments_compressed_hex"
  let sigma ← jHexArr v "permutation_commitments_compressed_hex"
  unless fixed.size == 27 && sigma.size == 18 do throw "unexpected test VK shape"
  return fixed ++ sigma

end Export



end Midfall.CheckedGenerator.Coverage.TwoLeaf
