import Midfall.Compiler.Coverage.Vm.TwoLeafExport

/-! Independently exported size-2¹⁹ leaf key and exact shared circuit for the public two-leaf setup. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf.Leaf

open Midfall

open Midfall.Conformance

/-- File `leaf_vk.json`, SHA-256 `467249d7d9a31cd312abd238cc490adb9c56a15a8c7a1a40b67a5f50d8f2b3fe`. -/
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
  "extended_k": 21,
  "fixed_commitments_compressed_hex": [
    "a735624ff0a8e39c7af596a0e8e47196e0d0e141008b7725496ae8bf1a7607d476b7a2e899ea95cfaf17df84cb98bae9",
    "9523485334e813e4ec264a28bc2ea3b49153189ea9b1b99f62a92d5ee67d4975f47caaf3f8cf39e436a86c90a3ea88b1",
    "83d2bbf011e8d00018c2f8262f14b1d4211ae67c25926e8be24eff85fc5cf4968d8f7757556654d89f2097c7cf5cf30f",
    "8bd7f786f5ff40ab354227620f894b404128dbabb421e9ad18c28f05b92f535a1ac76fca5b7b68a3571caea9924c6d2b",
    "8899d4dae812ea02757b5d633d3c83b53d4581006bc241f8306827509a1dd0801aec32af32bea094a9468ff9d7038769",
    "b438b80d68e137a9858874402c3f2e35bd0930dbf4c0f25f7bb4f3e629c0e13170deafb097de15b5a21a03c08fcd0d02",
    "90c3f047d897c433d7fa6d9c1ca4d4c9e50b35dad905aab777921d909590201ac4cc038cbfa97e6f95501a0605812035",
    "ae32703971f3ecef8a34550241b515bf41f832a58ff431b64bb06644598077cfb4226ae6d5617fb48ed9e279ee657137",
    "a242bd1c9179d95122b9a886769eb73ecc7822c69b8f8571fde09d9d052db03ef96df3f574135f3b77409bbdf08f5501",
    "a7f95bd574f27ab5e6006f1344a19858e9c3831da64e6c0cb56c42675238505207d14ffe7d45a69df1b3258eea648d97",
    "a0700bf2f179ca723ff9ccbdf53d434ca8d65de79041aa5037c7068cd92d96d9dacd327d33847d1afc3c65dce0d40ff5",
    "a40b0b5fcc86728532d88a0928da5076fb666f8ab76651b92671dcd520672de582ecd8fc2de12a73199bb00726082c94",
    "a179a1a5509e6a32b9dd8f22dcfc8d9223fc544330166a24d05a49045889e34e7ba81177202b9d340ce5fc5655fca4aa",
    "a3f0409ff93298558a131dd8c0787ace19cfef479dfcc4021a7690b599cb907cf045be1733a25593bf0b6a880aeb43bf",
    "8c54220def35095cbeabe9b551ca6d53345aa5c13ef7315500a757f99af6539ad8aea6b6523c3c139962f2bba4dc60ff",
    "c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000",
    "ab5ec5ee2e621bfe276f929162fa0cb777ad148cb1af1157c179ede0f4c66d962d5156d21a60dc94bedf905743c450b2",
    "b4b484af959fe199e94a8e4e2b9244ffc3da0c326a56940224371d2e86357f8f185d60762a0aa1c926177c2097b271b1",
    "a68f2c189c5ca96b465255e1f7cd762d940e6dc7f647fc89001470dcfe65abcad99f242593e659d864e89881d34c71ce",
    "81b3fb7eb2c3b6031087b5d4596e5107d01b9d25f5f6396f97d1859a6e49ea7723c99222ff3d882c62088ba22798c075",
    "a4b02667c5c2724a3624cb1d4ae0d540bf7d825cb845a832e6b44def85523b3932e58b86666bdff98b97e85aef640302",
    "a4008f3256d3c6a4d02366eba38e0405c2b87071610c278b6608104ccbee3aaf4ce369c39ac19bb987dbc0ecf44afb0e",
    "a46ef6283f8545dceb366e983cbd26b3d3a332c9a00470260437297a3b7034b90932d619025d169cff8b0316c47dc9c6",
    "819e3ef0b031bb6d4ab1c8919eec6e52424aa52ab0c536d6b6bca6bdfcbc270ab636af212a33109c939d9d3817069d6a",
    "a40dc823e66e17b218fc5e98d237cc6bc30efc7981745d6f0227b9aae8139269c589b1dba66fe19b880f172412862b58",
    "98744a0f8f37b61e38a7d13c34ecfecbcc9fe12ca30c9accfb107703f80f526c62203bc5a69d404f1afa6ad7e8d8a9f1",
    "8394389c0bc0580795c53b04c9a94f0ef8f9161f97586114484432649488e432e706ac0ca1409baa6df4926ee62373dd"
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
  "k": 19,
  "n": 524288,
  "nb_public_inputs": 61,
  "num_advice_columns": 15,
  "num_challenges": 0,
  "num_committed_instances": 1,
  "num_fixed_columns": 27,
  "num_instance_columns": 2,
  "num_lookups": 2,
  "num_trashcans": 1,
  "omega_be_hex": "520e587a724a6955df625e80d0adef90ad8e16e84419c750194e8c62ecb38d9d",
  "omega_inv_be_hex": "059d12338029659fa0e839716ec64c880d93401ca14e79b499196be30704893a",
  "permutation_commitments_compressed_hex": [
    "86bb1923548172cc65a7256013310cde0e3fe46821921afd7661f494d45851a88c791eb712ad965254283023df177edd",
    "948a46fabcff9c4835381ba8387bc2179e4881f51a663bbae6577950ed42b23966a506418552f38972da8a5607bd47c5",
    "a93883c2d45b6458bc17ff1eb2be2d545bdc2514148e3b2f88fd9e546130b11f3066e2c97b12797fe47e7185bfb7a534",
    "ae06601e13d976b4779e75d6e824d0f995fd10d4084cfdab0fa21a018e37d54da126fa22d3f2aa9ab3043c25777f60a2",
    "b70013143f49c5dbc424ed37b3dd6580d9b7e1af356d9ac0d15d580e6a9b1dfa6baf3d2f543944e84f6858729f655fe0",
    "82411be14673742690b32dafb7c1af0b8b3021a46493ce1baca3f401213209ebda86ddadc25e883bf724eb77b03c0593",
    "9952ed4f6125c3695821cfba6c82731e6c8f30110d6b3d2f7abad1cb0816dcc6130c71e589c3434ce56705ee00706d83",
    "81d34b5c7516a00f0f2a7458abb5ca4b9dfcd9333dc10f4345c0d661afe177782ef7f895b0559a72ae739748975f494c",
    "8e61d026c8515aad0af1a82239fc7d4f303decf0c62b7700fc56e5551f2be199f865ab23035e4162d234f166a668f228",
    "b111f1eed11867d3a76546e96bb28776941de4a3bac79ccb71a42f9ce996f6f71d966635a30c5c4864ef18e555c801c2",
    "b3386af3c1fa01b4af75a67faa0c5d5583b0014fee7530c9d047d5dc77c4832236150ee2f28be641e0f086a78e24c3d1",
    "b04b17bc74586a2d87678391afdcb733ef0fa534892c71648048a82c0f0bed9d5755a2b66c212f49011f4a0b710fddf3",
    "abcdd5cca05e0f955b03f64efa1de56c90d06c3396f84bda11be14bcec8e603d7d33a5c5dfddae7d415bdd050a466bca",
    "8e7cf1ec3e892d4f82da76022a77fabc4990326c5b37bbf6763133ddc2e3796af11f605a98e087ad3679ed75ed7583b5",
    "b6d937f19aa04403f924b3794418def33f8ae011b06b36eb5fb7f27cbd0ba365dcdd12a886894a9e17c6ab1d19e50973",
    "876f47746dd806bfee405c6b5a1a47e1a22dfd73b2bf10b3f94af6a0993dad515fb05bc5c80aa0bf0fe9d67897c8c208",
    "b768c60e8245862f87b32d25400e94e6e3812913095d9599d68c30d20cdfabd0daca41ac5fb751b3a38d467ab23a6067",
    "aaed5c4bbb48646b1a3b0c087318653e3315c52b730ab4c4844c11f6139b8169e07135c255f42dc0d7a4ba06f2f4cde5"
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
  "transcript_repr_be_hex": "2ee3e4d1a910e08e6a52451578f5b57ec81442a91306ec5a39f3e54e7e853a5a",
  "truncated_challenges": true
}"###

/-- File `leaf_cs.json`, SHA-256 `2363dbfc4194ebba0232203f8c6f4877cf221e8239f959bbce58482a0f889e0c`.
The serialized circuit differs only in the source field. -/
def systemText : String := Export.systemText.replace
    "proofs/solidity-verifier/tests/ivc_keccak_solidity.rs (I1 test setup)"
    "IVC test setup, k19"

def commitments : Except String (Array Bytes) := do
  let v ← jParse keyText
  let fixed ← jHexArr v "fixed_commitments_compressed_hex"
  let sigma ← jHexArr v "permutation_commitments_compressed_hex"
  unless fixed.size == 27 && sigma.size == 18 do throw "unexpected leaf key shape"
  return fixed ++ sigma



end Midfall.CheckedGenerator.Coverage.TwoLeaf.Leaf
