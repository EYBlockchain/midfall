import Midfall.Compiler.Coverage.SyntaxTwoLeafGoodPoints
import Midfall.Compiler.Coverage.SyntaxTwoLeafSegments

/-! Exact wire and ABI bytes via checked point and scalar segments. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

namespace Good

open WidenedWitness
open Lean (toExpr)

local syntax "ivcPiece%" num num num : term
local elab_rules : term
  | `(ivcPiece% $s:num $k:num $n:num) => do
    let source := if s.getNat == 0 then proof else padded
    let part := source.extract k.getNat (k.getNat + n.getNat)
    return toExpr (part.data.toList.map UInt8.toNat)

private def m0 : List Message :=
  [.g1 point0,
   .g1 point1,
   .g1 point2,
   .g1 point3,
   .g1 point4,
   .g1 point5,
   .g1 point6,
   .g1 point7]

private def x0 : List UInt8 := (ivcPiece% 0 0 384 : List Nat).map Nat.toUInt8
private def y0 : List UInt8 := (ivcPiece% 1 0 1024 : List Nat).map Nat.toUInt8

private theorem block0 : Segment.Exact m0 x0 y0 := by
  unfold Segment.Exact
  decide +kernel

private def m1 : List Message :=
  [.g1 point8,
   .g1 point9,
   .g1 point10,
   .g1 point11,
   .g1 point12,
   .g1 point13,
   .g1 point14,
   .g1 point15]

private def x1 : List UInt8 := (ivcPiece% 0 384 384 : List Nat).map Nat.toUInt8
private def y1 : List UInt8 := (ivcPiece% 1 1024 1024 : List Nat).map Nat.toUInt8

private theorem block1 : Segment.Exact m1 x1 y1 := by
  unfold Segment.Exact
  decide +kernel

private def m2 : List Message :=
  [.g1 point16,
   .g1 point17,
   .g1 point18,
   .g1 point19,
   .g1 point20,
   .g1 point21,
   .g1 point22,
   .g1 point23]

private def x2 : List UInt8 := (ivcPiece% 0 768 384 : List Nat).map Nat.toUInt8
private def y2 : List UInt8 := (ivcPiece% 1 2048 1024 : List Nat).map Nat.toUInt8

private theorem block2 : Segment.Exact m2 x2 y2 := by
  unfold Segment.Exact
  decide +kernel

private def m3 : List Message :=
  [.g1 point24,
   .g1 point25,
   .g1 point26,
   .g1 point27,
   .g1 point28,
   .g1 point29,
   .g1 point30,
   .g1 point31]

private def x3 : List UInt8 := (ivcPiece% 0 1152 384 : List Nat).map Nat.toUInt8
private def y3 : List UInt8 := (ivcPiece% 1 3072 1024 : List Nat).map Nat.toUInt8

private theorem block3 : Segment.Exact m3 x3 y3 := by
  unfold Segment.Exact
  decide +kernel

private def m4 : List Message :=
  [.fr 0x0,
   .fr 0x59d7d09049ad24425b7852ad69b0df523676afae17e15458c9b32891dc4d999f,
   .fr 0x6a3f0c85fd568fbc2e8547357d68a5131e98b3122a9bb275e7a7eed21885f296,
   .fr 0x5eb4dd27fab0ab6bced998725f0561d9b6afa310b748133971d825743399ba05,
   .fr 0x1ec2af1fbe72512538c0548bb70f7410ab8c3d93d81c8ad520034815532d628,
   .fr 0x1377f8e23055be4f7054f2d878d338b51bfcc5d26aa696fced9d4e8d19198166,
   .fr 0x23f0bdc1f6c7f2e82ff4ce436775359015d4a7f19fe423113e990af2c2831e67,
   .fr 0x512cac7ddf43c29f9d13968e4b76f6b09c06359fb9dbc2e39bb40c361ea2ece2,
   .fr 0x651d2cb1a9900be51b965b6803576b53b51d1bf6b46f75229da440a049a5834f,
   .fr 0x4e8d0bac27a4ddc3c08a18e40d0e720c36caef153f48df384ad0cd4984ded8c8,
   .fr 0x5005a8c601c9ab2a44efa8b8e81a9c460355c8206bd8ba85e9f99c096d14279a,
   .fr 0x12b63a93ec4b7342ae61519d582927368cadaaa52dcb07443c0b5061743d503d,
   .fr 0x1b36495719e725e6093feb9e1e9c76d99e67077030725ece18ed09cae7a14cd1,
   .fr 0x67ba0b09e22f54f656634b613b930c412e4feb46301f8450c59e5c1e50278ed1,
   .fr 0xd35ba31a44d50f03b5a67964f4a12cf0b5ff346364a5fe3dd746396876ae023,
   .fr 0x33f696c527786e11bf005d2f62b140fdd19f52925f08724917ecb5538a4a058f,
   .fr 0xa3b885fd2c01f7924fa788051c4097905c770f642b80ceb45d58cffb9e202aa,
   .fr 0x27cd797668fc304b2fd2a9dc58f610d0f4fac27ca34341e17039ded1a7052a4,
   .fr 0x6cb9109cf0e29b573c5f675fd88960172e3a213ec63b1a6ffd015d343b1ae830,
   .fr 0x6c76aa1b3d9e9ccf1eb1753e1dda888a127fa4a7e3f6fd8e3e60989818dcb6b6,
   .fr 0x16fb289da69b763858c4e5313004ee18ff5d9ca90f58e6b648bfcf804b9e05d0,
   .fr 0x379e28fb4c1978e5d0b7370d825782fb96e28c1c761dac5407e5420ceae5f973,
   .fr 0x6ac12d6371b743d8e4993d12e4cb752b06ee68581ccc81713c6ce2b2752c3a5,
   .fr 0x962153494d2c6ddaf0e883ebc0373bd80a26ef3915c17d289932c94d8249f55]

private def x4 : List UInt8 := (ivcPiece% 0 1536 768 : List Nat).map Nat.toUInt8
private def y4 : List UInt8 := (ivcPiece% 1 4096 768 : List Nat).map Nat.toUInt8

private theorem block4 : Segment.Exact m4 x4 y4 := by
  unfold Segment.Exact
  decide +kernel

private def m5 : List Message :=
  [.fr 0x2d8ce65b319c8b80da17d2e7dd24f4df95e4fb0d42bcea7b2c522d67e068bf5c,
   .fr 0x3e31035c501180ac7180ad0ea881c91a0d5bcb5158a204510e1f9aa2126f084b,
   .fr 0x4723f0a4b375bd110d69ec6f8fda6a8404952b97e22de2e303f2f55635ed5444,
   .fr 0x1b3cbd2f6b0c712b1a83b541c5841249872f37b7fc53974307b3dc8717ab5c95,
   .fr 0x5a5a483c79cd595494379b4dc0a725d10bbe52b8f757413e31d4d761d60887c3,
   .fr 0x66f30f7de7d554f496b084d6fe343266dc83fd942f7bfcd64e3f607dde9521af,
   .fr 0x380025ce56203f0353cd520ef61df5880039f3f2260d9a9c8ab296855d3e3ffe,
   .fr 0x55125f15b3eaf892b9daae3d10ef0ef4550d164cfc0be47a2debd5f4eaada018,
   .fr 0x3bf37cedb704a7a0f506687e758e2c0f479227aca898212ffe8f9d100980c1bc,
   .fr 0x1f3a949e43b3b52925950708430bc4573a2c0d16d44d2e289f46e4e8dc51c91e,
   .fr 0x131dfe55ee41ee4c01d626e9d3598483edb8e9fcab628c5765d8f50b6f623e32,
   .fr 0x4c078dd8bd7897655a236877ff85801a7e7cdfe019422b9e2d75dfe6c09fce57,
   .fr 0x737664e54170ba42cd050de00cba3187879ed3d9f8e3472d742d384c6059e31e,
   .fr 0x6e24cb622d536dba008d466b416f5a310a98b604eea559c2f4339559d727892a,
   .fr 0x573ab7021b54e0baeccae3bbeb0c16f18c799d1a28c9140e882f7c9f555f0f24,
   .fr 0x53f86582a112ab7691517c80d9e464ac6fe1e7ec48e8f50aaf6bb90906cf0fde,
   .fr 0x27df276e3e23b261fa567ebdf83a5866dd360334b78fa38c82ed4ba7be92555c,
   .fr 0x21198db6e05be8989ada5cfcc474dc838cdadb72f225fa88126d3babfd11a597,
   .fr 0x4c8918281233d9c08ea35b004fd076128de9a5b437860b84ace28139183b175,
   .fr 0x63d715879bf2a52912cfa6d80bb1dec491ead6111cd0e9f1b60ca497e4414374,
   .fr 0x34323a2276071560569a142dd184d1b9a54d632238dd9709100c88d410420285,
   .fr 0xb172b5b6924fef15fc74abac49dd9b38f9acb989be6183099a9a7a1f6a4743b,
   .fr 0xb1503b3455c8ba9c90cb96e3ab0e7e659399fbd3289ec3f270035b3c59ea8cb,
   .fr 0x2a4777b15ede502ab544b4ffc92bb766c15d0f9e6e75ef2b34c8f14bde686db2]

private def x5 : List UInt8 := (ivcPiece% 0 2304 768 : List Nat).map Nat.toUInt8
private def y5 : List UInt8 := (ivcPiece% 1 4864 768 : List Nat).map Nat.toUInt8

private theorem block5 : Segment.Exact m5 x5 y5 := by
  unfold Segment.Exact
  decide +kernel

private def m6 : List Message :=
  [.fr 0x654a76b5bfd978f6ccdb2db3964b8fa4194cef45023e57a13531c52acc26445c,
   .fr 0x4fc6014692cb9c8505d80fa899d24a8997660778cd86895363e4796e1c416c2c,
   .fr 0x6440ad1f91b4596892da8baa116bdb68ae13596f980aef227c28cbdd8854b768,
   .fr 0xe0ac09beba4ea1e33588996150341322b13c9b660e38fb6364819a5d5587d8,
   .fr 0x2fd572e8f1042bed52642720076bf7a1c5648770ef0156f3dbbd03ef5e166de7,
   .fr 0x12e21ecce5d9ac23aeeed3677ff069bbb353ce32d13db299c4e0668d09d1bb0c,
   .fr 0x51da9f6372ea16c2e64b8f153efcf9e90a959b58fb944f8a4df73deaaf226758,
   .fr 0x67a70c97175ea6667edf7f1c4736c74e0040ab30f527420abf3389f3af108fda,
   .fr 0x2b7c205ec07cc7ffca3bed18409ffae2c33b18b700a2e70b3474bd0da040ce,
   .fr 0x36aa34817214327c587931f01c119c934f841872c4781ecbc3dda9855fdff8e0,
   .fr 0x4cacb8e7f97d0ffe950b30bf57d4d84faea142abaf59383befa6cbdb762c41bf,
   .fr 0x28d3bdb6f196740657fbba5de9d69ddf808f632e2a6bbf976cf74629c75cdf17,
   .fr 0x5da4fc51d9eb16278d83614207e7a18ff1d8d1e91f24c5f1f3e2c25891f94b79,
   .fr 0x53fdc85cdca8eded27cbb45d6bef42f54a4c829456653f3339d5e6f19e9c6dd,
   .fr 0x371c11a8ec40cd5f9839529ea3ab7898d28e2b98ee6a71350cb695e184980c9b,
   .fr 0x5277c37425cfd5280a2ceb2c6028d1b1eaaa3351efeab3a8aeea77dbe6a3f6cc,
   .fr 0xca8207bca68d043497972eb1cc67f3029b885fc196887ed6ca14fdbb99eacf7,
   .fr 0x65b3f0694d248c343dd8a0ca629fa57a88dde9719991d48f81a2b71c0cf0e0f7,
   .fr 0x594fd65a0ca70bdc9d360aaa2b046290905a9af242b0264bc51541e5811669c4,
   .fr 0x70715b5704f236d9b60216f8e258ed1256869f9dbd2d24c492f5ae16a805784c,
   .fr 0x571332a3ca108fc9ebfce3ca7af4b42f4e610837a85a5c0600dd4ac9beaa2da5,
   .fr 0x2269b3856f33f9498a7075c931bdce657e1745bae90eed1070ef7b59eea80bcc,
   .fr 0x55f453be157b02bbec6ef46fc0866a03e888e3033c25fca4a98956247b6e1c1c,
   .fr 0x5eb6fed30a3c1a992bd3af019986fec0129942b9b2768077ab0e1caeae1b371b]

private def x6 : List UInt8 := (ivcPiece% 0 3072 768 : List Nat).map Nat.toUInt8
private def y6 : List UInt8 := (ivcPiece% 1 5632 768 : List Nat).map Nat.toUInt8

private theorem block6 : Segment.Exact m6 x6 y6 := by
  unfold Segment.Exact
  decide +kernel

private def m7 : List Message :=
  [.fr 0x4d0fd558e4351c5f4a698157e75a288566937c337607a030a6bb4b45062c6fbd,
   .fr 0x7254e4c809868e2fb56e45da0dea0436d10d4fe5fea385cc9cac1ef0f1ce1103,
   .fr 0x1e100016206131feb5563a10a9514d5482ad60d3227aa0320a26edd1029ad8b9,
   .fr 0x505f05364da0b9dfa559f0b338eac264b6081667dd2b250863ccc36de2d1568b,
   .fr 0x5b14ecf1b697c4bfa55830a09f76c9a572a1968e2fd68fd41b4218b06bea0527,
   .fr 0x3a1800360be8747162cb317bc32d2eda8618e1ff7854bb744a38bf6a8b463058,
   .fr 0x5510d62a0d2e7bf142a743f97b0c558d917bf68d2bf9bad61e5ce41eda80d321,
   .fr 0x1737cdef9cd662559c0c15013c6c1563ed422be16b8890d56ca6f9113f03b78b,
   .fr 0x7e80fc9280e1cd3fe7c95a92b63fd944ac7d31424998120c464bce9399b8143,
   .fr 0x6f194d138b92835bdf5d658fae84ac8044575a09da7b64c9b4ba7cfd7f7fa1ab,
   .fr 0x72157242da6a1a9852f82563d3ddc4f99bd13446bcd10fe37c495246c10e6afd,
   .fr 0x531f09827401c4a44b94927e9d9f1ce330887865d194a9a116b2c2dd95cd3ed2,
   .fr 0x2685e5bd829a46b63021c010cd4bb84f79d34b803a97312c7e22e8179337f038,
   .fr 0x4b1580596ecb67dad9f1a20717fd75e6c00a4b0747b2d07f7773cb750342d646,
   .fr 0x5611427d4d401b3772da7fd5f109fc5d95eacc0c4a17a78ead97e490ce71e8f6,
   .fr 0x5693a422840d7f65240aeea6a5cd6af3061550a2e554e668fe6f8ac4778dc0b,
   .fr 0x195fc06ae440edb0372080730f8ca2300f538687d2cccab705b70f01feacb554,
   .fr 0x1fb3594e108ad36fd0508ae3cc666835ca22d47d86064b753f56a684f3882cc,
   .fr 0x6f19e3ce9edf820c18a46c2dee02c60477e8a0ad43b347bd0295e6dfb3ebee,
   .fr 0x4977e4a2235c39d1af5b28a9ed6f25f285ff54dfc9fec78802ac80cd0909beba,
   .fr 0x435101af5f150bfb378772b5c7d8e7f80319839dfacba9730066a119f5f8715b,
   .fr 0x400b669b7a0b591f6b73d933e91ed89be844539039e7d616075f6627621f1b68,
   .fr 0x24404c5bea6437eb0dc0c8ab8c0ae260e29e9f8ff8ef78d4c69556cfec09068c,
   .fr 0x1ec945151b284744ca1f9693dca4662dc0c5b3390fd7436dc1e04c6ba726867f]

private def x7 : List UInt8 := (ivcPiece% 0 3840 768 : List Nat).map Nat.toUInt8
private def y7 : List UInt8 := (ivcPiece% 1 6400 768 : List Nat).map Nat.toUInt8

private theorem block7 : Segment.Exact m7 x7 y7 := by
  unfold Segment.Exact
  decide +kernel

private def m8 : List Message :=
  [.fr 0x4528cbfb01e1e5ea2d1faf0337b1b88d018d9d4ccf98aafc8c85518cada22b2c,
   .fr 0x4bc88332c1802f85833f5d00004f409c32568764dfad5076e6aaf4f5177908c6,
   .fr 0x3105fc24fb8381320d3109a889e6c267daaca2f211c426cd802373ea1e002750,
   .fr 0x301a40f72c78d0be6ca533e7b9adc32083698d41b6d16d49fef0f6cfe66aaa8f,
   .fr 0x558d54016f3532cffc991e32e2b2aec537e9b3b40042157f196ab62d57f7b182,
   .fr 0x3ca0d8363d87f8125036933bb9807c75e3cbac60cff8ff1220f04c8105566156]

private def x8 : List UInt8 := (ivcPiece% 0 4608 192 : List Nat).map Nat.toUInt8
private def y8 : List UInt8 := (ivcPiece% 1 7168 192 : List Nat).map Nat.toUInt8

private theorem block8 : Segment.Exact m8 x8 y8 := by
  unfold Segment.Exact
  decide +kernel

private def m9 : List Message :=
  [.g1 point32,
   .fr 0x1a70848d48f6ab5268b67d8da4a1fdbf619a0189a738724b299d6a6631b5796e,
   .fr 0x73222ba32ffb0940ca7f1519306b3de12efdbe55d3d02905887107dd1f4dbce3,
   .fr 0x1ba0db59311d45fec71fdb398211e13d28489a1d85edd6efcfb4f7e6d3315b3f,
   .fr 0xa040d79f9a56f73c18966cbd89b18cc8b499a06c0a36be300560678a61b6181,
   .fr 0x5663e49af54ad4d6c9635d57692d909d9258bdfaefbea8639787ab49ebdf5a3f,
   .g1 point33]

private def x9 : List UInt8 := (ivcPiece% 0 4800 256 : List Nat).map Nat.toUInt8
private def y9 : List UInt8 := (ivcPiece% 1 7360 416 : List Nat).map Nat.toUInt8

private theorem block9 : Segment.Exact m9 x9 y9 := by
  unfold Segment.Exact
  decide +kernel

def messages : List Message :=
  m0 ++ m1 ++ m2 ++ m3 ++ m4 ++ m5 ++ m6 ++ m7 ++ m8 ++ m9

private def serial : List UInt8 :=
  x0 ++ x1 ++ x2 ++ x3 ++ x4 ++ x5 ++ x6 ++ x7 ++ x8 ++ x9

private def contract : List UInt8 :=
  y0 ++ y1 ++ y2 ++ y3 ++ y4 ++ y5 ++ y6 ++ y7 ++ y8 ++ y9

private theorem exactSegments : Segment.Exact messages serial contract :=
  (((((((((block0.join block1).join block2).join block3).join block4).join block5).join block6).join block7).join block8).join block9)

private theorem serialProof : proof.data.toList = serial := by decide +kernel
private theorem contractProof : padded.data.toList = contract := by decide +kernel

theorem shape : messages.map Msg.slot = slots 32 102 5 := by rfl

theorem packet : Wire proof instances calldata messages 32 102 5 :=
  exactSegments.packet shape serialProof contractProof widths.2.2.1 exportedCall

end Good

#assert_axioms Good.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Good.packet [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
