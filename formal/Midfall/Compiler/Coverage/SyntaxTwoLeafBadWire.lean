import Midfall.Compiler.Coverage.SyntaxTwoLeafBadPoints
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

namespace Bad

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
   .fr 0x2aeedf333fca3cd3d1b5dfe4b8f3fb394cc88e097ddea8e58eda21a7b805ed73,
   .fr 0x4a010e07c35b0727f361f92030be96a0397743c3bd0be1c4aec0b2fb9e468269,
   .fr 0x3505e54dd4137f23bd3ca785358286ba96a81f9813ad385dd7cabb3b4c15725e,
   .fr 0x4210806b54d3315ddb58de17ab0a08251f8f88a6e2ddc630a9c586ea16780802,
   .fr 0x3fd0f996d05d10554b8329eae7a7267f7e963e7763b6074a3bf2f2007f7c6a26,
   .fr 0x6680966ff6ddcf9ec735caf217e069d648bbdeb1ac12390040453cbeef7fead0,
   .fr 0x4fd7c3e6f43587b52510297e2e418d678b48eb3aeecf0bc881f68d2ec9a98a0b,
   .fr 0x284f40fff453649d5d0ce8cfa54e34077644c88526b7b8ac58acd4521219de68,
   .fr 0x656086eb634f60a47cf2c2907d2a7cf16af6cbaffb1eef2557bc72c8c85f906a,
   .fr 0x268c60df896f51f3ebd9fe10501692b8c236624d8d165d8b7dd0dc063fdd3a47,
   .fr 0x5f6237e9442906a282bd707957f0b7f9ddae0800e1e5711edcaa809542870ac1,
   .fr 0xbf70edd5a2034cfbcbde1c58f664bc261deed66d4bd0249b996cca803d516ba,
   .fr 0x7241141b110bb5d17d3add0e98ddc9e3323c4fda33c61f7630150f7dbbb0d07b,
   .fr 0x37066c00dc19d004f256f4b764f8845a193b80263b25a2456efb8e6dfddaaa27,
   .fr 0x69dfe0e8822cbd02e8a15b0e02cf20100c05f62542f283c00265b01d7d207104,
   .fr 0x70806fbe1ee635fb70a4a97db2037ebd0508349f885a6871f5d6b9824dbff9ba,
   .fr 0x4378d6b522488b45714bdb489276153ad97c8bbdf813d0c5c37088e227926016,
   .fr 0x2a3158cb229897914af8d0bc6e7d0110543ead490bf892eb8741d53fc118461,
   .fr 0x645aec0681b8c601b049d4d2d0d85cb99b4982e6cfd3305d922c5fa05e88285f,
   .fr 0x705da098cf9867e5f41655d92c6cde528aecb7f5ef5d40c27b9400604c126560,
   .fr 0x417e7030082d59cf752baaada8f7702b4a85b16ef8175df8349709fcc3c98b89,
   .fr 0x3fb89c836679d9bdaa1f4dd07c77def72180b6ee5dd9f1cb838d5ba260c1c0a2,
   .fr 0x408060b394a0447486dfaa08f6a0fed8bf0790f5e05003f6c65f92032ccf4c5a]

private def x4 : List UInt8 := (ivcPiece% 0 1536 768 : List Nat).map Nat.toUInt8
private def y4 : List UInt8 := (ivcPiece% 1 4096 768 : List Nat).map Nat.toUInt8

private theorem block4 : Segment.Exact m4 x4 y4 := by
  unfold Segment.Exact
  decide +kernel

private def m5 : List Message :=
  [.fr 0x2e268df7338a43bce699a88d1356997beb0d36ea5505c0162c9b79bf5d492691,
   .fr 0x2703a731907e184a9dd711cc3a72a62e0edc9d3e780e68107d9cbb7654807648,
   .fr 0x57090ccd5cc1a54debbb01b9f669a893b48a2976914a6245368d6acc278cf5fb,
   .fr 0x508824f7150e961cd1dcfc33df1fec2c17d6d5cfb8ab8b4a34d787cbdb850058,
   .fr 0x1dc426cdbac598dbc9bd8e10fed468b24c365e321a37a65d021c1136988eceb5,
   .fr 0x2f97b6476f4a940cda1d487255e3015e6bf311332488ba5c4493205abd40081e,
   .fr 0x37ef0905c1d796b769dd4a4d6045fcac472abebaab5ac2e3d89cd40102af0ea5,
   .fr 0x4094af26a6a9eddcff6fc93fef1b55ff9e3e84e5c3395e17dbdacbe7ffefeb95,
   .fr 0x4a35b0cbeb7bc792a12fd9367cd4b3e041d818e719d651d320a6ca09e81c2b07,
   .fr 0x472a1c33c0da6967964d8809a29372028e3170f814bee302ec56852bb435bcd8,
   .fr 0x6beb9984284f64e19b52c1fc9d8059f86e4b6e55c92e8184dab1971f21a167db,
   .fr 0x3bf6f115f9ed0678058d598c46d225af55d1d592061f0bf5f41baa2377c516cf,
   .fr 0x1da093f59f1af4c2ef28de1f610ba14bfb52eaf2d7ae620bf1c8623f73548175,
   .fr 0xda1d5904777d7515ef6a064152e5ddc1a4273e93b9dfe1952d3ffe1f47b4a82,
   .fr 0x51bc0131411426e67ec7facde9d47f167889426c8ec53f9a819d31f031a4fb74,
   .fr 0x182f30a1d4b0e830f34eb8f1d39c01f725dc5651d36f895e7d434d031fd160f0,
   .fr 0x678e0d875a1e1d662b5a76322183e18bf9cb30f14f7d592e2886973b3ad69768,
   .fr 0x1b0d9657e742189456271ae0552d776f1ab57cc9ae7dced4f511a564ca1e6aae,
   .fr 0x49db3f10bbc6d554481979185f04ebfd7c080ea6264ddafc7fd84f8f2d9fd17a,
   .fr 0x22e423b8e680823a9372e391f159f0d7691a0d51a9fab7410694d54924031911,
   .fr 0x2b65e83d725a3684429f1da34bbe9fb56bf654d04b4e82ce0b361d1c4afc21e7,
   .fr 0x2b58cc6823a1874b77f90ef515d07e746473a720906328186ced1bb46a51fcc6,
   .fr 0x5f219db2949675c4cbd36d2168c4986f2bb73adcb0fc21540e2698a095184e34,
   .fr 0x14db869af268177af0f1aebe6db1de10509f5884017202f428c30837a5d67e7d]

private def x5 : List UInt8 := (ivcPiece% 0 2304 768 : List Nat).map Nat.toUInt8
private def y5 : List UInt8 := (ivcPiece% 1 4864 768 : List Nat).map Nat.toUInt8

private theorem block5 : Segment.Exact m5 x5 y5 := by
  unfold Segment.Exact
  decide +kernel

private def m6 : List Message :=
  [.fr 0x5e0178dda774daf3786895590d8d54dc5c6ab92543fd18c0d8b5956b8f4b4f46,
   .fr 0x524638ab99438394a34b44d9a55f0425456ad5cb234563f18393783e6007bcf1,
   .fr 0x4916294bb040474aec820d30e5e9442f94b83eaac158a45730b0957dba6914c7,
   .fr 0x2cc561ea61ed369e18941ab587dfab94b2efe622418c433e87b604853960df15,
   .fr 0x5d43722f5489836180057b5c511f43fffa404a48ad9082bab8b2e3b33d471a63,
   .fr 0x73a90f7425983bded14c71509cb1f2735b4fb770748353d1b51f207790724fd4,
   .fr 0x5d956141b8265847f0e2ba2d2e61e19975e71a31148ba8722f22fe7aaa019c79,
   .fr 0xf084ab744e3593fc61473bcb6d86b24a3ac20c163ca3410b35ddd818a347b60,
   .fr 0x487d08e61aaf679515712af269c556ad45cddd1258457558c3c9b9a4e0e9406c,
   .fr 0x34abfffd95461f2fd2fa3c7e207e2a50825960432102ccd93c78020de979e7b6,
   .fr 0x5ebacdc407f4c790e8935ce3a9d4f328a1ba35e627d71b12a649b1994f3daf1,
   .fr 0x6157f98d1ad9e6a48d23c42b4acc2a53d9040515079efe54143905cf015e7c3b,
   .fr 0x53f248d69b074b2f3b2479b56d73a7bd2058f23ae91a05782946275dcf2b11dc,
   .fr 0x6a9769b9586986f5da096e74ab889ebaa2ce962d2bf406156954ad40d8dede49,
   .fr 0x3895c891eeefca5890e57ebedae6d2e34714d2817cd3224234726423636c4ac3,
   .fr 0x497dfba800abf102c07b02d3b57b30bd3985f421c0f8a0b4f86fc3784ea134ff,
   .fr 0x1d96db72f7c0048f7068e2c7a63235cd6c5035afa935f971e4d86c259afa8dec,
   .fr 0x321782e7ae20280b4d1ddcf4d4d3b8a59b88f09b4cabf117457b921d8a85b093,
   .fr 0x29afad93382a3a9ce9365695125e41872256b6fb9d192f200d4ac4adceed1b3a,
   .fr 0x228a126c7153194c27f2efaa1391fda2b90601489a9bcc9b01154123adf5ec11,
   .fr 0x37169f4a40c183c22d5bc69202b6299c41db90c01a4734c288a58920a3b68fc9,
   .fr 0x5c4a8f95c354a88a6b614daeb367c28a9a1f0b3a53e9f1bce0cbc5db42be04b9,
   .fr 0x45542bc8e21b39a702d86fc6fa6c3308d568272fa98676d15213a80f1ec9a3d5,
   .fr 0x34a56833ebd13b88fa030aead0b132f4ac096d298b620538aae8a26e9ebf8329]

private def x6 : List UInt8 := (ivcPiece% 0 3072 768 : List Nat).map Nat.toUInt8
private def y6 : List UInt8 := (ivcPiece% 1 5632 768 : List Nat).map Nat.toUInt8

private theorem block6 : Segment.Exact m6 x6 y6 := by
  unfold Segment.Exact
  decide +kernel

private def m7 : List Message :=
  [.fr 0x5bba8ed30af38ed703bf1ebff082d268536a9fc36c9715f1e654147d822336bb,
   .fr 0x3c0d3decdc0aae6bd5035af2589cafacb84cf0a257af040d0de6d8b0d7a30e89,
   .fr 0x23ead54eaf319078489262fdf784ea915581d6585ec9b81292077ef717ef8bfc,
   .fr 0x358276ea4ac8c9b7ba054916fa242a8612ffe52097f06fd6006e593f41bdbb4d,
   .fr 0x3a3c9849036f04495223edaa848d61c8f2d38f6620aa867bd9fabd2ce965e7fb,
   .fr 0x255f19cd077289e25c5c1e2a8d2c1bacf32a9e0f7c4b296f65f409fa2d73dbe5,
   .fr 0x678374e66a3dc9c083cad6f2ba3fff83a7111503eea0bd293e00c70b085b1bc7,
   .fr 0x442e220c85feb6f49bd67604fede66d256a924f9a1de1fd5091aaf1233a3ae1a,
   .fr 0x5f396ddaf0548e9956bef3bc9c887b71fa65a8002f6bf8f1c90a847794d5e250,
   .fr 0x32c5e7a1fcceac80b9ab235ac63ed1aaa22014b48620786453b8488285049e28,
   .fr 0x65866cc4f50d61294905334ffc70d62623813eccec485e59efad560eeefb2daa,
   .fr 0x2d482a5ae1d325d4af93085d1d1fe972990b1bf51648c15e932809a5a5ff3494,
   .fr 0x669a6007014ed9259d66073b6fe1a4f39353e86153280d3490f69ccaa7a45e4d,
   .fr 0x18eed03f4b8deead53dfe193f47542e98f7f577a25531a844db35bb12ce6dd0f,
   .fr 0x49b0e16f3b077c0eea9d1b674069c121991234fa4f747ad21ca68f98f9652e54,
   .fr 0x6b517fcbde75bf30c3e1917b3a1268c49485564af0a66a3ddc5ba43c05721a89,
   .fr 0x1212965c8d48c55621dd7d04d5fdcfa6ee317d0178ff1c6264dec48bfd6a1127,
   .fr 0x36b669efd665f972bb7ce4255c66823e64dd7e3761c9a9eea4ffa2f328b2e8ee,
   .fr 0xe185b3f98261ff511a3eed53bc57028e236624a9e8e763cbd807ba9374be1d8,
   .fr 0x5cb4e1005605f48a7799368fd5afe8ef31915055d37b52dae6fd83830d32e69d,
   .fr 0x70ccb8f4ce795ebd8cffaf338b9bf4fc16bb190603cd8b517857e1afad89649a,
   .fr 0x50ddd1ccda75cd18dfbb7b8e0d3efa8b43087838e17cea539d504c1ab94af035,
   .fr 0x2bc23a98a26d4351dc8a3d1f07e995bea6ed1fbdde130e2a9b8c582c1b82ac24,
   .fr 0x581f11af9f657d2121fdcd96a4816f13aff26888a099f38e918865e0a2de8985]

private def x7 : List UInt8 := (ivcPiece% 0 3840 768 : List Nat).map Nat.toUInt8
private def y7 : List UInt8 := (ivcPiece% 1 6400 768 : List Nat).map Nat.toUInt8

private theorem block7 : Segment.Exact m7 x7 y7 := by
  unfold Segment.Exact
  decide +kernel

private def m8 : List Message :=
  [.fr 0x4853242ddd43601a12ee1144a4f7fe2fbe36c25eaa23808a8b49f1e0c38ecdf5,
   .fr 0x2753f174fc73e0bad4727e0cac65c5aabf01e2bb74888993687073521bcdec35,
   .fr 0x51f81cf4ade63843053ed8eda7014ed469c16ae0144aea4ebd0f3a26e8f06940,
   .fr 0xf3b12d307a482d0066f8d35e7261d76b081ec156475ca0200646a94f8f07a2d,
   .fr 0x702fb42546b1cdefe2db281eb87d8bfa34eb68f3637c2cc0818af3c7a04f8e3d,
   .fr 0x370723f6280a307df2bc4a1347b4f1f0fb00cdaffed57e0a837cb088f44e7fa0]

private def x8 : List UInt8 := (ivcPiece% 0 4608 192 : List Nat).map Nat.toUInt8
private def y8 : List UInt8 := (ivcPiece% 1 7168 192 : List Nat).map Nat.toUInt8

private theorem block8 : Segment.Exact m8 x8 y8 := by
  unfold Segment.Exact
  decide +kernel

private def m9 : List Message :=
  [.g1 point32,
   .fr 0x5c4b8268e1ec370b52efdc26e52b69655761cc007f11931880bdcc7a64bdd562,
   .fr 0xb6b43bda05895968b6ab30111c0f3e46955cc70a4c572077b40ce11444b67a6,
   .fr 0x6f1ab30124c946505a062a48993aab3335cbe062373867029c625848665ffb00,
   .fr 0x21e19c77b6acf9d4b78f69dba57bbd24e15ccc09050f408fb87aa7ad8056d7cc,
   .fr 0x3c8b63ac5c68bec5d2a22811d2c6f7453a6c9fe6d36855011435ce0ae4388165,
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

end Bad

#assert_axioms Bad.shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms Bad.packet [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.TwoLeaf
