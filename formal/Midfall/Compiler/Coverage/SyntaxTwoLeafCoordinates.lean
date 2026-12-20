import Midfall.Compiler.Coverage.SyntaxTwoLeafLiteral

/-! Recorded point coordinates and challenge words, with true for good and false for bad-inner. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 49152

namespace Midfall.CheckedGenerator.Coverage.TwoLeaf

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

def outerLeft : Bool → Nat × Nat
  | true =>
    (0x52cea98a6592f189d67f53a4f03647b6a2b32974aecb07f17fb756fc97efbfb7ba9b4cb0ad3af23f4d6f7bc32108a98,
     0x2975b21dc6a103263662f1b5deafcc8c8707b529205fafdfe260294cb815f6b6cc754e97f4f61f6bec3ffb294199c8a)
  | false =>
    (0x1044d7810281994b23e72057517867c8624864e094a8d863c5e9b5dd3d3dd3fe2e45118b33f59fab74a584629df6d3c3,
     0xd104796c208545a2e9431e6b2e56230b551266a47f56ead17da08d26178ef9d603213721031ba7fb164ad3e33158a75)

def outerRight : Bool → Nat × Nat
  | true =>
    (0x16cb6959462b98aa674be60a008726e1a816d225724e43056cea08951df22eb7aa455371badd1250ba971a2da4e47dea,
     0xea6a0cfe2f1288b54ee957207fb1cea457bf4ab2231b57109952655c34e85bee77759275ccf3358c05dbe5283d2dac3)
  | false =>
    (0x1498795a06b1cb2695b1328e5b6c72fddae15c76c6fdbe07910eaab136948854c3d6461c776ee80667e5db8e67638279,
     0x68b7b235cbe16b58000edf1cffcab4fa10b89ef0fc0aa48a8c53df69656c9536982c46531c1aeb873d85566ac57637e)

def carriedLeft : Bool → Nat × Nat
  | true =>
    (0x119878b814c2a6d6ff1ec91b497e05c13284535c7bf03df574987bb185d008a1d1bf14bc0f94d2fb842f8e55b638e31a,
     0x80cd1091be841493d071724aaf4720488710a2696a0b6fec8d8d819efc670e3763c1ca408ca3938655a480d12be661a)
  | false =>
    (0x147ca50ff7ab36e0afb13907524acefdb8d5dd148b3dd9b78b259a06fd5b7e33670592884021a358fa2a63fce7914770,
     0x5e6c6808c9de27131130f162bb15f340759da422cdea21a1eb1dc3f1272ec0cc5f6f33ecee86c1b168a0a00389410a3)

def carriedRight : Bool → Nat × Nat
  | true =>
    (0x8c07155a26f33890218de52b04db8216f36eb15e213f566a7a60bf83b56236984676104139f3fd278d7d80500823fda,
     0xb986c81960f958cc741db7c52b3653f34d0f9a2412ae6cd371ff8c4ed256acbfd09aa84d7955a4356392bfee67c6965)
  | false =>
    (0xa5d8633efc3fd4d31dfc3f9210a2c14db78fcac9baa458e3b61dd4e670718b96406290d6f973fb6a016e5bc8e0ca0c9,
     0x13d7e2820713ade4c527b01fdf7910f6cc2c186ff7d288c0ee705ea5ca643d373643e942811d1fcb7ab59cb357438ce7)

def batchedLeft : Bool → Nat × Nat
  | true =>
    (0xa9700e511e01ae6c622e34454e98810c09901f538f3f7b5d03934fba181a96df9531618b83818ad432ad730213c64f6,
     0x185d850487c891c4da65d12c41efa5755fe466838c349321c54ddb783cbff3c3bab31ece1d50b6b42d454963ab742ecf)
  | false =>
    (0xebdd4f45f17574b461b082367c2a1856ef78bb82eeb1164423c0d32b96a9beeb9241501db3fc176bcb7d059a6c07270,
     0x1f8e30460459658c7aaf3f668c7290672a2bd690d4badc37ab192afeb567ef04ef45eef099f1fee5b9f91552be3f342)

def batchedRight : Bool → Nat × Nat
  | true =>
    (0x4671996782625354e7ae125b9b8dab2d0b86bb9670c7e696d4293fac018a60da8c76b57023e144b27de865f7c630aa2,
     0x1165211ba696d6ee7973f699bd07ba4eff08c08fbe8e76762f95cd7fe525194bf14b14a4d4cc01ea3b9c21965f6e96e9)
  | false =>
    (0x19a28974434901b58b45fb97ff6092b5ecfe881022711a515af2462ba8ab6b25bf9518125dd471560dfe933d9571d5c0,
     0x15f40b216732c0e22cffcb89e4746a3bf0cb60f1eb35c8faf436a6301eface36036613d5de732d23af4f10e2de23439c)

def hashWord : Bool → Nat
  | true => 0x3fbc2cea6caa01b29845120662f94bfd64b2b3021b053dd5dcce6e1fa114ef10
  | false => 0x38ed3df3e287a68086814785b383c6b0e9b57eedee85fd113a8beb9f24c584c2

def alphaWord : Bool → Nat
  | true => 0x3fbc2cea6caa01b29845120662f94bfd64b2b3021b053dd5dcce6e1fa114ef10
  | false => 0x38ed3df3e287a68086814785b383c6b0e9b57eedee85fd113a8beb9f24c584c2


end Midfall.CheckedGenerator.Coverage.TwoLeaf
