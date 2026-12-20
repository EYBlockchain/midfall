import Midfall.Compiler.Backend.Poseidon.Points
import Midfall.Compiler.WidenedWitness.Flat

/-! Exact independent F1 ABI bytes, including changed-opening rejection.
The trace literals are witnesses for the bytes. All equalities below are
rechecked in the kernel against the exported binaries.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Backend.F1

open Midfall Midfall.Halo2 Midfall.Yul Midfall.Assumptions Midfall.Instances
open Midfall.Generator Midfall.Generator.Certified Midfall.LoweringV2
open YulSemantics.EVM Midfall.CheckedGenerator

local instance packetG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance packetG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open WidenedWitness

set_option maxRecDepth 32768
set_option maxHeartbeats 950000

local syntax "f1Raw%" : term

open Lean in
local elab_rules : term
  | `(f1Raw%) => do
    let ctx ← readThe Lean.Core.Context
    let some dir := (System.FilePath.mk ctx.fileName).parent | throwError "missing source directory"
    let raw ← IO.FS.readBinFile (dir / "../../../fixtures/conformance/poseidon-testsrs/calldata.bin")
    return toExpr (raw.data.toList.map UInt8.toNat)

def rawCall : List UInt8 := (f1Raw% : List Nat).map Nat.toUInt8

def calldata : Bytes := ⟨⟨rawCall⟩⟩

/-- Replace π by the identity without changing the instance tail. -/
def changed : Bytes :=
  ⟨⟨rawCall.take 4292 ++ List.replicate 128 0 ++ rawCall.drop 4420⟩⟩

theorem call_sizes :
    calldata.size = 4484 ∧ changed.size = 4484 ∧ calldata ≠ changed := by
  have h : calldata.data.toList[4308]? ≠ changed.data.toList[4308]? := by decide +kernel
  exact ⟨by decide +kernel,by decide +kernel,
    fun e => h (congrArg (fun b : Bytes => b.data.toList[4308]?) e)⟩

def messages (q : G₁z) : List Message :=
  [.g1 point_0,
   .g1 point_1,
   .g1 point_2,
   .g1 point_3,
   .g1 point_4,
   .g1 point_5,
   .g1 point_6,
   .g1 point_7,
   .g1 point_8,
   .g1 point_9,
   .g1 point_10,
   .g1 point_11,
   .g1 point_12,
   .g1 point_13,
   .g1 point_14,
   .g1 point_15,
   .g1 point_16,
   .g1 point_17,
   .g1 point_18,
   .fr 0x0000000000000000000000000000000000000000000000000000000000000000,
   .fr 0x6f5d0b60946edae93362ae054000bafd9db234e0e0c5713146d1f3a6c1663121,
   .fr 0x19facf665e1154da6779c2e349b9d81facdf0a37813bde779dbe052b6691d18c,
   .fr 0x077c2fd02e8bbee5b2bb5a1afa94763275ce84913799ef820bd7adf229ec6e26,
   .fr 0x3de8fbbc1f1ce2df18b7263817b53ad7af7f79f513917d20be0bc982029f3344,
   .fr 0x48207e4c65fc148f69f2c58a2acee8859c1225da3f79f3aa69cf06fde6acd595,
   .fr 0x057b851f41988fbbc8ad324c7d41038f839991612f840b1fde4939914128e855,
   .fr 0x53e2e625825e3d091123dc3130edaad8c241a98df981bb2ddcc39b0365613ef2,
   .fr 0x2ed81d900623f705becdceb620c420a736b4eb24b50685f15d7f2d93a8d66236,
   .fr 0x6a8aab4705dc2be627241a1a2c4ec45a9d3e5d60c4c857f4ded9ed48c10a1960,
   .fr 0x58a1c5db0af226b175a4867b2f2cfc53b21bb7bc3fea2847ed3f7d032d124929,
   .fr 0x3493bdc1561727f6b3413efc02a1a34e06416a38307adf33f26df9873c36c7b1,
   .fr 0x4404d14074f7aa2026a80493768f7e3ab276d5e317a8683c352e56fa1a2dc118,
   .fr 0x27d20651a694c1d7d7ef7683e4db8b6f240e340c58486aa762aae4dca72d0f97,
   .fr 0x613c31d28f49c9a23312b99102bba01c9dc7666b618725bfa35570b5ac8ec7fe,
   .fr 0x3926964b012081b423d5b4ec01c79daf24367a53e5404dc8ae5fbfb4195be8b0,
   .fr 0x294e757abe704391d00714b0e94cc50512ddb765c95d27d890c1a7c25adcc63e,
   .fr 0x0000000000000000000000000000000000000000000000000000000000000000,
   .fr 0x5b49926e5bfd7c09ef5ff82f6c31e86f365c5d8d53937b230ed6e6b09a926681,
   .fr 0x217c7cc8e0f6f3b12f83d20b5dccc1bb187d639c44c8adccb0ddccde6e7c9725,
   .fr 0x5b905153164213c817a05877e30053684a723a795cec459d646eb024b2e4ec07,
   .fr 0x38b32829f5dc8ad283875f28a5ed91000f625c958249ac12c9ce0bcd7a1eb06b,
   .fr 0x0000000000000000000000000000000000000000000000000000000000000000,
   .fr 0x0000000000000000000000000000000000000000000000000000000000000000,
   .fr 0x0000000000000000000000000000000000000000000000000000000000000000,
   .fr 0x0000000000000000000000000000000000000000000000000000000000000000,
   .fr 0x41b1132fcb109214591d1a83f5af0a53ec793fae773f1a47183ba1577d0337ee,
   .fr 0x44509745cc9ec88dbe289f14f05e9675afe178f12bf325ca87c9ca2a3ad4c9b5,
   .fr 0x3438cd2fa14fcd30e2905ee47b69cac9e7bec1f2d5765a3b9e1381689640cd51,
   .fr 0x620d12947d0414033374a99b7e13166ff6488445f7858b8446c56038e1bfaf21,
   .fr 0x43d935a41b4ade0f450293bfbe269a01a4a2d38e19770b66cccc574acb724a2b,
   .fr 0x1a93224d9fc4374f9262a8f687c5c8e4213b9a0669c04f38f7b1b7d53f76ee90,
   .fr 0x586d2e9d83aa4be3e42265af9ec2cd9b587601b0c7cebb71711eaaff2a2c0f3b,
   .fr 0x62e9ae18a166f4867f4a20d7d6923545ee71a9b476c3fc75b3a3556e0de48e29,
   .fr 0x71927644e3bc6e20aadca88925ea8986d2aef04459cb722f8ed4ef814eb05040,
   .fr 0x4eea1817f29f03fd030601d14c0b15a123cfe1465153bae15fd40f61a484bab2,
   .fr 0x2b2a9d63fd65e217fa5ed4b7c3d6c6647351125a36712c10ff7a7cf999832922,
   .fr 0x555ef3c27ceba21e2466a24af9cbf2c72df16ec0b8b59f4812ab89bf7ddab817,
   .fr 0x5e5f132b5a201a16935722019f1c9861063f9efd4f10b8982cd8cc389c8267d3,
   .fr 0x5901a9ec234c4c6deb240413a5f639bc5a6e2299353a2f41c3c0a3a18a824a04,
   .fr 0x4a19f5fab7fb98ad24bcaa8e415dd5c8191bf25f9378da1a2268358428e17d24,
   .fr 0x42c9b0a085462acc63a077f29ba8b8a38b6c35449a8ce73385ab49a9c5186a77,
   .fr 0x057faf7ede581f53359c545c51d75e8479d9d3ae59a66f2f898740a12ae9bfa5,
   .fr 0x38a83f079bf111f50524c73aeaf5c2b3d8d4f2600bbdda2206ae38a2c0a7d3e3,
   .fr 0x5052cc4059f27a13ec54ad37ad47d05c18740b035c47fb0e0427a5ed311707bd,
   .fr 0x66e49f9a268303a2be040d58f48ea1b8e851e08267a1d1fbe88466e43f7ff74a,
   .fr 0x5c1af7ada69f5afe0a88a03e345664a396bf62a37df99037f472eba60a4f2842,
   .fr 0x5e5663985e0ae7b3b64480decc70e84c330111031248dbb565ddf9f089132440,
   .g1 point_19,
   .fr 0x507a1457a75d4515d1501a38f4a8e3404960057c138d845692ee6f059700bd72,
   .fr 0x25d250061ccd89e787d265db0bb2621e871f86201b04d96af2b8657a7db6d3ed,
   .fr 0x11a70c6bbf6cb31f57985be20fa35b078dc1889ea46ee6b0fc8268e31bbd461b,
   .g1 q]

theorem shape (q : G₁z) :
    (messages q).map Midfall.Lowering.Msg.slot = slots 19 48 3 := by rfl

theorem packet : Wire proof u calldata (messages point_20) 19 48 3 := by
  refine ⟨shape _, ?_, ?_⟩
  · rw [wire_flat]
    decide +kernel
  · rw [call_flat]
    decide +kernel

theorem changed_packet : Wire invalid u changed (messages 1) 19 48 3 := by
  refine ⟨shape _, ?_, ?_⟩
  · rw [wire_flat]
    decide +kernel
  · rw [call_flat]
    decide +kernel

#assert_axioms call_sizes [propext] native []
#assert_axioms shape [propext, Classical.choice, Quot.sound] native []
#assert_axioms packet [propext, Classical.choice, Quot.sound] native []
#assert_axioms changed_packet [propext, Classical.choice, Quot.sound] native []
end Midfall.CheckedGenerator.Backend.F1
