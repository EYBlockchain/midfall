import Midfall.Compiler.Constructor.Deploy

/-!
Bind the dispatch and constructor constants to the four most significant
bytes of Midfall's Keccak digest of each ASCII ABI signature. These are
kernel reductions on the concrete strings.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Solidity

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open YulSemantics.EVM
open Midfall.Yul (PairingProduct)
open Midfall.Yul.Bridge (Obs WorldEq Dialect)
open Midfall.CheckedGenerator.Direct (word)
open Midfall.CheckedGenerator.Source (Body Verifier)

namespace Interface

def selector (s : String) : Bytes := natToBytesBE (abiSelector s).toNat 4

section Concrete

set_option maxRecDepth 100000
set_option maxHeartbeats 25000000

private theorem build : abiSelector "BUILD_ID()" = 0x0ac064f6 := by decide +kernel
private theorem authorized : abiSelector "AUTHORIZED_VK()" = 0x42b72597 := by decide +kernel
private theorem verify : abiSelector "verifyProof(bytes,uint256[])" = 0x1e8e1e13 := by decide +kernel
private theorem memoryError : abiSelector "MemoryLayoutViolated()" = 0xc9888d23 := by decide +kernel
private theorem error : abiSelector "Error(string)" = 0x08c379a0 := by decide +kernel
private theorem panicCode : abiSelector "Panic(uint256)" = 0x4e487b71 := by decide +kernel

end Concrete

theorem build_selector : buildSelector = selector "BUILD_ID()" := by
  rw [selector, build]
  decide +kernel

theorem authorized_selector : authorizedSelector = selector "AUTHORIZED_VK()" := by
  rw [selector, authorized]
  decide +kernel

theorem verify_selector : fnSigVerifyProof = selector "verifyProof(bytes,uint256[])" := by
  rw [selector, verify]
  decide +kernel

theorem layout_selector :
    Constructor.badMemory = (selector "MemoryLayoutViolated()").data.toList := by
  rw [selector, memoryError]
  decide +kernel

theorem key_selector :
    Constructor.invalidKey.take 4 = (selector "Error(string)").data.toList := by
  rw [selector, error]
  decide +kernel

theorem panic_selector :
    Constructor.overflow.take 4 = (selector "Panic(uint256)").data.toList := by
  rw [selector, panicCode]
  decide +kernel

theorem distinct :
    buildSelector ≠ authorizedSelector ∧ buildSelector ≠ fnSigVerifyProof ∧
    authorizedSelector ≠ fnSigVerifyProof := by decide +kernel

theorem build_suffix (suffix : Bytes) :
    bytesTake (buildSelector ++ suffix) 0 4 = some buildSelector := by
  have hs : buildSelector.size = 4 := by decide +kernel
  rw [Midfall.Lowering.bytesTake_append_left (by omega)]
  exact bytesTake_whole_of_size hs

theorem authorized_suffix (suffix : Bytes) :
    bytesTake (authorizedSelector ++ suffix) 0 4 = some authorizedSelector := by
  have hs : authorizedSelector.size = 4 := by decide +kernel
  rw [Midfall.Lowering.bytesTake_append_left (by omega)]
  exact bytesTake_whole_of_size hs

theorem verify_suffix (suffix : Bytes) :
    bytesTake (fnSigVerifyProof ++ suffix) 0 4 = some fnSigVerifyProof := by
  have hs : fnSigVerifyProof.size = 4 := by decide +kernel
  rw [Midfall.Lowering.bytesTake_append_left (by omega)]
  exact bytesTake_whole_of_size hs

#assert_axioms build_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms authorized_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms verify_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms layout_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms key_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms panic_selector [propext, Classical.choice, Quot.sound] native []
#assert_axioms distinct [propext, Classical.choice, Quot.sound] native []
#assert_axioms build_suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms authorized_suffix [propext, Classical.choice, Quot.sound] native []
#assert_axioms verify_suffix [propext, Classical.choice, Quot.sound] native []

end Interface

end Midfall.CheckedGenerator.Solidity

