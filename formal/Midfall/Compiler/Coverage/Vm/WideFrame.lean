import Midfall.Compiler.WidenedWitness.Replay

/-! The widened witness uses the same deployed world and assembly entry as the generated source call. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 32768

namespace Midfall.CheckedGenerator.Coverage.Wide

open Midfall Midfall.Generator Midfall.Generator.Certified Midfall.Lowering
open Midfall.Halo2 Midfall.Assumptions Midfall.LoweringV2 Midfall.Yul
open Midfall.Instances YulSemantics.EVM
local instance wideG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))
local instance wideG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))
open Midfall.LoweringW
open Midfall.Yul.Bridge (hashOfBytes)
open WidenedWitness (Sample Replay context placement keyAddress)
open Decider (Target Build)
variable {gi : Backend.Input} {t : Target} {job : Build} {fuel : Nat} {good bad : Sample}
  {cd : Bytes} {Q : EvalObject} {v : Source.Verifier}

def shell (W : ExecEnv) : YulSemantics.EVM.Layout :=
  ⟨W.code,W.dataOffset,W.dataSize,W.immutable⟩

def addr (C : Decider.Context) : U256 := C.evaluator.getD 0

theorem deployed (h : Replay fuel gi t job good bad) :
    DeploymentV2 (job.render gi) (context t job).world keccak256 (context t job).authorized := by
  refine ⟨rfl,⟨Constructor.attached_hash _ _ _,?_⟩,h.installed.key,rfl,?_,?_⟩
  · unfold context Decider.Site.context Decider.Site.put
    split <;> rfl
  · rw [LoweringV2.Halo2VerifyingKey.runtimeBytes_size]
    omega
  · change accountKey keyAddress ∉ ([11,12,15,5] : List Nat)
    decide +kernel

theorem entry (h : Decider.Built fuel gi t job v) (hm : Runtime.Method cd) :
    LoweringV3.EntryFrameV3 (job.render gi) (context t job).world
      (shell (context t job).world) keccak256 cd (Solidity.fresh (context t job).world cd) := by
  let W := (context t job).world
  let R := job.render gi
  have hp : Solidity.Parameters R.pv R.model job.bundle.base.extra := h.engine.constants
  obtain ⟨hs,hsize⟩ := hm
  refine ⟨⟨storeWord (fun _ => 0) 64 128,3,rfl⟩,Solidity.fresh_clear ⟨W,0⟩ cd,
    ⟨R.pv.memory.transcriptMptr,hp.lookup (LoweringV3.expectedConsts_lookups R.pv R.model).2.2,?_⟩,
    ?_,hs,by omega,hsize⟩
  · have fmp : loadWord (Solidity.fresh W cd).memory 64 = 128 :=
      Solidity.fresh_fmp ⟨W,0⟩ cd
    change (loadWord (Solidity.fresh W cd).memory 64).toNat ≤ _
    rw [fmp]
    exact hp.2.2.2.2.2.2.1
  · unfold context Decider.Site.context Decider.Site.put
    split <;> rfl

#assert_axioms deployed [propext, Classical.choice, Quot.sound] native []
#assert_axioms entry [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Wide
