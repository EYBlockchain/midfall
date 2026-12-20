import Midfall.Compiler.Coverage.Flow.TypedReady

/-! Reconstruct a successful typed Direct plan from the actual planner subroutines. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 350000

noncomputable section

namespace Flow.TypedPlan

open Generator.QuotientBlocks Generator.QuotientFold Generator.PlanNew
open Generator.QuotientEvaluator
open Qvm.Emit.Check
open Pcs (needed)
open Direct (Gates Families Build)
open Release

variable {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
  {c : Codegen.Target} {x : Pinned.Request}
  {b n k u : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig}
  {v : Key} {i : Vk.Inputs} {s : Streams} {δ : FrR} {f : FieldCtx FrR}
  {m : VerifierMemoryLayout} {a : ConstraintSystemMeta} {vk : Halo2VerifyingKey}
  {gs : Gates} {d : Direct.Layout} {db : Build} {l : Vm.Plan} {o : Direct.Product}
  {parts : QuotientIdentityParts} {fs : Families} {recd : FoldRecord}
  {pcs : PcsMemoryRequirements} {gc : GeneratorConfig} {fp : H256}
  {jobs : List (List String)} {enc : Option Generator.AccumulatorEncoding}

variable {dat : Data} {datMeta : ConstraintSystemMeta} {vp : Ptr} {pr : ProofCalldataLayout} {prior : VerifierMemoryLayout}
    {system : ConstraintSystem FrR}

def directLayout (a : ConstraintSystemMeta) (dat : Data) (m : VerifierMemoryLayout) (vp : Ptr) :=
  Direct.layoutOf ⟨a,dat⟩ (Spill.adjust m) (pn (vp.add 31)) 0

def directPlan (vk : Halo2VerifyingKey) (vp : Ptr) (a : ConstraintSystemMeta) (dat : Data)
    (pr : ProofCalldataLayout) (pcs : PcsMemoryRequirements) (m : VerifierMemoryLayout)
    (build : Option Build) : Vm.Plan :=
  ⟨vk,vp,a,dat,pr,.direct,sortedNats a.simpleSelectorCols,none,build.map Direct.Build.erase,
    pcs,Spill.adjust m⟩

def make (gs : Gates) (d : Direct.Layout) (fs : Families) (m : VerifierMemoryLayout)
    (recd : FoldRecord) : Build :=
  ⟨gs,d,fs,pn m.yMptr,pn m.quotientEvalMptr,recd⟩

theorem run (ha : metaDataForStableStaticLayout Features.solidity (envOf (frFieldCtx δ) system)
      a gc.numInstances vk = .ok (vp,datMeta,dat,prior))
    (hpr : ProofCalldataLayout.fromProtocol datMeta.protocol abiVerifyProofProofCptr
      datMeta.numEvals datMeta.numPointSets = .ok pr)
    (hr : memoryRequirements datMeta dat = .ok pcs)
    (ht : accMsmTerms gc.accumulator gc.numInstances = .ok u)
    (hm : memoryLayoutFor (envOf (frFieldCtx δ) system) datMeta gc.numInstances vk vp
      {verifierMemoryLayoutConfigDefault with
       quotientStateWords := 2 + datMeta.protocol.quotient.total
       quotientStackWords := 0, accMsmTerms := u, pcs := pcs} = .ok m)
    (ho : vk.quotientConstOffsetWords = some 31)
    (hf : Callback.family system δ (directPlan vk vp datMeta dat pr pcs m none)
      (directLayout datMeta dat m vp) = .ok fs)
    (hp : Descriptor.parts (frFieldCtx δ) (Arithmetic.labels system) datMeta dat = .ok parts)
    (hd : Direct.record (directLayout datMeta dat m vp) gs parts fs = .ok recd)
    (hv : (directPlan vk vp datMeta dat pr pcs m
      (some (make gs (directLayout datMeta dat m vp) fs (Spill.adjust m) recd))).validateGeneratorInvariants = .ok (.ok ())) :
    let db := make gs (directLayout datMeta dat m vp) fs (Spill.adjust m) recd
    Direct.plan δ system gc a vk gs true =
      .ok (directPlan vk vp datMeta dat pr pcs m (some db),db) := by
  rw [Direct.plan,after ha]
  dsimp only
  rw [after hpr]
  simp only [ite_true,bind,Except.bind,pure,Except.pure,hr,ht,hm,ho]
  unfold directPlan directLayout at hf hv
  unfold directLayout at hd
  simp only [Option.map_none,Option.map_some,make] at hf hv
  erw [hf]
  dsimp only
  rw [hp]
  dsimp only
  rw [hd]
  dsimp only
  erw [hv]
  rfl

#assert_axioms run [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
