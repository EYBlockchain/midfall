import Midfall.Compiler.Coverage.Flow.TypedKey

/-! The Direct plan uses the same transcript allocation and a zero-width quotient stack. -/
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

def reserveConfig (s : Streams) (u : Nat) (pcs : PcsMemoryRequirements) :=
  { verifierMemoryLayoutConfigDefault with
    quotientStateWords := 2 + (metadata s).protocol.quotient.total
    quotientStackWords := 0, accMsmTerms := u, pcs := pcs }

def memory (s : Streams) (n : Nat) (vk : Halo2VerifyingKey) (cfg : VerifierMemoryLayoutConfig) :=
  Spill.adjust (Layout.allocated s n (needed s) vk (offset s n) cfg)

def frame (s : Streams) (n : Nat) (vk : Halo2VerifyingKey) : Vm.Frame :=
  ⟨metadata s, actual s n vk⟩

def layout (s : Streams) (n : Nat) (vk : Halo2VerifyingKey) (cfg : VerifierMemoryLayoutConfig) :=
  Direct.layoutOf (frame s n vk) (memory s n vk cfg) (pn ((Qvm.Emit.Check.start s n).add 31)) 0

def plan (s : Streams) (n : Nat) (vk : Halo2VerifyingKey) (cfg : VerifierMemoryLayoutConfig)
    (build : Option Build) : Vm.Plan :=
  ⟨vk, Qvm.Emit.Check.start s n, metadata s, actual s n vk, proofAt s, .direct,
   sortedNats s.selectors, none, build.map Direct.Build.erase, cfg.pcs, memory s n vk cfg⟩

variable {build : Option Build}

theorem origin (s : Streams) (n : Nat) (vk : Halo2VerifyingKey) (cfg : VerifierMemoryLayoutConfig)
    (build : Option Build) :
    Flow.Origin ⟨s,abiVerifyProofProofCptr,needed s,n,vk.len⟩ (plan s n vk cfg build) cfg :=
  by
    apply Flow.Origin.mk
    · rfl
    · rfl
    · dsimp only [plan,memory,offset,Flow.Site.v]
    · rfl

theorem assigned (s : Streams) (n : Nat) (vk : Halo2VerifyingKey) (cfg : VerifierMemoryLayoutConfig) :
    actual s n vk = Allocation.result s vk (memory s n vk cfg) :=
  (Layout.raw_eq s n (needed s) vk (offset s n) cfg).trans (data_adjust ..)

theorem reserved (hi : Initial v n b cs) (hl : Pcs.Limited pcs) (hu : u < 2^96) :
    Payload.Reserve (reserveConfig (schedule v b cs) u pcs) := by
  refine ⟨?_,by change 0 < 2^96; decide,hu,hl⟩
  have hh := (Qvm.Trace.bounded hi (needed (schedule v b cs))).count
  change 2 + ((schedule v b cs).metadata.setNumPointSets _).protocol.quotient.total < 2^96
  omega

#assert_axioms origin [propext, Classical.choice, Quot.sound] native []
#assert_axioms assigned [propext, Classical.choice, Quot.sound] native []
#assert_axioms reserved [propext, Classical.choice, Quot.sound] native []
end Flow.TypedPlan
end

end Midfall.CheckedGenerator.Coverage
