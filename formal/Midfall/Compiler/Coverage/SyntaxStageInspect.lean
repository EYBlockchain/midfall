import Midfall.Compiler.Coverage.SyntaxStageMemory

/-! Check the emitted verifier, key and stage data against one assembly and one schema. -/
set_option autoImplicit false
namespace Midfall.CheckedGenerator.Coverage
open Midfall Midfall.Generator Midfall.Lowering Midfall.Halo2 Midfall.Assumptions
open Midfall.Generator.Certified Midfall.Instances Midfall.LoweringV2 Midfall.Yul
open YulSemantics.EVM
open Solidity (Bundle viewOf)
open GenAst
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000

noncomputable section

open YulSemantics (hoist)
open Syntax.Access Permissions
open Syntax.Envelope

variable {key : Option (List UInt8)} {fs : Funs} {whole : Source.Body} {xs : Vars} {heap : Heap}
    {q : DeciderRequest.Input} {t : Decider.Target} {gi : DeciderRequest.Model}
    {b : Nat} {cs : Array Nat} {cfg : VerifierMemoryLayoutConfig} {B : Bundle}
    {v : Decider.Variant} {fuel : Nat} {out : Generator.IntermediateSets} {bs : Pcs.Render.Grouping}

open Vm.Execution (vkBase)
open Decider (routineCheck functions preload carryCode parsing afterRows afterKey)


theorem Assembly.printGuards (h : Assembly q t gi b cs cfg B) :
    Syntax.Print.Guards B.pieces := by
  intro u hu
  exact ((h.writes_suitable.guards u hu).shape h.writes_storage.inputs).mono
    (by decide +kernel)

def keyText (B : Bundle) :=
  Syntax.Key.Parsed B.base.output.out.plan.vk (sources B.base.output).2

structure Emitted (gi : DeciderRequest.Model) (B : Bundle) (v : Decider.Variant) : Prop where
  text : CheckedText gi B v
  pin : v.pin = gi.flags.expectedQuotient
  code : Code gi B v
  power : PowerCheck B.base v
  allowed : ∀ {whole}, Ready (image B) B whole → AllowedNumerator B v whole

theorem flow_le_measured :
    Flow.flowFuel q.key q.instances ≤ measured q gi b B := by
  unfold measured traceDepth
  omega

theorem Assembly.inspection (h : Assembly q t gi b cs cfg B)
    (hp : PcsReceipt gi B out bs) (hk : keyText B) (he : Emitted gi B v)
    (hf : measured q gi b B ≤ fuel) :
    Decider.inspect fuel gi B v (v.files gi B) = true ∧
    Decider.stageCheck fuel gi B = true ∧
    Decider.readCheck fuel (renderOf gi B.base.output) = true := by
  have st := h.stages hp.markers hp.opening (flow_le_measured.trans hf)
  have ss := Decider.stages_ok h.accepted st.1
  have hl := h.filePlan hp
  have hr := check_program (CheckedText.safe hl he.text) hl.published.params ss
  have hn : AllowedNumerator B v (Decider.program gi B v) := he.allowed (h.ready hr)
  have hm := h.memory hp he.text he.code ss hn hf
  exact ⟨Syntax.Envelope.inspect hl he.text hk he.pin he.code h.constructorAligned ss
    he.power hm,st⟩

theorem Assembly.stamped (h : Assembly q t gi b cs cfg B)
    (hp : PcsReceipt gi B out bs) (f : CheckedText gi B .literal)
    (ha : gi.cfg.accumulator = none) (he : gi.flags.expectedQuotient = none)
    (hf : Flow.flowFuel q.key q.instances ≤ fuel) :
    Solidity.verifyStamp gi B = true ∧ Solidity.validateRelease fuel gi B = true := by
  have hl := h.filePlan hp
  exact ⟨verified_stamp hl f ha he h.plan.slots,validated_release hl f ha he
    h.constructorAligned (h.stages hp.markers hp.opening hf).1⟩

#assert_axioms Assembly.printGuards [propext, Classical.choice, Quot.sound] native []
#assert_axioms flow_le_measured [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.inspection [propext, Classical.choice, Quot.sound] native []
#assert_axioms Assembly.stamped [propext, Classical.choice, Quot.sound] native []

end
end Midfall.CheckedGenerator.Coverage
