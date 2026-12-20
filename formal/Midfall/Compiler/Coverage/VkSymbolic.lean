import Midfall.Compiler.Coverage.VkOperand
import Midfall.Compiler.Coverage.Data

/-! A second QVM planning path using the standard planner and opcode emitter. The virtual frame is used only for the relocatable computation. The actual generated key still determines deployment layout and the proof reader. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkSymbolicG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkSymbolicG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


namespace Relative

open Midfall.Generator.PlanNew
open Midfall.Generator.QuotientEvaluator

def virtualLayout (i : Inputs) : VerifierMemoryLayout :=
  symbolic (VerifierMemoryLayout.new i.meta_ (base i) (ptrMemory (valueFromNat 0))
    verifierMemoryLayoutConfigDefault)

def frame (i : Inputs) : Except Fault Vm.Frame := do
  let dat ← Data.new i.meta_ (base i) (virtualLayout i)
  pure ⟨i.meta_,dat⟩

def expected (i : Inputs) (s : Streams) : Vm.Frame :=
  ⟨s.metadata,Allocation.result s (base i) (virtualLayout i)⟩

variable {i : Inputs} {f : Vm.Frame} {b : Nat} {cs : Array Nat} {p : QuotientProgramPlan}
  {a : QuotientProgramBuild} {field : FieldCtx (Fr r)}

theorem frame_ok (h : Initial i.vk i.numInstances b cs)
    (hm : i.meta_ = (schedule i.vk b cs).metadata) :
    frame i = .ok (expected i (schedule i.vk b cs)) := by
  unfold frame
  conv_lhs => rw [hm]
  rw [h.data]
  rfl

structure Candidate where
  input : Vm.Frame
  plan : QuotientProgramPlan
  build : QuotientProgramBuild
  key : Halo2VerifyingKey

def produce (field : FieldCtx (Fr r)) (i : Inputs) : Except Fault Candidate := do
  let f ← frame i
  let pl ← quotientProgramPlan field i.vk.cs f.meta_ f.data
  let a ← buildQuotientProgramItems pl.items pl.selectorFold
  let k ← generateVk (P := pairingC) Features.solidity (frozen (vkBuildEnvOf field i.vk.cs) f)
    Release.Pinned.codecs i
  return ⟨f,pl,a,k⟩

def candidate (i : Inputs) (f : Vm.Frame) (p : QuotientProgramPlan) (a : QuotientProgramBuild) :
    Candidate :=
  ⟨f,p,a,qvm i (needed (fromBuild a)) (fromBuild a)⟩

theorem compact (hp : quotientProgramPlan field i.vk.cs f.meta_ f.data = .ok p)
    (hb : buildQuotientProgramItems p.items p.selectorFold = .ok a) :
    (vkBuildEnvOf field i.vk.cs).compactQuotientProgramFor f.meta_ f.data =
      .ok (fromBuild a) := by
  change (quotientProgramPlan field i.vk.cs f.meta_ f.data >>= fun z =>
    buildQuotientProgramItems z.items z.selectorFold >>= fun a => .ok (fromBuild a)) = _
  rw [hp]
  simp only [bind,Except.bind,hb]

theorem produce_ok (v : Valid i) (hf : frame i = .ok f)
    (hp : quotientProgramPlan field i.vk.cs f.meta_ f.data = .ok p)
    (hb : buildQuotientProgramItems p.items p.selectorFold = .ok a)
    (hs : Stable (vkBuildEnvOf field i.vk.cs) i (0,0))
    (he : Stable (vkBuildEnvOf field i.vk.cs) i (needed (fromBuild a))) :
    produce field i = .ok (candidate i f p a) := by
  have hg := generated_frozen v (standard field i.vk.cs) (compact hp hb) hs he
  simp only [produce,hf,hp,hb,hg,bind,Except.bind]
  rfl

theorem candidate_key (i : Inputs) (f : Vm.Frame) (p : QuotientProgramPlan) (a : QuotientProgramBuild) :
    let k := (candidate i f p a).key
    Shape i k ∧ Sections k 31 a.consts.length (PackedProgramCodec.wordLenForBytes a.bytes.size) ∧
      k.validatePayloadLayout = .ok () ∧ vkCarriesBuild k a = true :=
  ⟨qvm_shape ..,qvm_sections i le_rfl,(qvm_sections i le_rfl).validate,
    carries i le_rfl⟩

/-- Try a supplied ordinary checked build first. Fall back only if
that complete checked build returned no artifact. -/
def retry {α : Type} (ordinary : Option α) (fallback : Unit → Option α) : Option α :=
  match ordinary with
  | some value => some value
  | none => fallback ()

theorem retained {α : Type} {x : α} {result : Option α} (h : result = some x)
    (fallback : Unit → Option α) : retry result fallback = some x := by rw [h]; rfl

theorem retry_iff {α : Type} {x : α} {result : Option α} {fallback : Unit → Option α} :
    retry result fallback = some x ↔ result = some x ∨ result = none ∧ fallback () = some x := by
  cases result <;> simp [retry]

end Relative


end Vk

#assert_axioms Vk.Relative.frame_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.compact [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.produce_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.candidate_key [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.retained [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Relative.retry_iff [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

