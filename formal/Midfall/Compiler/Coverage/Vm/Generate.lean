import Midfall.Compiler.Arithmetic
import Midfall.Compiler.Coverage.Vm.Validated
import Midfall.Compiler.Coverage.VkAdvertised

/-! Link a proven candidate with both compiler entry points. Once lowering and the ordinary rendering succeed, the returned output is exactly the one selected by the executable compiler on the input model. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Emit

open Midfall.CheckedGenerator.Arithmetic (labels arrange plan build compile values emit stack packet program constants peak)
open Midfall.CheckedGenerator.Coverage.Qvm.Trace (package foldPlan Sizes Counts Linked)

variable {v : Key} {f : Vm.Frame} {s : Streams} {rows : Gates}
  {δ : FrR} {parts : QuotientIdentityParts} {q : QuotientProgramPlan}
  {a : ConstraintSystemMeta} {d : Data} {l : Vm.Plan} {z : PlannedQuotient}
  {k j n b : Nat} {cs : Array Nat} {x : Halo2VerifyingKey}
  {m : VerifierMemoryLayout}

variable {i : Vk.Inputs} {a' : QuotientProgramBuild} {w : Arithmetic.Candidate}

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {gi : DeciderRequest.Model} {fp : H256}
  {r₀ : Release.Pinned.Request} {target : Codegen.Target}
  {r₁ : DeciderRequest.Input} {mode : Decider.Target}

abbrev core (gi : DeciderRequest.Model) (a : ConstraintSystemMeta)
    (w : Arithmetic.Candidate) (fp : H256) : Except Fault CertOut := do
  let field := frFieldCtx gi.E.delta
  let l ← Arithmetic.newRel w Features.solidity field gi.vk.cs a gi.cfg.numInstances
    gi.cfg.accumulator w.key
  let qs ← Midfall.CheckedGenerator.Callback.qvm gi.vk gi.E.delta l
  let model ← generateVerifierFromPlan (fun _ _ => qs) (artifactInputsOf gi fp) gi.flags l
  match Halo2Verifier.validateLayout model with
  | .ok () => return ⟨fp,⟨l,qs,model⟩⟩
  | .error msg => throw (.panic ("Arithmetic verifier layout failed " ++ msg))

theorem generated (h : Prepared (buildInputsOf gi a) gi.E.delta s parts w)
    (hc : gi.cfg.numCommittedInstances = 1)
    (hm : ConstraintSystemMeta.new Features.solidity gi.vk.cs 1 = .ok a)
    (hk : generateBaseVk (P := pairingC) gi.codecs (buildInputsOf gi a) =
      .ok (Vk.base (buildInputsOf gi a)))
    (hf : srsFingerprint gi.codecs (buildInputsOf gi a) = .ok fp) :
    Arithmetic.generate (P := pairingC) gi = core gi a w fp := by
  have hw : Arithmetic.candidate (frFieldCtx gi.E.delta) gi.vk.cs a
      (Vk.base (buildInputsOf gi a)) = .ok w := h.checked
  have work (base : Arithmetic.BaseBuilder) (stamp : Arithmetic.StampBuilder)
      (hb : base a = .ok (Vk.base (buildInputsOf gi a))) (hs : stamp a = .ok fp) :
      Arithmetic.buildVM (P := pairingC) gi base stamp = core gi a w fp := by
    simp only [Arithmetic.buildVM,hc,hm,hb,hw,hs,bind,Except.bind]
    rfl
  unfold Arithmetic.generate
  exact work _ _ hk hf

theorem base_generated (h : BaseAdvertised target r₀)
    (hi : Initial r₀.key r₀.instances b cs)
    (hp : Prepared (buildInputsOf r₀.input (schedule r₀.key b cs).metadata)
      r₀.input.E.delta (schedule r₀.key b cs) parts w) :
    Arithmetic.generate (P := pairingC) r₀.input =
      core r₀.input (schedule r₀.key b cs).metadata w
        (Vk.fingerprint (buildInputsOf r₀.input (schedule r₀.key b cs).metadata)) :=
  generated hp rfl hi.meta (h.vkBase _) (h.fingerprint _)

theorem wide_generated (h : Advertised mode r₁) (hd : r₁.Denotes mode gi)
    (hi : Initial gi.vk gi.cfg.numInstances b cs)
    (hp : Prepared (buildInputsOf gi (schedule gi.vk b cs).metadata)
      gi.E.delta (schedule gi.vk b cs) parts w) :
    Arithmetic.generate (P := pairingC) gi =
      core gi (schedule gi.vk b cs).metadata w
        (Vk.fingerprint (buildInputsOf gi (schedule gi.vk b cs).metadata)) :=
  generated hp (by rw [hd.fields.2.1]; rfl) hi.meta (h.vkBase hd _) (h.fingerprint hd _)

end Emit

end Qvm

#assert_axioms Qvm.Emit.generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.base_generated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Emit.wide_generated [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
