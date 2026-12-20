import Midfall.Compiler.Coverage.Vm.Materialize

/-! The emitted main verifier passes the exact template layout checks. For external execution this includes all four range checks, the exact return width and disjointness. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.PlanNew Midfall.Generator.QuotientBlocks
open Midfall.Generator.QuotientFold Midfall.Generator.QuotientFoldCompute
open Midfall.Generator.QuotientEvaluator
open Midfall.CheckedGenerator.Direct (Slot Gates)
open Midfall.CheckedGenerator.Direct.Structured (querySlots queryLayout)

namespace Qvm

namespace Artifact

open Midfall.Instances Midfall.Generator.Certified Midfall.Yul
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {gi : DeciderRequest.Model} {fp : H256}
  {r₀ : Release.Pinned.Request} {target : Codegen.Target}
  {r₁ : DeciderRequest.Input} {mode : Decider.Target}
  {n k b u t : Nat} {cs : Array Nat} {s : Streams} {l : Vm.Plan}
  {cfg : VerifierMemoryLayoutConfig} {x : Halo2VerifyingKey} {p : Ptr}
  {i : Vk.Inputs} {m : VerifierMemoryLayout} {a : ConstraintSystemMeta} {d : Data}
  {qs : QuotientComputationBlocks} {flags : RenderFlags} {arg : ArtifactBuildInputs}
  {ev : QuotientExternal}

variable {r : QuotientRendering} {o : Model} {pcs : List (List String)}
  {builder : Blocks} {phase : List UserPhase} {bases : List (Nat × Bool)}
  {gas₁ gas₂ : Nat} {dig : Word256}

theorem as_nat (p : Ptr) : Value.asUsizeNat p.value = pn p := rfl

theorem as_calldata (x : Nat) : pn (ptrCalldata (valueFromNat x)) = x := by
  simp [pn,ptrCalldata,valueFromNat,Value.asUsizeNat]

theorem Built.validate (h : Built l r pcs o) (h₀ : Ready s n k cfg l) (hc : Consistent l r) :
    Halo2Verifier.validateLayout o = .ok () := by
  have hsel : l.memory.selectorAccMptr = alignUp (pn l.data.commsMptrBase +
      l.proofLayout.commitmentG1Count * Generator.g1Bytes) Generator.wordBytes :=
    h₀.selector
  have hn : ¬pn l.data.challengeMptr < pn l.vkMptr + l.vk.len := Nat.not_lt.mpr h₀.order
  simp only [Halo2Verifier.validateLayout,h.memory,h.proof,h.proofCptr,h.proofLen,h.numInstance,
    h.instance_,h.quotient,h.key,h.size,h.challenge,h.theta,h.reversed,h.commitments,h.columns,
    h.selector,h.user,h.evals,h.external,h.program,h.direct,h₀.memory,as_nat,as_calldata,hsel,
    gt_iff_lt,hn,bne_self_eq_false,Bool.false_eq_true,ite_false,bind,Except.bind]
  cases r with
  | compact | direct => rfl
  | external ev =>
    have hv : External l ev := by rw [show ev = wrapper l from hc]; exact h₀.external
    simp only [QuotientRendering.intoTemplateParts,Option.isSome,Option.isNone,Bool.false_and,
      Bool.false_or,Bool.false_eq_true,ite_false,hv.vk,hv.challenges,
      hv.common,hv.decoded,hv.output,bne_self_eq_false,hv.disjoint,Bool.not_true]
    rfl

theorem Ready.model (h : Ready s n k cfg l) (hs : Settings gi) (hk : Vk.Shape i l.vk)
    (hq : (l.direct.isSome || l.quotient.isSome) = true)
    (hp : computations l.meta_ l.data l.memory Features.solidity.truncatedChallenges
      gi.flags.trace = .ok pcs)
    (builder : Blocks) (fp : H256) :
    ∃ model r, generateVerifierFromPlan builder (artifactInputsOf gi fp) gi.flags l = .ok model ∧
      Built l r pcs model ∧ Consistent l r ∧ Halo2Verifier.validateLayout model = .ok () := by
  obtain ⟨r,hr,hc⟩ := h.render hq builder gi.flags.trace gi.flags.externalQuotient
  obtain ⟨ph,hu⟩ := phases h
  obtain ⟨gas₁,hg⟩ := h.smoke
  obtain ⟨gas₂,hb⟩ := gas_rhs (accExpectationsOf (artifactInputsOf gi fp)).1 []
  obtain ⟨o,he,ho⟩ := materialize (arg := artifactInputsOf gi fp) hs.pin (digest hk) hr hp hu
    (hs.bases l.vkMptr l.vk fp) hg hb
  exact ⟨o,r,he,ho,hc,ho.validate h hc⟩

end Artifact

end Qvm

#assert_axioms Qvm.Artifact.as_nat [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.as_calldata [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.Built.validate [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.Ready.model [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

