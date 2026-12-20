import Midfall.Compiler.Coverage.Vm.Settings
import Midfall.Compiler.Coverage.Flow.Projection
import Midfall.Compiler.Coverage.Pcs.Sizing

/-! Shared artifact inputs. Both quotient modes use the same physical origin, key digest, one advice phase, and a positive whole-pair smoke-test budget. -/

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

def site (s : Streams) (n k bytes : Nat) : Flow.Site :=
  ⟨s,abiVerifyProofProofCptr,k,n,bytes⟩

structure Ready (s : Streams) (n k : Nat) (cfg : VerifierMemoryLayoutConfig)
    (l : Vm.Plan) : Prop where
  origin : Flow.Origin (site s n k l.vk.len) l cfg
  key : l.vkMptr = Layout.atOffset (WirePlan.top s n k)
  assigned : l.data = Allocation.result s l.vk l.memory
  selectors : l.sortedSimple.length = s.simple
  memory : l.memory.validate = .ok ()
  limited : Pcs.Limited cfg.pcs

theorem digest (h : Vk.Shape i x) : vkDigestOf x = .ok (Vk.scalarWords i).1 := by
  have he := congrArg List.head? h.headerEq
  cases ht : x.constants with
  | nil => rw [ht] at he; contradiction
  | cons y ys =>
    rw [ht] at he
    have hy : y = ("vk_digest",(Vk.scalarWords i).1) := Option.some.inj he
    rw [vkDigestOf,ht,hy]
    rfl

theorem phases (h : Ready s n k cfg l) :
    ∃ phases, userPhasesOf l.meta_ l.proofLayout = .ok phases := by
  rw [h.origin.metadata,h.origin.offsets]
  exact ⟨_,rfl⟩

def smokeWords (a : ConstraintSystemMeta) (cfg : VerifierMemoryLayoutConfig) :=
  natMaximumNonempty 1 [cfg.pcs.qComTraceMsm.terms,cfg.pcs.finalMsm.terms,
    cfg.accMsmTerms,a.numQuotients + a.numSimpleSelectors]

theorem mul_max (x y z : Nat) : Nat.max (x*z) (y*z) = Nat.max x y * z := by
  change max (x*z) (y*z) = max x y * z
  rcases le_total x y with h|h
  · exact (max_eq_right (Nat.mul_le_mul_right _ h)).trans (by rw [Nat.max_eq_right h])
  · exact (max_eq_left (Nat.mul_le_mul_right _ h)).trans (by rw [Nat.max_eq_left h])

theorem smoke_eq (a : ConstraintSystemMeta) (x : Halo2VerifyingKey) (p : Ptr)
    (cfg : VerifierMemoryLayoutConfig) (h : Pcs.Limited cfg.pcs) :
    (VerifierMemoryLayout.new a x p cfg).constructorG1msmSmokeInputBytes =
      smokeWords a cfg * 160 := by
  change natMaximumNonempty 160 [cfg.pcs.qComTraceMsm.inputBytes,cfg.pcs.finalMsm.inputBytes,
      cfg.accMsmTerms*160,(a.numQuotients+a.numSimpleSelectors)*160] = _
  rw [h.traceBytes,h.finalBytes]
  change natMaximumNonempty (1*160) _ = _
  simp only [smokeWords,natMaximumNonempty,List.foldl_cons,List.foldl_nil,mul_max]

theorem smoke_pos (a : ConstraintSystemMeta) (cfg : VerifierMemoryLayoutConfig) :
    0 < smokeWords a cfg := by
  simp only [smokeWords,natMaximumNonempty,List.foldl_cons,List.foldl_nil,Nat.max_def]
  split_ifs <;> omega

theorem smoke_gas {n : Nat} (h : 0 < n) :
    constructorG1msmSmokeGasOf (n*160) = .ok (g1MsmGasPairs n) := by
  simp only [constructorG1msmSmokeGasOf,show Generator.g1MsmPairBytes = 160 by rfl,Nat.mul_mod_left,bne_self_eq_false,
    Bool.false_eq_true,ite_false,Nat.mul_div_cancel _ (by decide : 0 < 160),
    g1msmGas,beq_iff_eq,ne_of_gt h]

theorem Ready.smoke (h : Ready s n k cfg l) :
    ∃ gas, constructorG1msmSmokeGasOf l.memory.constructorG1msmSmokeInputBytes = .ok gas := by
  have hm (m : VerifierMemoryLayout) :
      (Spill.adjust m).constructorG1msmSmokeInputBytes =
        m.constructorG1msmSmokeInputBytes := rfl
  rw [h.origin.memory,hm,Layout.allocated]
  dsimp only [site]
  rw [smoke_eq _ _ _ (Layout.config s n k cfg) h.limited]
  exact ⟨_,smoke_gas (smoke_pos ..)⟩

theorem gas_rhs (x : Bool) (xs : List (Nat × Bool)) : ∃ gas, accRhsMsmGasOf x xs = .ok gas := by
  rw [accRhsMsmGasOf]
  split
  · rw [g1msmGas,ite_eq_right (by simp)]
    exact ⟨_,rfl⟩
  · exact ⟨_,rfl⟩

end Artifact

end Qvm

#assert_axioms Qvm.Artifact.digest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.phases [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.mul_max [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.smoke_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.smoke_pos [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.smoke_gas [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.Ready.smoke [propext, Classical.choice, Quot.sound] native []
#assert_axioms Qvm.Artifact.gas_rhs [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

