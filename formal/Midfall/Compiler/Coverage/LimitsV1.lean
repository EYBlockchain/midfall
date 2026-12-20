import Midfall.Compiler.Coverage.Metadata
import Midfall.Compiler.Decider.Compile
import Midfall.Compiler.Codegen.Build
import Midfall.Compiler.Backend.Poseidon.Setup

/-! Boundary tests for the original input and resource specifications. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2

open Midfall.Generator Midfall.Generator.Certified Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Yul Midfall.Instances
attribute [local instance] instModuleZModRAdditiveG₁z instModuleZModRAdditiveG2fold

variable {vk : Key} {n i : Nat}

open Release
open DeciderRequest (Input)
variable {x : Pinned.Request} {q : Input} {t : Decider.Target} {c : Codegen.Target}
  {p : Ceremony.Point} {s : G2fold} {xs : List G₁z}
  {gi : DeciderRequest.Model}


namespace LimitsV1
def edge : Nat := 2^31 - 1

/-- This operation changes only the number of public scalars. -/
def resized (x : Pinned.Request) (m : Nat) : Pinned.Request := { x with instances := m }

theorem circuit_size (d : Circuit vk n) (hm : i < 2^31) : Circuit vk i := by
  obtain ⟨b,h⟩ := d.bounded
  exact ⟨d.domain,d.queries,d.terms,b,h.degree,h.advice,h.fixed,h.totalWeight,h.depth,h.gates,
    h.equations,h.opened,h.permutation,h.lookups,h.lookupShapes,h.trash,h.trashShapes,h.blind,
    hm,h.rotations⟩

theorem advertised (h : BaseAdvertised c x) (hm : i < 2^31) :
    BaseAdvertised c (resized x i) :=
  ⟨circuit_size h.circuit hm,h.setup,h.legal⟩

theorem too_long (m endPtr : Nat) (hm : edge ≤ m) :
    ¬(endPtr + 32 + 32 * m < 2^36) := by unfold edge at hm; omega

theorem base_refuses (budget : Nat) (h : edge ≤ x.instances) :
    Codegen.generate budget x.input c = none := by
  cases hc : Codegen.generate budget x.input c with
  | none => rfl
  | some a =>
    obtain ⟨a',hr,_⟩ := Codegen.canonical hc
    have hs := (Release.released hr).1.source.common.size
    exact (too_long _ a'.out.out.plan.proofLayout.proofEnd h hs).elim

theorem widened_refuses (budget : Nat) (h : edge ≤ gi.cfg.numInstances) :
    Decider.generate budget gi t = none := by
  cases hc : Decider.generate budget gi t with
  | none => rfl
  | some a =>
    obtain ⟨_,ha⟩ := Decider.built hc
    exact (too_long _ a.out.out.plan.proofLayout.proofEnd h ha.engine.size).elim

/-- A closed mathematical counterexample to the original coverage goal.
The original Poseidon key and basis are unchanged. No large array is allocated. -/
theorem edge_case : ∃ x, BaseAdvertised .qvm x ∧
    ∀ budget, Codegen.generate budget x.input .qvm = none := by
  exact ⟨resized Backend.F1.request edge,advertised Backend.F1.qvm_advertised (by decide),
    fun n => base_refuses n (Nat.le_refl _)⟩

theorem key_saturation (v : Halo2VerifyingKey)
    (hf : v.fixedComms.length = 128) (hp : v.permutationComms.length = 64) :
    24576 < v.runtimeLen := by
  rw [Halo2VerifyingKey.runtimeLen,Halo2VerifyingKey.len,hf,hp]
  change 24576 < 1 + _
  omega

end LimitsV1


#assert_axioms LimitsV1.circuit_size [propext, Classical.choice, Quot.sound] native []
#assert_axioms LimitsV1.advertised [propext, Classical.choice, Quot.sound] native []
#assert_axioms LimitsV1.too_long [propext, Classical.choice, Quot.sound] native []
#assert_axioms LimitsV1.base_refuses [propext, Classical.choice, Quot.sound] native []
#assert_axioms LimitsV1.widened_refuses [propext, Classical.choice, Quot.sound] native []
#assert_axioms LimitsV1.edge_case [propext, Classical.choice, Quot.sound] native []
#assert_axioms LimitsV1.key_saturation [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
