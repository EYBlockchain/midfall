import Midfall.Compiler.Coverage.Rotation.Envelope
import Midfall.Compiler.WidenedWitness.PoseidonPinned
import Midfall.Compiler.Coverage.SitesV1
import Midfall.Compiler.Coverage.LimitsV1

/-! Kernel examples and counterexamples on the proposed sufficient envelope. -/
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

namespace Rotation

variable {b : Nat} {cs : Array Nat} {j u : Int}
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192


open Backend.F1 (request)

set_option maxHeartbeats 2500000 in
theorem poseidon : Fits request.key request.instances := by decide +kernel

theorem poseidon_base (c : Codegen.Target) (hl : Legal (inlineTarget c)) :
    base c request = true ∧ Setup request.key request.basis request.sG2 :=
  base_iff.mpr ⟨Backend.F1.qvm_advertised.change hl,poseidon⟩

theorem poseidon_public (t : Decider.Target) (hl : Legal t) :
    widened t Backend.F1.External.widened = true ∧ Represents Backend.F1.External.widened :=
  widened_iff.mpr ⟨Backend.F1.External.advertised.change hl,poseidon⟩

theorem largest : base .qvm (LimitsV1.resized request (2^31 - 8200)) = true :=
  (base_iff.mpr ⟨LimitsV1.advertised Backend.F1.qvm_advertised (by decide),
    (maximal poseidon.2).1⟩).1

theorem excluded :
    ¬Fits request.key LimitsV1.edge ∧ ¬Multi SitesV1.only.key ∧
      Multi SitesV1.wrap.key ∧ ¬Geometry SitesV1.wrap.key := by
  exact ⟨fun h => absurd h.1 (by decide), by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem nonempty :
    ∃ x, BaseAdvertised .qvm x ∧ Fits x.key x.instances :=
  ⟨request,Backend.F1.qvm_advertised,poseidon⟩

theorem refuses_none {α : Type} (f : Pinned.Request → Option α)
    (h : ∀ x, BaseAdvertised .qvm x → Fits x.key x.instances → ∃ b, f x = some b) :
    f ≠ fun _ => none := by
  obtain ⟨x,hx,hs⟩ := nonempty
  obtain ⟨b,hb⟩ := h x hx hs
  rintro rfl
  contradiction

end Rotation


#assert_axioms Rotation.poseidon [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.poseidon_base [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.poseidon_public [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.largest [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.excluded [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.nonempty [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.refuses_none [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
