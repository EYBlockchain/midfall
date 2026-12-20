import Midfall.Compiler.Coverage.Rotation.Repeat

/-! Independent input clauses imply both space for the ABI and the exact static opening count. -/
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


/-- A sufficient input envelope. This is deliberately separate from the
frozen domain. Both the scalar ceiling and geometry are visible in every
instantiation, independent of any planner, model output or verdict. -/
def Fits (v : Key) (n : Nat) : Prop :=
  n + 8200 ≤ 2^31 ∧ Geometry v

instance (v : Key) (n : Nat) : Decidable (Fits v n) := by unfold Fits; infer_instance

def base (c : Codegen.Target) (x : Pinned.Request) : Bool :=
  baseRecognize c x && decide (Fits x.key x.instances)

def widened (t : Decider.Target) (q : Input) : Bool :=
  recognize t q && decide (Fits q.key q.instances)

theorem base_iff :
    base c x = true ∧ Setup x.key x.basis x.sG2 ↔
      BaseAdvertised c x ∧ Fits x.key x.instances := by
  rw [base,Bool.and_eq_true,decide_eq_true_eq,and_right_comm,Coverage.base_iff]

theorem widened_iff :
    widened t q = true ∧ Represents q ↔ Advertised t q ∧ Fits q.key q.instances := by
  rw [widened,Bool.and_eq_true,decide_eq_true_eq,and_right_comm,recognize_iff]

theorem sufficient (hu : n ≤ 2^26) (hg : Geometry vk) : Fits vk n := ⟨by omega,hg⟩

theorem space (h : Fits vk n) : Payload.Space n := h.1

theorem opening (h : Circuit vk n) (hu : Fits vk n) :
    ∃ b cs, Initial vk n b cs ∧ Payload.Space n ∧ Payload.Sites vk b cs := by
  obtain ⟨b,cs,hi⟩ := h.initial
  exact ⟨b,cs,hi,space hu,sites hi hu.2⟩

theorem wide (h : Advertised t q) (hd : q.Denotes t gi) (hu : Fits q.key q.instances) :
    ∃ b cs, Initial gi.vk gi.cfg.numInstances b cs ∧ Payload.Space gi.cfg.numInstances ∧
      Payload.Sites gi.vk b cs := by
  rw [hd.fields.1,hd.fields.2.1]
  exact opening h.circuit hu

theorem resize (h : Fits vk n) (hi : i + 8200 ≤ 2^31) : Fits vk i := ⟨hi,h.2⟩

theorem maximal (hg : Geometry vk) :
    Fits vk (2^31 - 8200) ∧ ¬Fits vk (2^31 - 8199) :=
  ⟨⟨le_rfl,hg⟩,fun h => absurd h.1 (by decide)⟩

end Rotation


#assert_axioms Rotation.base_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.widened_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.sufficient [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.space [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.opening [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.wide [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.resize [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.maximal [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
