import Midfall.Compiler.Coverage.Domain

/-! Check native opening geometry from the key alone, before scheduling or compilation. -/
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

/-- Number of permutation products, using the native chunk rule. -/
def products (vk : Key) :=
  Permutation.numChunksOf vk.cs.permutation.columns.size (vk.csDegree - 2)

/-- At least one committed polynomial is opened at two different sites.
The committed instance, fixed, sigma, trash and random polynomials each
have only their current-row query. -/
def Multi (v : Key) : Prop :=
  products v > 0 ∨ 0 < v.cs.lookups.size ∨
  ¬(v.cs.adviceQueries.toList.map (fun a => a.1.index)).Nodup

instance (v : Key) : Decidable (Multi v) := by unfold Multi; infer_instance

/-- The actual signed exponents used by native queries. Multiple entries
can denote the same exponent. In particular, repeated zeroes are legal. -/
def exponents (v : Key) (blind : Nat) : List Int :=
  0 :: ((v.cs.adviceQueries.toList.map fun a => a.2.int) ++
    (if products v > 0 ∨ 0 < v.cs.lookups.size then [1] else []) ++
    (if products v > 1 then [-((blind:Int)+1)] else []))

def Separated (n : Nat) (xs : List Int) : Prop :=
  ∀ y ∈ xs, ∀ z ∈ xs, y % n = z % n → y = z

instance (n : Nat) (xs : List Int) : Decidable (Separated n xs) := by
  unfold Separated; infer_instance

def Geometry (v : Key) : Prop :=
  Multi v ∧ Separated v.domain.n (exponents v ((blindCount v.cs).getD 0))

instance (v : Key) : Decidable (Geometry v) := by unfold Geometry; infer_instance

theorem geometry_iff (hv : blindCount vk.cs = some b) :
    Geometry vk ↔ Multi vk ∧ Separated vk.domain.n (exponents vk b) := by
  rw [Geometry,hv]; rfl

theorem all_zero (n : Nat) (xs : List Int) (h : ∀ i ∈ xs, i = 0) :
    Separated n xs := fun _ hi _ hj _ => (h _ hi).trans (h _ hj).symm

theorem repeated (n : Nat) : Separated n [0,0] :=
  all_zero _ _ (by simp)

theorem collision (n : Nat) (hn : 0 < n) : ¬Separated n [0,n] := by
  intro h
  have hx := h 0 (by simp) n (by simp) (by simp)
  omega

theorem boundary : Separated 8 [-1,0,6,0] ∧ ¬Separated 8 [-1,0,7] := by decide

end Rotation


#assert_axioms Rotation.geometry_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.all_zero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.repeated [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.collision [propext, Classical.choice, Quot.sound] native []
#assert_axioms Rotation.boundary [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
