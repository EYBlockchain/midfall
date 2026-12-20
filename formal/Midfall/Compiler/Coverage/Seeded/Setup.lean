import Midfall.Compiler.Coverage.Seeded.Commit
import Midfall.Compiler.Coverage.Setup

/-! A single public test scalar gives coherent bases on both evaluation domains. Every monomial retained by downsizing agrees. -/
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

namespace Seeded
open Finset
variable {ω τ : Fr r} {j k : ℕ}
set_option maxHeartbeats 850000
set_option maxRecDepth 4096



/-- These checks apply equally to the inner Poseidon key and the Keccak
decider key. Only the outer circuit has to satisfy the compiler profile. -/
structure Grid (v : Key) : Prop where
  size : v.domain.n = 2^v.domain.k
  two : 1 < v.domain.n
  order : orderExactly v.domain.getOmega v.domain.n

theorem grid (h : Domain vk) (ht : 1 < vk.domain.n) : Grid vk :=
  ⟨h.size,ht,by rw [h.size]; exact h.order⟩

theorem Grid.nonzero (h : Grid vk) : (vk.domain.n : Fr r) ≠ 0 := by
  rw [h.size,Nat.cast_pow]
  exact pow_ne_zero _ (by decide)

noncomputable def points (v : Key) (τ : Fr r) := basis v.domain.n v.domain.getOmega τ

theorem setup (h : Grid vk) (τ : Fr r) :
    Setup vk (points vk τ) (Multiplicative.ofAdd τ) := by
  refine ⟨length ..,total h.order h.nonzero τ,?_⟩
  erw [points,linear h.order h.two h.nonzero]
  change ((1 : Nat) : ZMod blsR) • Additive.ofMul (gsmul τ g1zGen) =
    (τ : ZMod blsR) • Additive.ofMul g1zGen
  rw [Nat.cast_one,one_smul]
  rfl

theorem all_powers (h : Grid vk) (τ : Fr r) :
    (List.range vk.domain.n).map (fun i =>
       srsTauCommitment (points vk τ) (vk.domain.getOmega ^ i)) =
    (List.range vk.domain.n).map (fun i => gsmul (τ^i) g1zGen) :=
  List.map_congr_left (fun _ hi => power h.order (List.mem_range.mp hi) h.nonzero τ)

open Production (Shared Downsize monomials)

theorem downsize {leaf outer : DeciderRequest.Model}
    (hs : Production.Shared leaf outer) (hl : Grid leaf.vk) (ho : Grid outer.vk)
    (bl : leaf.srs.gLagrange = points leaf.vk τ)
    (bo : outer.srs.gLagrange = points outer.vk τ) :
    Downsize leaf outer := by
  refine ⟨hs,?_⟩
  rw [monomials,monomials,bl,bo,all_powers hl,all_powers ho,← List.map_take,
    List.take_range,min_eq_left hs.domainLE]

end Seeded


#assert_axioms Seeded.grid [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seeded.Grid.nonzero [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seeded.setup [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seeded.all_powers [propext, Classical.choice, Quot.sound] native []
#assert_axioms Seeded.downsize [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage
