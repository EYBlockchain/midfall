import Midfall.Compiler.Coverage.VkImage
import Midfall.Compiler.Coverage.Direct

/-! The Direct pool is no larger than the source expressions. Derive the source-runtime size test separately from optional deployment limits. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul
open Release (Pinned.Request)
local instance vkBoundsG1 : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance vkBoundsG2 : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

namespace Vk


variable {i : Inputs} {v : Halo2VerifyingKey} {j k : Nat}
  {cs : ConstraintSystem (Fr r)} {gs : Direct.Gates}

private theorem erase_bound {α : Type} [BEq α] (xs : List α) :
    xs.eraseDups.length ≤ xs.length := by
  suffices aux : ∀ ys, (List.eraseDupsBy.loop (· == ·) xs ys).length ≤ xs.length + ys.length from
    aux []
  induction xs with
  | nil => intro ys; simp [List.eraseDupsBy.loop]
  | cons x xs ih =>
    intro ys
    rw [List.eraseDupsBy.loop]
    split
    · have := ih ys; simp only [List.length_cons]; omega
    · have := ih (x :: ys); simp only [List.length_cons] at *; omega

theorem coefficients_bound {e : Expression (Fr r)} {z : Direct.Expr (Fr r)}
    (h : Direct.lower cs e = some z) : (Direct.coefficients z).length ≤ weight e := by
  induction e generalizing z with
  | constant x =>
    rw [Direct.lower] at h
    cases h
    simp only [Direct.coefficients,weight]
    split <;> simp
  | selector => cases h
  | fixed | advice | «instance» | challenge =>
    rw [Direct.lower] at h
    split_ifs at h <;> cases h <;> simp [Direct.coefficients,weight]
  | negated e ih =>
    rw [Direct.lower] at h
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [Direct.coefficients,weight]
    exact (ih ha).trans (Nat.le_add_left _ _)
  | scaled e x ih =>
    rw [Direct.lower] at h
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    have := ih ha
    rw [Direct.coefficients,Direct.coefficients,weight,List.length_append]
    split <;> simp only [List.length_cons,List.length_nil] <;> omega
  | sum a b iha ihb | product a b iha ihb =>
    rw [Direct.lower] at h
    cases ha : Direct.lower cs a with
    | none => rw [ha] at h; cases h
    | some x =>
      cases hb : Direct.lower cs b with
      | none => rw [ha,hb] at h; cases h
      | some y =>
        rw [ha,hb] at h
        cases h
        have := iha ha
        have := ihb hb
        rw [Direct.coefficients,weight,List.length_append]
        omega

private theorem row_bound {xs : List (Expression (Fr r))} {ys : List (Direct.Expr (Fr r))}
    (h : xs.mapM (Direct.lower cs) = some ys) :
    (ys.flatMap Direct.coefficients).length ≤ (xs.map weight).sum := by
  induction xs generalizing ys with
  | nil => cases h; simp
  | cons e xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨as,has,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (coefficients_bound ha) (ih has)

theorem gate_pool_bound {xs : List (Gate (Fr r))}
    (h : Direct.compileGates cs xs = some gs) :
    (gs.flatMap fun g => Direct.coefficients g.2).length ≤
      ((xs.flatMap fun g => g.polys.toList).map weight).sum := by
  induction xs generalizing gs with
  | nil => cases h; simp
  | cons g xs ih =>
    rw [Direct.compileGates] at h
    obtain ⟨es,he,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rs,hr,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    simp only [List.flatMap_cons,List.flatMap_append,List.length_append,
      List.map_append,List.sum_append,List.flatMap_map]
    exact Nat.add_le_add (row_bound he) (ih hr)

theorem table_bound (hc : Circuit i.vk i.numInstances)
    (h : Direct.compileGates i.vk.cs i.vk.cs.gates.toList = some gs) :
    (Direct.table gs).length ≤ 32768 := by
  obtain ⟨_,hd⟩ := hc.bounded
  have hl := hd.totalWeight
  rw [Direct.table_length,Direct.pool]
  refine (erase_bound _).trans ((gate_pool_bound h).trans ?_)
  simp only [expressions,List.map_append,List.sum_append] at hl
  omega

theorem Shape.runtime (h : Shape i v) (hs : Sections v 31 j k)
    (hc : Circuit i.vk i.numInstances) : v.runtimeLen ≤ 25569 + (j+k)*32 := by
  have hi := (h.length_bounds hs hc).2
  change 1 + v.len ≤ _
  omega

theorem Shape.source (h : Shape i v) (hs : Sections v 31 j k)
    (hc : Circuit i.vk i.numInstances) (bound : j + k ≤ 2^194) :
    v.runtimeLen < 2^200 := by
  have := h.runtime hs hc
  omega

theorem direct_runtime (hc : Circuit i.vk i.numInstances)
    (h : Direct.compileGates i.vk.cs i.vk.cs.gates.toList = some gs) :
    (direct i (Direct.table gs)).runtimeLen ≤ 1074145 := by
  have ht := table_bound hc h
  have hs := (direct_shape i (Direct.table gs)).runtime (direct_sections ..) hc
  omega

theorem direct_source (hc : Circuit i.vk i.numInstances)
    (h : Direct.compileGates i.vk.cs i.vk.cs.gates.toList = some gs) :
    (direct i (Direct.table gs)).runtimeLen < 2^200 :=
  lt_of_le_of_lt (direct_runtime hc h) (by decide)


end Vk

#assert_axioms Vk.coefficients_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.gate_pool_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.table_bound [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Shape.runtime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.Shape.source [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.direct_runtime [propext, Classical.choice, Quot.sound] native []
#assert_axioms Vk.direct_source [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage

