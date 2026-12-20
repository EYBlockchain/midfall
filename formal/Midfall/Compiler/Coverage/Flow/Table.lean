import Midfall.Compiler.Coverage.Flow.Model

/-! A shared contract constant table for inlining the transcript and Lagrange stages. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Coverage.Flow

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified Midfall.Yul Midfall.Instances
open YulSemantics.EVM
open GenAst
open Direct (word)
open Vm.Execution (Opcode Expr Stmt Block Code)
open Midfall.CheckedGenerator.Parser

set_option maxRecDepth 8192
set_option maxHeartbeats 850000


open Solidity (Parameters Artifact directTable)
open Source (Table)

def lower (x : String) : Bool := x.toList.head?.any Char.isLower

abbrev Upper (cs : Table) : Prop := cs.all (fun p => !lower p.1) = true

variable {cs : Table} {pv : PlanView} {m : Model} {ar : Artifact}

theorem upper_append (xs ys : Table) : Upper (xs ++ ys) ↔ Upper xs ∧ Upper ys := by
  simp only [Upper,List.all_append,Bool.and_eq_true]

theorem upper_expected (pv : PlanView) (m : Model) : Upper (LoweringV3.expectedConsts pv m) := by
  simp only [LoweringV3.expectedConsts,upper_append]
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · split <;> (rw [Upper]; kernel_rfl)
  · split <;> (rw [Upper]; kernel_rfl)
  · (rw [Upper]; kernel_rfl)
  · split <;> (rw [Upper]; kernel_rfl)
  · (rw [Upper]; kernel_rfl)

theorem upper_extra (ar : Artifact) : Upper ar.extra := by
  cases ar with
  | qvm _ => rfl
  | direct o _ =>
    rw [Artifact.extra,directTable,upper_append,upper_append]
    refine ⟨⟨by (rw [Upper]; kernel_rfl),?_⟩,?_⟩
    · simp only [Upper,List.all_map,List.all_eq_true]
      intro i _
      change (!lower ("YP_" ++ toString i)) = true
      rw [lower,String.toList_append]
      rfl
    · simp only [Upper,List.all_map,List.all_eq_true]
      intro i _
      change (!lower ("Q_BUCKET_" ++ toString i)) = true
      rw [lower,String.toList_append]
      rfl

theorem upper (h : Parameters pv m ar.extra) : Upper (constTableOf m) := by
  rw [h.1,upper_append]
  exact ⟨upper_expected _ _,upper_extra _⟩

theorem Upper.not_mem (h : Upper cs) {x : String} (hx : lower x = true) :
    x ∉ cs.map Prod.fst := by
  intro hp
  obtain ⟨p,hproven,rfl⟩ := List.mem_map.mp hp
  have he := List.all_eq_true.mp h p hproven
  simp only [hx,Bool.not_true] at he
  contradiction

theorem Upper.none (h : Upper cs) {x : String} (hx : lower x = true) :
    cs.lookup x = none := by
  apply List.lookup_eq_none_iff.mpr
  intro p hp
  have hn := h.not_mem hx
  simpa using (show x ≠ p.1 from fun he => hn (List.mem_map.mpr ⟨p,hp,he.symm⟩))

def shared (pv : PlanView) (m : Model) : Table :=
  LoweringV3.expectedConsts pv {m with expectedVkCodehash := none, quotientExternal := none, expectedHasAccumulator := false}

def ordinary (x : String) : Prop :=
  x ≠ "EXPECTED_VK_PAYLOAD_LENGTH" ∧ x ≠ "EXPECTED_VK_LENGTH" ∧
  x ≠ "EXPECTED_VK_CODEHASH_WORD" ∧ x ≠ "EXPECTED_QUOTIENT_LENGTH" ∧
  x ≠ "EXPECTED_QUOTIENT_CODEHASH_WORD" ∧ x ≠ "ACC_RHS_MSM_GAS"

instance (x : String) : Decidable (ordinary x) := by unfold ordinary; infer_instance

theorem lookup_shared {x : String} (hx : ordinary x) :
    (LoweringV3.expectedConsts pv m).lookup x = (shared pv m).lookup x := by
  simp only [shared,LoweringV3.expectedConsts,List.lookup_append]
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hx
  split <;> split <;> split <;> simp [List.lookup,beq_eq_false_iff_ne.mpr h1,
    beq_eq_false_iff_ne.mpr h2,
    beq_eq_false_iff_ne.mpr h3,
    beq_eq_false_iff_ne.mpr h4,
    beq_eq_false_iff_ne.mpr h5,
    beq_eq_false_iff_ne.mpr h6]

theorem get_shared {x : String} {v : Nat} {extra : Table}
    (h : Parameters pv m extra) (hx : ordinary x) (he : (shared pv m).lookup x = some v) :
    (constTableOf m).lookup x = some v := h.lookup ((lookup_shared hx).trans he)

#assert_axioms upper [propext, Classical.choice, Quot.sound] native []
#assert_axioms get_shared [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Coverage.Flow
