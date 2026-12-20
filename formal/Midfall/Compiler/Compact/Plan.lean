import Midfall.Compiler.Compact.Generate
import Midfall.Compiler.Decider.Assemble

/-! Compact aggregate specialization of the decider's planning stage.
Test plans replace the SRS with the documented public vector. Full plans
compute both sums in one pass over the original input. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compact

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {a : Sums G₁}

open Solidity (Mode Artifact Bundle)

def lower (gi : GenInput r G₁ G₂ Gₜ) (a : Sums G₁) (m : Mode) (rel : Bool := false) : Option Artifact :=
  match m with
  | .qvm => (if rel then arithmetic gi a else vm gi a).toOption.map Artifact.qvm
  | .direct => do
    let o ← (direct gi a rel).toOption
    let fs ← Direct.parse o.build
    if decide (Direct.Specific o) then some (.direct o fs) else none

theorem lower_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega) (m : Mode) (rel : Bool := false) :
    lower gi a m rel = Decider.lower gi m rel := by
  cases m with
  | qvm => rw [lower,vm_eq h,arithmetic_eq h]; rfl
  | direct => rw [lower,direct_eq h rel]; rfl

def plan (gi : GenInput r G₁ G₂ Gₜ) (a : Sums G₁) (m : Mode) (rel : Bool := false) : Option Bundle := do
  let art ← lower gi a m rel
  let b ← Decider.assemble gi art
  if Decider.fits gi art then some b else none

theorem plan_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega) (m : Mode) (rel : Bool := false) :
    plan gi a m rel = Decider.plan gi m rel := by
  rw [plan,lower_eq h m rel]
  rfl

def testPlan (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) :=
  plan (testInput gi) (testSums P.g₁) m

theorem test_plan_eq (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) :
    testPlan gi m = Decider.plan (testInput gi) m :=
  plan_eq (test_input_matches gi) m

def fullPlan (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) :=
  plan gi (summarize gi.srs.gLagrange gi.vk.domain.getOmega) m

theorem full_plan_eq (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) :
    fullPlan gi m = Decider.plan gi m :=
  plan_eq (summarize_ok _ _) m

#assert_axioms lower_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms plan_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_plan_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms full_plan_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compact
