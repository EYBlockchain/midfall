import Midfall.Compiler.Compact.Coherence
import Midfall.Compiler.Decider.Compile

/-! Aggregate specialization of the complete checked decider compiler. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Compact

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Decider (Target Build)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {a : Sums G₁}
  {fuel : Nat} {t : Target} {job : Build}

def attempt (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (a : Sums G₁) (t : Target) (rel : Bool) :
    Option Build := do
  if Decider.admitInput gi t then
    let b ← plan gi a t.mode rel
    Decider.compile fuel gi t b
  else none

theorem attempt_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega)
    (fuel : Nat) (t : Target) (rel : Bool) :
    attempt fuel gi a t rel = Decider.attempt fuel gi t rel := by
  rw [attempt,plan_eq h _ rel]
  rfl

/-- Compile with externally supplied sums. Both the provisional generator
and the final generator use the very same check on the basis. -/
def generate (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (a : Sums G₁) (t : Target) :
    Option Build :=
  if Decider.admitInput gi t then
    Decider.choose t (attempt fuel gi a t) (fun _ =>
      (attempt (Decider.probeFuel gi.cfg.numInstances) (Decider.probeInput gi)
        a (.external (1,1)) false).filter Decider.reusable)
  else none

theorem generate_eq (h : a.Matches gi.srs.gLagrange gi.vk.domain.getOmega)
    (fuel : Nat) (t : Target) : generate fuel gi a t = Decider.generate fuel gi t := by
  rw [generate,funext (attempt_eq h fuel t),attempt_eq (gi := Decider.probeInput gi) h]
  rfl

/-- Disposable public setup with τ = 1 and exactly 2^k basis elements.
The entire caller-supplied setup is replaced. This is for testing only. -/
def testGenerate (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (t : Target) : Option Build :=
  generate fuel (testInput gi) (testSums P.g₁) t

theorem test_generate_eq (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (t : Target) :
    testGenerate fuel gi t = Decider.generate fuel (testInput gi) t :=
  generate_eq (test_input_matches gi) fuel t

/-- Full original basis and setup. The two group sums are computed by
one traversal and supplied to the same validation pipeline. -/
def fullGenerate (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (t : Target) : Option Build :=
  generate fuel gi (summarize gi.srs.gLagrange gi.vk.domain.getOmega) t

theorem full_generate_eq (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (t : Target) :
    fullGenerate fuel gi t = Decider.generate fuel gi t :=
  generate_eq (summarize_ok _ _) fuel t

theorem generate_ok (h : Decider.generate fuel gi t = some job) :
    Release.Coherent gi ∧ ∃ v, Decider.Built fuel gi t job v := by
  obtain ⟨v,hv⟩ := Decider.built h
  exact ⟨coherent hv.engine.toPlan,v,hv⟩

theorem test_generate_ok (h : testGenerate fuel gi t = some job) :
    Decider.generate fuel (testInput gi) t = some job ∧ Release.Coherent (testInput gi) ∧
      ∃ v, Decider.Built fuel (testInput gi) t job v := by
  rw [test_generate_eq] at h
  exact ⟨h,generate_ok h⟩

theorem full_generate_ok (h : fullGenerate fuel gi t = some job) :
    Decider.generate fuel gi t = some job ∧ Release.Coherent gi ∧
      ∃ v, Decider.Built fuel gi t job v := by
  rw [full_generate_eq] at h
  exact ⟨h,generate_ok h⟩

#assert_axioms attempt_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms full_generate_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms test_generate_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms full_generate_ok [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Compact
