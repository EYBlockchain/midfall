import Midfall.Compiler.Agreement
import Midfall.Compiler.Scope.Check
import Midfall.Compiler.Permissions.Check

/-! Public source compiler, paired compilation and exact byte consumer. -/
set_option autoImplicit false

namespace Midfall.CheckedGenerator.Release

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul YulSemantics.EVM
open Solidity (Mode Bundle Released Context Run Yes No Exact SourceYes fresh Native)
open Midfall.Yul.Bridge (Obs)

variable {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
  [DecidableEq G₂]
variable {gi : GenInput r G₁ G₂ Gₜ} {m : Mode} {fuel : Nat} {b : Bundle}


abbrev Files := Bytes × Bytes

/-- Only `files` is executable output. The bundle is evidence for the
particular plan, quotient lowering and checks used in this run. -/
structure Artifact where
  bundle : Bundle
  files : Files

def Artifact.out (a : Artifact) := a.bundle.base.output

def Artifact.render (gi : GenInput r G₁ G₂ Gₜ) (a : Artifact) := renderOf gi a.out

def Artifact.withFiles (a : Artifact) (files : Files) : Artifact := { a with files }

def output (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Artifact := ⟨b,b.stamped gi⟩

/-- Enforce a complete domain basis and run the count bounds on the
unmodified protocol metadata. Neither test uses a QVM payload for Direct. -/
def admissible (gi : GenInput r G₁ G₂ Gₜ) : Bool :=
  profileCheck gi && metadataCheck gi &&
    decide (gi.srs.gLagrange.length = gi.vk.domain.n) &&
    match rawMetaOf gi with
    | some raw => metaCountsBoundB raw
    | none => false

def limits (b : Bundle) : Bool := decide (b.base.output.out.plan.vk.len < 2 ^ 200)

/-- In addition to the plan bounds check the spelling and binding of
every declaration and instruction in the exact two files we release. -/
def releaseGate (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (b : Bundle) : Bool :=
  let files := b.stamped gi
  limits b && (Scope.check files &&
    Permissions.check fuel b.base.output.out.plan.vk.runtimeBytes files.1)

def attempt (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (relative : Bool) :
    Option Bundle :=
  (Solidity.release fuel gi m relative).filter (releaseGate fuel gi)

/-- Preserve every successful ordinary release. On refusal, retry with
relocatable QVM operands or the typed Direct family compiler. -/
def relocated (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) : Bool :=
  (attempt fuel gi m false).isNone

def select (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) : Option Bundle :=
  match attempt fuel gi m false with
  | some b => some b
  | none => attempt fuel gi m true

theorem select_eq : select fuel gi m = attempt fuel gi m (relocated fuel gi m) := by
  unfold select relocated
  cases h : attempt fuel gi m false <;> cases m <;> simp [h]

theorem retained (h : attempt fuel gi m false = some b) :
    select fuel gi m = some b := by rw [select,h]

theorem total_of_relative (h : attempt fuel gi m true = some b) :
    ∃ k, select fuel gi m = some k := by
  unfold select
  split
  · exact ⟨_,rfl⟩
  · exact ⟨b,h⟩

/-- Refusal carries no artifact. A successful run binds the actual
repaired verifier file and the separate verifying key, in that order. -/
def compile (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) : Option Artifact :=
  if admissible gi then
    (select fuel gi m).map (output gi)
  else none

def compilePair (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) : Option (Artifact × Artifact) := do
  let x ← compile fuel gi .qvm
  let y ← compile fuel gi .direct
  return (x,y)

/-- Recompute and compare the entire byte strings, including all comments. -/
def checkFiles (fuel : Nat) (gi : GenInput r G₁ G₂ Gₜ) (m : Mode) (files : Files) : Bool :=
  match compile fuel gi m with
  | none => false
  | some a => decide (a.files = files)

variable {a x y : Artifact} {files : Files}

theorem compile_iff : compile fuel gi m = some a ↔
    admissible gi = true ∧ ∃ b, Solidity.release fuel gi m (relocated fuel gi m) = some b ∧
      releaseGate fuel gi b = true ∧ output gi b = a := by
  simp only [compile,select_eq,attempt,ite_eq_iff,Option.map_eq_some_iff,Option.filter_eq_some_iff]
  simp [and_assoc]

theorem compilePair_iff : compilePair fuel gi = some (x,y) ↔
    compile fuel gi .qvm = some x ∧ compile fuel gi .direct = some y := by
  simp [compilePair,Option.bind_eq_some_iff]

theorem identity : checkFiles fuel gi m files = true ↔
    ∃ a, compile fuel gi m = some a ∧ a.files = files := by
  unfold checkFiles
  cases h : compile fuel gi m <;> simp

/-- A different file pair cannot reuse a successful check, even if a
further compiler or a parser identifies the two. -/
theorem exact_files (h : compile fuel gi m = some a) :
    checkFiles fuel gi m files = true ↔ files = a.files := by
  simp [checkFiles,h,eq_comm]

theorem tamper (h : checkFiles fuel gi m files = true) {f : Files} (hne : files ≠ f) :
    checkFiles fuel gi m f = false := by
  obtain ⟨a,ha,rfl⟩ := identity.mp h
  exact Bool.eq_false_iff.mpr fun hf => hne ((exact_files ha).mp hf).symm

theorem released (h : compile fuel gi m = some a) :
    Released fuel gi m a.bundle ∧ a.files = a.bundle.stamped gi := by
  obtain ⟨_,b,hb,_,rfl⟩ := compile_iff.mp h
  exact ⟨Solidity.release_sound hb,rfl⟩

theorem grammar (h : compile fuel gi m = some a) : Scope.Checked a.files := by
  obtain ⟨_,b,_,hs,rfl⟩ := compile_iff.mp h
  exact Scope.sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).2).1

theorem permissions (h : compile fuel gi m = some a) :
    Permissions.Checked a.out.out.plan.vk.runtimeBytes a.files.1 := by
  obtain ⟨_,b,_,hs,rfl⟩ := compile_iff.mp h
  exact Permissions.check_sound (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hs).2).2

theorem layout (h : compile fuel gi m = some a) :
    Solidity.callLayout gi = some a.out.out.plan.proofLayout :=
  (released h).1.source.layout

theorem common_layout {budget : Nat}
    (hx : compile fuel gi .qvm = some x) (hy : compile budget gi .direct = some y) :
    SameInterface (x.render gi) (y.render gi) :=
  (released hx).1.source.interface (released hy).1.source


#assert_axioms select_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms retained [propext, Classical.choice, Quot.sound] native []
#assert_axioms total_of_relative [propext, Classical.choice, Quot.sound] native []
#assert_axioms compile_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms compilePair_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms identity [propext, Classical.choice, Quot.sound] native []
#assert_axioms exact_files [propext, Classical.choice, Quot.sound] native []
#assert_axioms tamper [propext, Classical.choice, Quot.sound] native []
#assert_axioms released [propext, Classical.choice, Quot.sound] native []
#assert_axioms grammar [propext, Classical.choice, Quot.sound] native []
#assert_axioms permissions [propext, Classical.choice, Quot.sound] native []
#assert_axioms layout [propext, Classical.choice, Quot.sound] native []
#assert_axioms common_layout [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Release
