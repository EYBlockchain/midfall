import Midfall.Compiler.Validation

/-!
Partial QVM compiler with typed errors. `compileVm_ok` is the unconditional
generator-validity theorem. `checkVmFiles_iff` binds a caller's two byte
strings to the very same run. Execution of those files is a separate goal.
-/
set_option autoImplicit false

namespace Midfall.CheckedGenerator

open Midfall Midfall.Halo2 Midfall.Generator Midfall.Lowering Midfall.Assumptions
open Midfall.LoweringV2 Midfall.Generator.Certified
open Midfall.Yul

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

open Midfall.LoweringV3

inductive CompileError where
  | unsupportedProfile | inconsistentMetadata | counts | generation (why : Fault)
  | stack | layout | oversizedCall | environment | payload | program

instance : ToString CompileError where
  toString
    | .unsupportedProfile => "unsupported key, field or configuration"
    | .inconsistentMetadata => "feature stamp or delta does not match the selected profile"
    | .counts => "size or count bound failed"
    | .generation (.panic s) => "generator panic at " ++ s
    | .generation (.error _) => "generator error"
    | .stack => "missing VM program or stack bound failed"
    | .layout => "invalid memory layout"
    | .oversizedCall => "call size outside the proved bound"
    | .environment => "domain or pairing parameters do not match"
    | .payload => "VK payload differs from input"
    | .program => "program checks failed or scan budget exhausted"

/-- Pin the emitted feature stamp and the exact spelling of the field literal.
    A permissive numeric parse alone allows extraneous characters. -/
def metadataCheck (gi : GenInput p G₁ G₂ Gₜ) : Bool :=
  decide (gi.features = "truncated-challenges") &&
  decide (gi.frDelta = hashHex gi.E.delta.val) &&
  decide (gi.E.delta.val = Inline.natOfLiteral gi.frDelta)

def callSize (r : Render p G₁ G₂ Gₜ) : Nat :=
  r.plan.proofLayout.proofEnd + 32 + 32 * r.cfg.numInstances

private def requirePass {α : Type} (ok : Bool) (why : CompileError)
    (next : Unit → Except CompileError α) : Except CompileError α :=
  if ok then next () else .error why

private theorem require_iff {α : Type} {x : α} {check : Bool} {err : CompileError}
    {k : Unit → Except CompileError α} :
    requirePass check err k = .ok x ↔ check = true ∧ k () = .ok x := by
  cases check <;> simp [requirePass]

variable [DecidableEq G₂]

def validateVm (fuel : Nat) (gi : GenInput p G₁ G₂ Gₜ) (o : CertOut) :
    Except CompileError CertOut :=
  let r := renderOf gi o
  requirePass (stackCheck o) .stack fun _ =>
  requirePass (layoutCheck r) .layout fun _ =>
  requirePass (decide (callSize r < 2 ^ 36)) .oversizedCall fun _ =>
  requirePass (environmentCheck r) .environment fun _ =>
  requirePass (payloadCheck r) .payload fun _ =>
  requirePass (programChecks fuel r) .program fun _ => .ok o

/-- Run the unmodified generator once. Only its own output may pass. -/
def compileVm (fuel : Nat) (gi : GenInput p G₁ G₂ Gₜ) : Except CompileError CertOut :=
  requirePass (profileCheck gi) .unsupportedProfile fun _ =>
  requirePass (metadataCheck gi) .inconsistentMetadata fun _ =>
  requirePass (countBoundB gi) .counts fun _ =>
  match generate gi with
  | .error e => .error (.generation e)
  | .ok o => validateVm fuel gi o

/-- Characterize exactly what the checker may reject beyond raw generation. -/
def AdmittedVm (fuel : Nat) (gi : GenInput p G₁ G₂ Gₜ) (o : CertOut) : Prop :=
  let r := renderOf gi o
  profileCheck gi = true ∧ metadataCheck gi = true ∧ countBoundB gi = true ∧
  stackCheck o = true ∧ layoutCheck r = true ∧ callSize r < 2 ^ 36 ∧
  environmentCheck r = true ∧ payloadCheck r = true ∧ programChecks fuel r = true

theorem compileVm_iff (fuel : Nat) (gi : GenInput p G₁ G₂ Gₜ) (o : CertOut) :
    compileVm fuel gi = .ok o ↔ Generates gi o ∧ AdmittedVm fuel gi o := by
  unfold compileVm Generates AdmittedVm
  cases hg : generate gi with
  | error e => simp [require_iff]
  | ok x =>
    simp only [validateVm, require_iff, Except.ok.injEq, decide_eq_true_eq]
    constructor
    · rintro ⟨a, b, c, d, e, f, g, h, i, rfl⟩
      exact ⟨rfl, a, b, c, d, e, f, g, h, i⟩
    · rintro ⟨rfl, a, b, c, d, e, f, g, h, i⟩
      exact ⟨a, b, c, d, e, f, g, h, i, rfl⟩

/-- All properties are *conclusions*. In particular the caller need not
    establish the generator's own stack bound, shape, or any codec equation. -/
structure VmPost (gi : GenInput p G₁ G₂ Gₜ) (o : CertOut) : Prop where
  generated : Generates gi o
  valid : ValidV3 (renderOf gi o)
  profile : Shape gi
  counts : CountBound gi
  boundedStack : ∃ b, quotientBuildOf o.out.plan = some b ∧ b.maxStack ≤ b.bytes.size
  small : callSize (renderOf gi o) < 2 ^ 36
  feature : gi.features = "truncated-challenges"
  literal : gi.frDelta = hashHex gi.E.delta.val
  parsed : gi.E.delta.val = Inline.natOfLiteral gi.frDelta
  vmOnly : o.out.model.quotientDirect = none
  wire : WireFacts (renderOf gi o)

theorem compileVm_ok {fuel : Nat} {gi : GenInput p G₁ G₂ Gₜ} {o : CertOut}
    (h : compileVm fuel gi = .ok o) : VmPost gi o := by
  obtain ⟨hg, hi, hm, hc, hs, hl, hsz, he, hk, hp⟩ := (compileVm_iff fuel gi o).mp h
  have hv := valid_of_checks hg hi hl he hk hp
  simp only [metadataCheck, Bool.and_eq_true, decide_eq_true_eq] at hm
  refine ⟨hg, hv, (profileCheck_iff _).mp hi, countBound_of_b hc, ?_, hsz,
    hm.1.1, hm.1.2, hm.2, v3_excludes_direct hv, wireFacts_of_validV3 _ hv⟩
  unfold stackCheck at hs
  cases hb : quotientBuildOf o.out.plan with
  | none => simp [hb] at hs
  | some b => exact ⟨b, rfl, by simpa [hb] using hs⟩

/-- Both arrays are checked with exact byte equality. Verifier first, VK second. -/
def checkVmFiles (fuel : Nat) (gi : GenInput p G₁ G₂ Gₜ) (files : Bytes × Bytes) : Bool :=
  match compileVm fuel gi with
  | .error _ => false
  | .ok o => decide (sources o = files)

theorem checkVmFiles_iff (fuel : Nat) (gi : GenInput p G₁ G₂ Gₜ) (files : Bytes × Bytes) :
    checkVmFiles fuel gi files = true ↔
      ∃ o, compileVm fuel gi = .ok o ∧ VmPost gi o ∧ sources o = files := by
  unfold checkVmFiles
  cases h : compileVm fuel gi with
  | error => simp
  | ok o =>
    simp only [decide_eq_true_eq, Except.ok.injEq]
    exact ⟨fun he => ⟨o, rfl, compileVm_ok h, he⟩, by rintro ⟨_, rfl, _, he⟩; exact he⟩

theorem reject_other_files {fuel : Nat} {gi : GenInput p G₁ G₂ Gₜ}
    {x y : Bytes × Bytes} (h : checkVmFiles fuel gi x = true) (ne : x ≠ y) :
    checkVmFiles fuel gi y = false := by
  obtain ⟨o, hrun, _, rfl⟩ := (checkVmFiles_iff _ _ _).mp h
  simp [checkVmFiles, hrun, ne]

#assert_axioms compileVm_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms compileVm_ok [propext, Classical.choice, Quot.sound] native []
#assert_axioms checkVmFiles_iff [propext, Classical.choice, Quot.sound] native []
#assert_axioms reject_other_files [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator
