import Midfall.Compiler.Ceremony.Projection

/-! Reuse the exact release path after the two generation branches
converge. Public context parameters used in these stages have no
dependence on a group representative. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Ceremony

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Yul (blsR)
open Midfall.Instances Midfall.Generator Midfall.Generator.Certified
open Midfall.LoweringV2

local instance : Module (ZMod r) (Additive G₁z) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G₁z))

local instance : Module (ZMod r) (Additive G2fold) :=
  inferInstanceAs (Module (ZMod blsR) (Additive G2fold))

open Midfall.CheckedGenerator.Release

namespace Input

variable {q : Input} {s : G2fold}

open Solidity (Bundle)

private theorem parser_eq (q : Input) (s : G2fold) (fuel : Nat) (o : CertOut) :
    Parser.check fuel (renderOf q.context o) = Parser.check fuel (renderOf (q.model s) o) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Parser.check,Bool.and_eq_true,Render.pv,
    Render.helpers,Render.slice,renderOf,model]
  exact Iff.rfl

private theorem middle_eq (q : Input) (s : G2fold) (a : Bundle) :
    Middle.check q.context a = Middle.check (q.model s) a := by
  apply Bool.eq_iff_iff.mpr
  simp only [Middle.check,Bool.and_eq_true,
    Render.pv,Render.consts,renderOf,model]
  exact Iff.rfl

private theorem constructor_fit (q : Input) (s : G2fold) (l : Constructor.Layout) :
    decide (l.Fits ∧ Constructor.Aligned q.context) =
      decide (l.Fits ∧ Constructor.Aligned (q.model s)) :=
  decide_eq_decide.mpr Iff.rfl

theorem constructor_eq (q : Input) (s : G2fold) (src : Bytes) :
    Constructor.validate q.context src = Constructor.validate (q.model s) src := by
  unfold Constructor.validate
  cases Source.verifier src with
  | none => rfl
  | some v =>
    dsimp only [Constructor.check]
    cases Constructor.recover v.smoke with
    | none => rfl
    | some l =>
      dsimp only
      rw [constructor_fit q s]

private theorem validate_eq (q : Input) (s : G2fold) (fuel : Nat) :
    Solidity.validateRelease fuel q.context = Solidity.validateRelease fuel (q.model s) := by
  funext a
  unfold Solidity.validateRelease
  dsimp only
  rw [parser_eq q s,middle_eq q s,constructor_eq q s,stamped_files_eq q s]
  rfl

def protectedSource (q : Input) (fuel : Nat) (m : Solidity.Mode) : Option Solidity.Bundle :=
  (q.source fuel m).bind (Solidity.protect q.context)

theorem protected_eq (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat) (m : Solidity.Mode) :
    q.protectedSource fuel m = Solidity.guarded fuel (q.model s) m := by
  unfold protectedSource
  rw [source_eq hτ hs,protect_eq q s]
  rfl

def stamped (q : Input) (fuel : Nat) (m : Solidity.Mode) : Option Solidity.Bundle :=
  (q.protectedSource fuel m).filter (Solidity.verifyStamp q.context)

theorem stamped_eq (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat) (m : Solidity.Mode) :
    q.stamped fuel m = Solidity.stamp fuel (q.model s) m := by
  unfold stamped
  rw [protected_eq hτ hs,verify_eq q s]
  rfl

def release (q : Input) (fuel : Nat) (m : Solidity.Mode) : Option Solidity.Bundle :=
  (q.stamped fuel m).filter (Solidity.validateRelease fuel q.context)

theorem release_eq (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat) (m : Solidity.Mode) :
    q.release fuel m = Solidity.release fuel (q.model s) m := by
  unfold release
  rw [stamped_eq hτ hs,validate_eq q s]
  rfl

/-- Construct the relocatable candidate using exactly the disclosed setup bytes. -/
def relative (q : Input) : Except Fault CertOut :=
  Arithmetic.buildVM q.context q.baseKey (fun _ => q.fingerprint)

theorem relative_eq (hτ : q.Attested) (hs : q.Represents s) :
    q.relative = Arithmetic.generate (q.model s) := by
  unfold relative
  have hk : q.baseKey = fun m => generateBaseVk (q.model s).codecs (buildInputsOf (q.model s) m) :=
    funext (baseKey_eq hτ hs)
  have hf : (fun _ : ConstraintSystemMeta => q.fingerprint) =
      fun m => srsFingerprint (q.model s).codecs (buildInputsOf (q.model s) m) :=
    funext (fingerprint_eq hs)
  rw [hk,hf]
  rfl

def relativeCheck (q : Input) (o : CertOut) : Bool :=
  let gi := q.context
  let z := renderOf gi o
  (profileCheck gi && metadataCheck gi && environmentCheck z && q.checkPayload o &&
    layoutCheck z && wireCheck z && decide (callSize z < 2^36)) &&
    Arithmetic.counts gi o && stackCheck o && Vm.validate gi.vk (Arithmetic.relative o.out.plan)

theorem relativeCheck_eq (hs : q.Represents s) :
    q.relativeCheck = Arithmetic.check (q.model s) := by
  funext o
  unfold relativeCheck
  dsimp only
  rw [checkPayload_eq hs,environment_eq q s]
  rfl

def alternative (q : Input) : Option Solidity.Artifact := do
  let o ← q.relative.toOption.filter q.relativeCheck
  let a := Solidity.Artifact.qvm o
  if decide (Solidity.consistent q.context a) && Source.check a.output (Solidity.target q.context a)
  then some a else none

theorem alternative_eq (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat) :
    q.alternative = Solidity.compile fuel (q.model s) .qvm true := by
  unfold alternative
  rw [relative_eq hτ hs,relativeCheck_eq hs]
  unfold Solidity.compile Solidity.build
  simp only [ite_true,Arithmetic.checked,Option.bind_eq_bind,Option.bind_map]
  rfl

def structured (q : Input) : Option Solidity.Artifact := do
  let o ← q.runDirect true
  let fs ← Direct.parse o.build
  let a := Solidity.Artifact.direct o fs
  if decide (Solidity.consistent q.context a) && Source.check a.output (Solidity.target q.context a)
  then some a else none

theorem structured_eq (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat) :
    q.structured = Solidity.compile fuel (q.model s) .direct true := by
  unfold structured
  rw [runDirect_eq hτ hs true]
  unfold Solidity.compile Solidity.build
  simp only [Option.bind_eq_bind]
  cases Direct.compile (q.model s) true with
  | none => rfl
  | some o =>
    simp only [Option.bind_some]
    cases Direct.parse o.build <;> rfl

def retry (q : Input) : Solidity.Mode → Option Solidity.Artifact
  | .qvm => q.alternative
  | .direct => q.structured

theorem retry_eq (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat) (m : Solidity.Mode) :
    q.retry m = Solidity.compile fuel (q.model s) m true := by
  cases m
  · exact alternative_eq hτ hs fuel
  · exact structured_eq hτ hs fuel

def fallback (q : Input) (fuel : Nat) (m : Solidity.Mode) : Option Bundle :=
  ((((q.retry m).bind (Solidity.protect q.context)).filter (Solidity.verifyStamp q.context)).filter
    (Solidity.validateRelease fuel q.context)).filter (Release.releaseGate fuel q.context)

theorem fallback_eq (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat) (m : Solidity.Mode) :
    q.fallback fuel m = Release.attempt fuel (q.model s) m true := by
  unfold fallback
  rw [retry_eq hτ hs fuel m,protect_eq q s,verify_eq q s,validate_eq q s]
  rfl

def selected (q : Input) (fuel : Nat) (m : Solidity.Mode) : Option Bundle :=
  match (q.release fuel m).filter (Release.releaseGate fuel q.context) with
  | some b => some b
  | none => q.fallback fuel m

theorem selected_eq (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat) (m : Solidity.Mode) :
    q.selected fuel m = Release.select fuel (q.model s) m := by
  unfold selected Release.select
  rw [release_eq hτ hs,fallback_eq hτ hs]
  cases m <;> rfl

/-- Conditional on the result of the public pairing frame. This runs
every compiler check. It does not run a pairing implementation. -/
def compile (q : Input) (fuel : Nat) (m : Solidity.Mode) : Option Artifact :=
  if Release.admissible q.context then
    (q.selected fuel m).map (Release.output q.context)
  else none

theorem compile_eq (hτ : q.Attested) (hs : q.Represents s) (fuel : Nat) (m : Solidity.Mode) :
    q.compile fuel m = Release.compile fuel (q.model s) m := by
  unfold compile
  rw [selected_eq hτ hs]
  rfl

end Input

#assert_axioms Input.protected_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.stamped_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.release_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.relative_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.relativeCheck_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.alternative_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.structured_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.retry_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.fallback_eq [propext, Classical.choice, Quot.sound] native []
#assert_axioms Input.selected_eq [propext, Classical.choice, Quot.sound] native []

#assert_axioms Input.compile_eq [propext, Classical.choice, Quot.sound] native []

end Midfall.CheckedGenerator.Ceremony

