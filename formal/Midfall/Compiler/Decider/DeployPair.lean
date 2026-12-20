import Midfall.Compiler.Decider.DeployCompatibility
import Midfall.Compiler.Decider.DeployScanner

/-! Compatibility for all earlier scope-checked pairs, including raw argument failures. -/

set_option autoImplicit false

namespace Midfall.CheckedGenerator.Decider

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Assumptions

open Midfall.Generator Midfall.Generator.Certified
open Midfall.Yul.Bridge (Dialect Obs)
open Midfall.Yul (PairingProduct)
open Midfall.LoweringV2 (callsOf wordToBytesBE_size)
open YulSemantics.EVM
open Source (Verifier)
open Shell (Pin)

namespace Deploy

variable {pin : Pin} {v : Verifier} {p : Evaluator.Pin} {W : ExecEnv}
  {src args : Bytes} {addr q : U256} {qe : Option U256}

variable {files : Scope.Files} {c : ExternalCalls} {gas : ExternalGas} {res : Result}

theorem run_old (f : Scope.Checked files) :
    Run c gas (Shell.detect files.1) files.1 W args res ↔
      ∃ old, Scope.Lookup.ConstructorRun c gas files.1 W args old ∧ fromPair old = res := by
  obtain ⟨_,hp,H⟩ := Shell.checked_old f
  rw [H.detected,f.constructors]
  exact run_none H hp

theorem evaluate_old (f : Scope.Checked files) :
    evaluate (Shell.detect files.1) files.1 W args =
      (Constructor.evaluate files.1 W args).map fromPair := by
  obtain ⟨_,hp,H⟩ := Shell.checked_old f
  rw [H.detected]
  exact evaluate_none H hp

private theorem installed_id {id : U256} (hp : Source.verifier src = some v)
    (h : Constructor.Run c gas src W args (.installed addr id)) : id = Direct.word v.head.buildId := by
  rw [Constructor.parsed hp,Constructor.Invoke] at h
  cases he : Constructor.admit W args with
  | error bs => rw [he] at h; cases h
  | ok a =>
    rw [he] at h
    obtain ⟨o,_,hf⟩ := h
    unfold Constructor.finish at hf
    split at hf
    · unfold Constructor.bind at hf
      split at hf <;> cases hf
      rfl
    · cases hf
    · cases hf

/-- Although the new deployment result stores only immutables, the
original build ID is uniquely recovered from these same verifier bytes. -/
theorem installed_old (f : Scope.Checked files) (hp : Source.verifier files.1 = some v) :
    Run c gas (Shell.detect files.1) files.1 W args (.deployed addr none) ↔
      Scope.Lookup.ConstructorRun c gas files.1 W args
        (.installed addr (Direct.word v.head.buildId)) := by
  rw [run_old f,f.constructors]
  constructor
  · rintro ⟨old,ho,he⟩
    cases old with
    | revert => cases he
    | installed a id =>
      cases he
      rw [← installed_id hp ho]
      exact ho
  · exact fun h => ⟨_,h,rfl⟩

theorem reverted_old {bs : List UInt8} (f : Scope.Checked files) :
    Run c gas (Shell.detect files.1) files.1 W args (.revert bs) ↔
      Scope.Lookup.ConstructorRun c gas files.1 W args (.revert bs) := by
  rw [run_old f]
  constructor
  · rintro ⟨old,ho,he⟩
    cases old <;> cases he
    exact ho
  · exact fun h => ⟨_,h,rfl⟩

#assert_axioms run_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms evaluate_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms installed_old [propext, Classical.choice, Quot.sound] native []
#assert_axioms reverted_old [propext, Classical.choice, Quot.sound] native []

end Deploy

end Midfall.CheckedGenerator.Decider

