import Midfall.Compiler.Decider.Deploy
import Midfall.Compiler.Constructor.Classification

/-! Compatibility of the unpinned constructor with the single-address semantics. -/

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

variable {c : ExternalCalls} {gas : ExternalGas} {res : Result}

/-- The previous result also exposed BUILD_ID. It is a constant in the
verifier header and is not assigned by the constructor. -/
def fromPair : Constructor.Result → Result
  | .installed a _ => .deployed a none
  | .revert bs => .revert bs

theorem bind_none (v : Verifier) (s : EvmState) (a : U256) :
    bind none v s a none = fromPair (Constructor.bind v s a) := by
  unfold bind Constructor.bind
  split <;> rfl

theorem finish_none (v : Verifier) (a : U256) (o : Obs) :
    finish none v a none o = (Constructor.finish v a o).map fromPair := by
  unfold finish Constructor.finish
  cases o.outcome <;> cases o.state.halted with
  | none => first | rfl | exact congrArg some (bind_none _ _ _)
  | some t => rcases t with ⟨r,bs⟩; cases r <;> rfl

/-- Every execution, including exceptional exits, projects to precisely
one of the earlier constructor outcomes with its constant erased. -/
theorem invoke_none (H : Shell.Checked none src v) :
    Invoke c gas none v W args res ↔
      ∃ old, Constructor.Invoke c gas v W args old ∧ fromPair old = res := by
  unfold Invoke Constructor.Invoke
  rw [admit_none]
  cases Constructor.admit W args with
  | error bs =>
    change res = .revert bs ↔ ∃ old, old = .revert bs ∧ fromPair old = res
    simp only [exists_eq_left,fromPair,eq_comm]
  | ok a =>
    change (∃ o, Scope.Lookup.smoke c gas v (entry none W args) o ∧
      finish none v a none o = some res) ↔ _
    constructor
    · rintro ⟨o,hr,hf⟩
      rw [finish_none] at hf
      obtain ⟨old,ho,he⟩ := Option.map_eq_some_iff.mp hf
      exact ⟨old,⟨o,(smoke_iff H).mp hr,ho⟩,he⟩
    · rintro ⟨old,⟨o,hr,ho⟩,rfl⟩
      exact ⟨o,(smoke_iff H).mpr hr,by rw [finish_none,ho]; rfl⟩

theorem run_none (H : Shell.Checked none src v) (hp : Source.verifier src = some v) :
    Run c gas none src W args res ↔
      ∃ old, Constructor.Run c gas src W args old ∧ fromPair old = res := by
  simp only [parsed H,invoke_none H,Constructor.parsed hp]

theorem predict_none (v : Verifier) (W : ExecEnv) (args : Bytes) :
    predict none v W args = fromPair (Constructor.predict v W args) := by
  rw [predict,Constructor.predict,admit_none]
  cases Constructor.admit W args with
  | error bs => rfl
  | ok a =>
    change (if args.size ≤ 3936 then bind none v (Solidity.fresh W Bytes.empty) a none
      else .revert Constructor.badMemory) = _
    split
    · rw [bind_none]
      rfl
    · rfl

theorem evaluate_none (H : Shell.Checked none src v) (hp : Source.verifier src = some v) :
    evaluate none src W args = (Constructor.evaluate src W args).map fromPair := by
  rw [evaluate,Constructor.evaluate,H.parsed,hp,Option.map_some,Option.map_some,predict_none]
  rfl

#assert_axioms invoke_none [propext, Classical.choice, Quot.sound] native []
#assert_axioms run_none [propext, Classical.choice, Quot.sound] native []
#assert_axioms evaluate_none [propext, Classical.choice, Quot.sound] native []

end Deploy

end Midfall.CheckedGenerator.Decider

