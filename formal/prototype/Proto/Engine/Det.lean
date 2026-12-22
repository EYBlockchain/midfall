import Proto.Engine.Triple
import YulSemantics.Determinism

/-!
# Proto.Engine.Det: determinism makes one half of `Triple` free

## Purpose
Answers question B of the coordinator: with functional oracles the dialect `YD O` is
deterministic, so "a run exists that ends in `Q`" already implies "every run ends in `Q`".

## Main definitions
None.

## Main statements
* `YD_deterministic`: every built-in of `YD O` has at most one result.
* `execStmts_det`: two runs of the same code from the same start end identically.
* `Triple.of_exists`: the existence half of `Triple` implies the whole `Triple`.

## Proof strategy
`execOf_lawful` (engine, `WpBridge.lean`) says the relational built-in is the graph of the
executable step `execBuiltin`; a graph of a function is single-valued. The vendored
`ExecStmts.det` (`YulSemantics/Determinism.lean`) lifts per-built-in determinism to programs.
`Triple.of_exists` is then two lines: any run equals the witnessed run.

## Assumptions
Only that `O.call` and `O.gas` are functions, which is how `Oracles` is defined (SPEC §2.4).
With a relational call oracle the lemma is false (the earlier project's `twoResponses_nondet`).

## References
SPEC §4 (determinism paragraph); vendored `YulSemantics.Determinism`; `Midfall/Yul/Bridge.lean`
`dialect_deterministic` (re-proved here at the functional dialect in 3 lines rather than copied).
-/
set_option autoImplicit false

namespace Proto
open YulSemantics YulSemantics.EVM Proto.WpBridge

/-- **Every built-in of `YD O` is deterministic.** In plain words: the same operation on the
    same arguments and state has at most one result.
    *Hypotheses:* none beyond `O` being a pair of functions (built into `Oracles`).
    *Does not say:* that a result exists (that is `BO_live`).
    *Used in:* `execStmts_det`. -/
theorem YD_deterministic (O : Oracles) : ∀ op, (YD O).Deterministic op := by
  intro op args st r₁ r₂ h₁ h₂
  -- Both relational results are the one `some` value of the executable step.
  have e₁ := (execOf_lawful (c := O.calls) (g := ExternalGas.ofFun O.gas) (cf := O.call)
    (gf := O.gas) (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) op args st r₁).mp h₁
  have e₂ := (execOf_lawful (c := O.calls) (g := ExternalGas.ofFun O.gas) (cf := O.call)
    (gf := O.gas) (fun _ _ _ => Iff.rfl) (fun _ _ => Iff.rfl) op args st r₂).mp h₂
  exact Option.some.inj (e₁.symm.trans e₂)

/-- **Runs of `YD O` are deterministic.** Two terminating runs of the same statement list from
    the same environment and state end with the same environment, state and outcome.
    *Does not say:* anything about non-terminating code (the big-step relation has no run).
    *Used in:* `Triple.of_exists`. -/
theorem execStmts_det {O : Oracles} {funs : FunEnv (YD O)} {V : VEnv (YD O)} {st : EvmState}
    {code : Block Op} {V₁ st₁ o₁ V₂ st₂ o₂}
    (h₁ : ExecStmts (YD O) funs V st code V₁ st₁ o₁)
    (h₂ : ExecStmts (YD O) funs V st code V₂ st₂ o₂) : V₁ = V₂ ∧ st₁ = st₂ ∧ o₁ = o₂ :=
  ExecStmts.det (YD_deterministic O) h₁ h₂

/-- **Existence implies the whole `Triple`.** If some run of `code` ends in `Q`, then every run
    ends in `Q` (there is only one), so `Triple` holds.
    *Hypotheses:* `h`, a witnessed run ending in `Q`.
    *Does not say:* the converse (the all-runs half alone does not give existence: code that
    never terminates satisfies it vacuously).
    *Consequence for the engine:* the "existence twin" of the loop rule (`loop_exists`) is the half
    to keep; the all-runs loop rule (`allRuns_loop_wp`) could be derived from it. See the report. -/
theorem Triple.of_exists {O : Oracles} {funs : FunEnv (YD O)} {V : VEnv (YD O)} {st : EvmState}
    {code : Block Op} {Q : VEnv (YD O) → EvmState → Outcome → Prop}
    (h : ∃ V' st' o, ExecStmts (YD O) funs V st code V' st' o ∧ Q V' st' o) :
    Triple O funs V st code Q := by
  obtain ⟨V₁, st₁, o₁, hrun, hq⟩ := h
  refine ⟨fun V₂ st₂ o₂ hrun₂ => ?_, ⟨V₁, st₁, o₁, hrun, hq⟩⟩
  obtain ⟨rfl, rfl, rfl⟩ := execStmts_det hrun hrun₂
  exact hq

end Proto
