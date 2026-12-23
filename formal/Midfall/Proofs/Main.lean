import Midfall.Proofs.Algebra.Main
import Midfall.Proofs.Coverage.Main
import Midfall.Proofs.Text.Stage

/-!
# Midfall.Proofs.Main: the headline theorems about the certified generator

## Purpose
The statements of `Midfall.Statements`, proved for the generator `Midfall.gen`. A reader who wants
to know what is proved reads `Midfall/Statements.lean` and then the types in this file: every
theorem here is one of those statements with `gen` in place of the variable, and has no hypothesis,
unless its docstring says so.

## Main definitions
None.

## Main statements
One theorem for each statement, none with a hypothesis of its own:
* `gen_certified`: **a printed and linked contract returns `true` exactly when the Rust verifier
  accepts**, outside the three excluded events. It is the composition of the next two.
* `gen_lowering`: a printed contract returns `true` exactly when its meaning accepts.
* `gen_everyRunAgrees`: if one run returns `true`, every run that ends does.
* `gen_algebra` (`Proofs/Algebra/Main.lean`): the meaning accepts exactly when the Rust verifier
  accepts.
* `gen_coverage` (`Proofs/Coverage/Main.lean`): the generator succeeds on every supported key.
* `gen_printedText` (`Proofs/Text/Stage.lean`): the printed Solidity texts say what the theorems
  speak of.
* `gen_failureMonotone`: failing precompile calls never turn rejection into acceptance.
* `gen_soundDespiteFailures`: so `true` implies that the Rust verifier accepts, whatever the gas.
* `gen_guardFailsClosed`: in the raised layout, too much memory reserved by solc means `false`.
* `gen_memorySafe`: the main block leaves solc's memory alone.

`gen_algebra`, `gen_coverage` and `gen_printedText` are proved in the files imported here.

## Proof strategy
`gen` ends with `assemble`, which runs every check. Success of `assemble` gives the facts
`GenFacts` for any records (`genFacts_of_assemble`), and the facts give the five statements on the
Yul (`Midfall.Proofs.Lowering.Main`). The planner is never unfolded there. The two other headlines
are compositions (`certifiedGenerator_of`, `soundDespiteFailures_of`).

## Assumptions
None beyond the hypotheses that the statements themselves have.

## Not covered
What `Midfall/Statements.lean` says that no statement covers.

## References
SPEC §2; `docs/SKELETON.md` §2 and §9; `docs/STAGES.md` (the algebra); `docs/COVERAGE.md`.
-/
set_option autoImplicit false

namespace Midfall.Proofs
open Midfall Midfall.Proofs.Lowering

/-- **Every contract of the generator has the facts** that the lowering theorems use. Hypothesis:
    the generator succeeded. The planner's records are not looked at. -/
theorem gen_facts : ∀ H I A, gen H I = .ok A → GenFacts I A := fun _ _ _ h =>
  have ⟨_, _, ha⟩ := gen_ok.mp h
  genFacts_of_assemble ha

/-- **`Lowering` for the certified generator.** If the generator prints a contract, and the contract
    is deployed and linked to its key, then a call returns `true` exactly when it carries no value
    and the meaning of the annotated code accepts. It does not say that accepting is right: that is
    `Algebra`. -/
theorem gen_lowering : Statements.Lowering gen := lowering_of_facts gen_facts

/-- **`EveryRunAgrees` for the certified generator.** If some run of a call returns `true`, then
    every run of that call that ends returns `true`: what `gas()` answers does not change the
    result. -/
theorem gen_everyRunAgrees : Statements.EveryRunAgrees gen := everyRunAgrees_of_facts gen_facts

/-- **`FailureMonotone` for the certified generator.** If a call can return `true` when precompile
    calls may fail, for instance for lack of gas, then it returns `true` when none fails. -/
theorem gen_failureMonotone : Statements.FailureMonotone gen := failureMonotone_of_facts gen_facts

/-- **`GuardFailsClosed` for the certified generator.** In the raised layout, if solc reserved
    memory beyond the layout's base, no call returns `true`. -/
theorem gen_guardFailsClosed : Statements.GuardFailsClosed gen :=
  guardFailsClosed_of_facts gen_facts

/-- **`MemorySafe` for the certified generator.** In a linked deployment the main block neither
    reads nor writes memory between `0x80` and the layout's base. -/
theorem gen_memorySafe : Statements.MemorySafe gen := memorySafe_of_facts gen_facts

/-- **The certified generator.** Take any input on which the generator succeeds, a verifying key and
    SRS that its bytes encode, and any deployment of the two printed contracts in which the verifier
    is linked to its key. If the precompiles compute what their EIPs say, then a call returns `true`
    exactly when it carries no value and the Rust verifier accepts the proof and public inputs that
    its calldata encodes. Excluded are the three events of `Reference.Excluded`. -/
theorem gen_certified : Statements.CertifiedGenerator gen :=
  certifiedGenerator_of gen_lowering Algebra.gen_algebra

/-- **`SoundDespiteFailures` for the certified generator.** If a call returns `true`, whatever its
    gas and whatever memory solc reserved, then the Rust verifier accepts, unless a lookup
    denominator is zero (A1) or two failing pairing checks cancel (A3).
    No bound on the free-memory pointer is assumed. -/
theorem gen_soundDespiteFailures : Statements.SoundDespiteFailures gen :=
  soundDespiteFailures_of gen_failureMonotone gen_certified gen_guardFailsClosed

end Midfall.Proofs
