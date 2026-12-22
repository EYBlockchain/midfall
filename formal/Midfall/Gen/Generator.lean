import Midfall.Gen.Assemble
import Midfall.Gen.Plan.Build

/-!
# Midfall.Gen.Generator: the certified generator

## Purpose
The whole generator as one function, `Midfall.gen`: from a verifying key and the options of the
Rust generator to the two contracts. The theorems of `Midfall.Statements` are proved about this
function (`Midfall.Proofs.Main`). Layer 3 (`Gen`) of SPEC §5.3.

## Main definitions
* `BuildError.toGen`: the planner's reason for a refusal, in words.
* `Midfall.gen`: **the certified generator.**

## How it works
1. `Plan.build` computes three records from the key: what the main assembly block, the text around
   it and the key contract are printed from. Nothing proved depends on *how* it computes them.
2. `assemble` makes from the records the annotated code, the memory map and the two texts, and runs
   every check that the theorems rely on. If a check fails there is no contract.

So a mistake in step 1 can have two effects only: the generator refuses a key (`Coverage` says it
does not, for supported keys), or the contract computes the wrong thing (`Algebra` says it does
not). It cannot make a printed contract behave otherwise than its annotated code says
(`Lowering`).

## Main statements
None (a definition). See `Midfall.Proofs.Main`.

## Proof strategy
Not applicable.

## Assumptions
None. The hash is a parameter: the contracts contain the hash of the key contract's code and of the
quotient's certificate, both made with it. To get the contracts that are deployed, give Keccak-256
(`Midfall.Halo2.keccak256`).

## Not covered
Byte identity with the Rust generator is tested on every recorded key and is not a theorem
(`test/corpus/StageCheck.lean`; PLAN §3 decision 61).

## References
SPEC §2.1, §5.3; `docs/SKELETON.md` §9, tasks G1 and G2; PLAN §3 decisions 84 and 85. Rust:
`proofs/solidity-verifier/src/lib.rs` at the pin `33281c58` (`SolidityGenerator::render`).
-/
set_option autoImplicit false

namespace Midfall
open Midfall.Gen Midfall.Spec

/-- The planner's reason for a refusal, in words: the name of the case and its data. -/
def Gen.BuildError.toGen (e : BuildError) : GenError := ⟨s!"planner: {(repr e).pretty}"⟩

/-- **The certified generator**: the planner, then the checks. `H` is the hash (Keccak-256 in the
    deployed contracts), `I` the verifying key and the options. The result is the two texts with
    the annotated code they were printed from, or the reason why there is no contract. -/
def gen : Generator := fun H I =>
  match Plan.build H I with
  | .error e => .error e.toGen
  | .ok A => assemble I A.main A.shell A.key

/-- **What success of the generator is**: the planner returned records, and the last stage accepted
    them. The one fact about `gen` that the proofs unfold. -/
theorem gen_ok {H : Halo2.Hash} {I : GenInput} {A : Artifacts} :
    gen H I = .ok A ↔
      ∃ R, Plan.build H I = .ok R ∧ assemble I R.main R.shell R.key = .ok A := by
  unfold gen
  cases Plan.build H I with
  | error e => simp
  | ok R => simp

end Midfall
