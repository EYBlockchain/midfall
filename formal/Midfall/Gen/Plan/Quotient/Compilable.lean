import Midfall.Gen.Plan.Quotient.Program

/-!
# Midfall.Gen.Plan.Quotient.Compilable: for which circuits the quotient compiler succeeds

## Purpose
The quotient compiler (`compile`) turns the gates of a circuit into a program for the interpreter in
the contract. It can fail, and it refuses what is not proved. This file states a condition under
which it does neither, for the hypotheses of the generator's coverage theorem (`Supported`,
`docs/SKELETON.md` §6: conjuncts `selectorRange`, `constSlots`, `provedForms`). The condition is a
test that can be run on a key. It does not run the compiler on the circuit: it looks at one gate at
a time, and at numbers. Layer 3 (`Gen`) of SPEC §5.3.

## Main definitions
* `CInstr.proved`: the interpreter has the instruction, and it is proved.
* `provedForm`, `constsOf`: one gate, compiled alone.
* `inCode`: the gates that are evaluated by the program.
* `compilable`: **the condition.**

## Main statements
None here. `Midfall/Proofs/Quotient/Total.lean`: `compile_total` (under the condition `compile`
succeeds) and `compilable_wf` (and the program passes the interpreter's test `Qvm.wf`).

## Proof strategy
Not applicable.

## Assumptions
None.

## Not covered
* The condition is sufficient, not necessary. It counts the constants of the gates *compiled alone*.
  Next to the bound of 256, a gate in the program can be compiled in another way than alone.
* The addresses `L` are an argument: the condition is about a circuit with its memory layout.
  Whether it can be evaluated on one layout for all is not proved; see condition (b) in
  `Midfall/Gen/Plan/Quotient/Parts.lean`.

## References
`docs/SKELETON.md` §6, §8.3; `docs/quotient-compiler-inventory.md` §10.5; PLAN §3 decision 65. The
Rust generator has no such function: it panics where `compile` returns an error.
-/
set_option autoImplicit false

namespace Midfall.Gen.Quotient
open YulSemantics.EVM (U256)
open Midfall.Ir.Qvm Midfall.Halo2

/-- **The instruction is proved**: the compiler does not refuse it, and the interpreter has it. -/
def CInstr.proved (i : CInstr) : Bool := (refusal i).isNone && i.toQ.isSome

section
variable {p : ℕ}

/-- **The expression, compiled alone, uses proved instructions only**: from an empty table of
    constants the emission and the compaction succeed, and every instruction is proved. An address
    of more than two bytes also makes this false: it needs an instruction that is refused. -/
def provedForm (e : QExpr (Fr p)) : Bool :=
  match emitC (emitFuel e) e [] with
  | .error _ => false
  | .ok (c, _) => match compact c with
    | .error _ => false
    | .ok d => d.all CInstr.proved

/-- **The constants of an expression compiled alone**, each once. -/
def constsOf (e : QExpr (Fr p)) : List U256 :=
  match emitC (emitFuel e) e [] with
  | .error _ => []
  | .ok (_, T) => T

/-- **The gates that the program evaluates**: not those before the loop, and not the native ones. -/
def inCode (forms : List Form) (gates : List (GateId p)) : List (GateId p) :=
  ((forms.zip gates).filter fun x => decide (x.1 = .bytecode)).map (·.2)

/-- **The quotient compiler succeeds on this circuit.** A test, to be read as the conjunction of the
    following conditions. `cs` is the constraint system, `deg` its degree, `L` gives the addresses
    of the evaluations, `forms` says how each gate is evaluated: before the interpreter's loop
    (inline), by generated code that the loop calls (native), or by the program (bytecode).

    1. *The gates can be read.* Every query in a gate has a number that belongs to its column and
       rotation, and an address; every simple selector is a fixed column of the key.
    2. *The other identities can be counted.* The degree is at least 3, and the inputs of every
       lookup can be cut into chunks. (The Reference verifier's function for this, `numChunks`,
       fails when all inputs are constants, or when one has a higher degree than fits a chunk.)
    3. *There is one form for each gate*, and the inline gates come first. This holds for the forms
       that the generator chooses (`formsOf_ok`).
    4. *At most 256 simple selectors*, because the program names a selector with one byte. (The
       recorded circuits have at most 22.)
    5. *At most 65,536 identities in all*, because the program names a distance between two
       identities with two bytes. (The recorded circuits have at most 58.)
    6. *Every gate in the program has a simple selector.* The instruction for a gate without one
       (`fold_main`) is not proved. Of the recorded circuits only `ethereum-signature` has such a
       gate; the planner refuses that key in any case, for another reason (`PlanError.countsAgree`).
    7. *Every gate in the program, compiled alone, uses proved instructions only.* This is where a
       new kind of gate would be refused.
    8. *The gates in the program have together at most 256 different constants*, because the program
       names a constant with one byte. (The recorded circuits have at most 178, `ivc-decider`.)

    Used as a hypothesis of `compile_total` and `compilable_wf`. -/
def compilable (cs : ConstraintSystem (Fr p)) (deg : Nat) (L : QLayout) (forms : List Form) :
    Bool :=
  match gateIds cs L, countsOf cs deg with
  | .ok gates, .ok n =>
      decide (gates.length = forms.length) && inlineFirst forms &&
      decide ((selectorCols cs).length ≤ 256) && decide (gates.length + n.total ≤ 65536) &&
      (inCode forms gates).all (fun g => decide (g.target ≠ .main) && provedForm g.expr) &&
      decide (((inCode forms gates).flatMap fun g => constsOf g.expr).toFinset.card ≤ 256)
  | _, _ => false

end

end Midfall.Gen.Quotient
