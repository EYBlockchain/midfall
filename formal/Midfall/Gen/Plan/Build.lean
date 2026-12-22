import Midfall.Gen.Assemble
import Midfall.Gen.Plan.Direct.Parts
import Midfall.Gen.Plan.Key
import Midfall.Gen.Plan.Quotient.Certificate

/-!
# Midfall.Gen.Plan.Build: from the key to both contracts

## Purpose
The whole planner as one function. It takes the generator's input and returns the records from which
the two contracts are printed: the main block, the text around it, and the key contract. Layer 3
(`Gen`) of SPEC §5.3.

## Main definitions
* `BuildError`: why there is no contract.
* `Plan.quotientMap`, `Plan.keyRest`: what the quotient's planner takes, from a plan (the addresses,
  `Plan.qWords`, are in `Quotient/Parts.lean`).
* `Plan.withSizes`, `Plan.compile`, `Plan.contracts`: the steps; `Plan.compiled`, `Plan.complete`:
  several steps together. `CompiledQuotient`: the result of `Plan.compile`.
* `Contracts`, `Plan.build`: **the contracts of an input.**
* `Contracts.verifierLines`, `Contracts.keyLines`: the two texts, line by line.

## The order of the steps
The verifier's addresses depend on the length of the key's payload, the payload contains the
quotient's program, and the program contains addresses. The circle is cut once:

1. the plan with an empty program (`Plan.of`, all sizes 0): every list of the key, every refusal,
   and a memory map in which the evaluations have the right distances from each other;
2. the quotient compiled with these addresses, for its four sizes only (`Plan.withSizes`);
3. the plan with these sizes: the final memory map;
4. the quotient compiled again, with the final addresses (`Plan.compile`). The program gives the
   hash of its certificate, a word of the key's header; the header is part of the interpreter's
   configuration, which comes last. The program does not depend on the configuration. It is an error
   if the regions of the configuration are not those of the map;
5. the key contract with this program, and the hash of its code. It is an error if the program has
   not the sizes of step 2;
6. the main block and the text around it, which contain that hash.

Why step 4 gives the sizes of step 2 is explained in `Midfall.Gen.Plan.Quotient.Parts`: between the
two, all evaluations and challenges move by the same number of bytes. The same reason covers the
raised layout. Nothing here relies on it: the two errors are the check.

## Main statements
None (definitions only).

## Proof strategy
Not applicable. For later: `Plan.build H I = .ok A` gives each step's equation, in particular the
two checks, so that a theorem on the result needs no fact about the first compilation.

## Assumptions
None.

## Not covered
* The code is not checked here: that is the next and last stage, `Midfall.Gen.assemble`, which takes
  the three records.
* An accumulator with scalars for fixed bases is refused for now (PLAN §3 decision 81). The check of
  the main block would reject such a contract, which is right all the same: see
  `PlanError.accumulatorTail`.

## References
`proofs/solidity-verifier/src/lowering` at the pin `33281c58`: `vk.rs:36-160`, `266-300`,
`395-425`; `plan.rs`; `artifacts.rs:100-330`. SPEC §2.1, §9.1; `docs/SKELETON.md` §7.2, §9.2.
-/
set_option autoImplicit false

namespace Midfall.Gen
open YulSemantics.EVM (U256)
open Midfall.Halo2 Midfall.Spec Midfall.Assumptions Midfall.Ir Midfall.Ir.Qvm

/-- **Why there is no contract.** -/
inductive BuildError
  /-- The key is refused. -/
  | plan (e : PlanError)
  /-- The quotient's compiler fails. -/
  | quotient (e : Quotient.CError)
  /-- The key contract cannot be made. -/
  | key (reason : String)
  deriving Repr

namespace Plan

variable (p : Plan)

/-! ### What the quotient's planner takes -/

/-- **The regions of the main block** (`LayoutPlan.mainMap`) **and the words that the quotient reads
    by name.** -/
def quotientMap : Quotient.QuotientMap :=
  let m := p.layout
  { m.mainMap with
    theta := m.slot .theta
    beta := m.slot .beta
    gamma := m.slot .gamma
    x := m.slot .x
    l0 := m.slot .l0
    lLast := m.slot .lLast
    lBlind := m.slot .lBlind
    pow5 := true
    tau := m.slot .trash
    y := m.slot .y
    quotEval := m.slot .quotientEval }

/-- **The key's payload around the quotient's part**: the header and the commitments. -/
def keyRest (certHash : Nat) : Quotient.KeyWords where
  head := (p.headerWords certHash).map (BitVec.ofNat 256)
  tail := (p.input.vk.fixedCommitments ++ p.input.vk.permutation.commitments).flatMap (·.data)

/-! ### The steps -/

/-- **The plan with the sizes of its own quotient**: the program is compiled for its sizes, with the
    addresses that `p` has. No refusal of `Plan.of` depends on the sizes, so none is repeated. -/
def withSizes : Except Quotient.CError Plan := do
  let vk := p.input.vk
  .ok { p with quotient := ← Quotient.quotientSizes vk.cs vk.csDegree p.qWords }

end Plan

/-- **The compiled quotient and the hash of its certificate**, a word of the key's header. -/
structure CompiledQuotient extends Quotient.QuotientParts r where
  /-- `QUOTIENT_CERTIFICATE_HASH`. -/
  certHash : Nat

namespace Plan

variable (p : Plan)

/-- **The quotient at the addresses of the plan**: the program; from it the hash of the certificate,
    which completes the key's header; then the rest, for which the header must be known. -/
def compile (H : Hash) : Except Quotient.CError CompiledQuotient := do
  let vk := p.input.vk
  let c ← Quotient.quotientProgram vk.cs vk.csDegree p.qWords
  let certHash ← Quotient.certificateHash vk.cs vk.csDegree p.qWords H c.1 (c.2.map (·.1))
  let q ← Quotient.quotientParts vk.cs vk.csDegree p.qWords p.quotientMap (p.keyRest certHash) c
  .ok { q with certHash }

/-- **Steps 2 to 4**: the plan with its sizes, and its quotient. -/
def compiled (H : Hash) : Except Quotient.CError (Plan × CompiledQuotient) := do
  let p' ← p.withSizes
  .ok (p', ← p'.compile H)

end Plan

/-! ### The contracts -/

/-- **What the two contracts are printed from.** -/
structure Contracts where
  /-- The plan. -/
  plan : Plan
  /-- The key contract. -/
  key : KeyPlan
  /-- The verifier around its main block. -/
  shell : ShellPlan
  /-- The verifier's main block. -/
  main : MainPlan

/-- What the compiled program puts in the key contract. -/
def CompiledQuotient.code (q : CompiledQuotient) : QuotientCode where
  consts := q.program.consts.map (·.toNat)
  program := ⟨q.program.bytes.toArray⟩
  certHash := q.certHash

/-- **The contracts of a plan**, for the quotient's part `c` of the key contract and its part `b` of
    the verifier. -/
def Plan.contracts (H : Hash) (p : Plan) (c : QuotientCode) (b : QuotientSection) :
    Except String Contracts := do
  let key ← p.keyPlan c
  let codehash := codehashOf H key
  return { plan := p, key, shell := p.shell codehash c.certHash b.consts
           main := p.main codehash c.certHash b }

/-- **The rest of the steps with the interpreter**, from the plan of step 1. -/
def Plan.completeVm (H : Hash) (p₀ : Plan) : Except BuildError Contracts := do
  let (p, q) ← (p₀.compiled H).mapError .quotient
  let b ← q.block.mapError .quotient
  (p.contracts H q.code b.section).mapError .key

/-- **The direct quotient of a plan**, before its addresses: the gates as a program, and the plans
    of the permutation argument, the lookups and the trash arguments. -/
structure DirectPlan where
  /-- The program of the gates. -/
  program : Direct.DProgram (Fr r)
  /-- The permutation argument. -/
  perm : PermPlan
  /-- The lookups. -/
  lookups : List LookupPlan
  /-- The trash arguments. -/
  trash : List QTrash

/-- **The direct quotient at the addresses of the plan.** -/
def Plan.directPlan (p : Plan) : Except Quotient.CError DirectPlan := do
  let vk := p.input.vk
  .ok { program := ← Direct.program vk.cs p.qLayout vk.csDegree
        perm := ← Quotient.permPlan vk.cs vk.csDegree p.qWords
        lookups := ← Quotient.lookupPlans vk.cs vk.csDegree p.qWords
        trash := ← Quotient.trashTerms vk.cs p.qWords }

/-- The program at the addresses of the plan. -/
def Plan.placed (p : Plan) (d : DirectPlan) : Direct.Placed r :=
  Direct.placed p.input.vk.cs p.qLayout p.quotientMap d.program

/-- **The rest of the steps with the direct quotient**, from the plan of step 1: the sizes from the
    program at the first addresses, then all with the final ones. -/
def Plan.completeDirect (H : Hash) (p₀ : Plan) : Except BuildError Contracts := do
  let d₀ ← p₀.directPlan.mapError .quotient
  let p := { p₀ with quotient := Direct.directSizes (p₀.placed d₀) d₀.perm d₀.lookups }
  let d ← p.directPlan.mapError .quotient
  let b := Direct.directBlock (p.placed d) d.perm d.lookups d.trash
  (p.contracts H b.code b.section).mapError .key

/-- **The rest of the steps, from the plan of step 1**, for the option of the input. -/
def Plan.complete (H : Hash) (p₀ : Plan) : Except BuildError Contracts :=
  match p₀.input.render.quotientLowering with
  | .vm => p₀.completeVm H
  | .direct => p₀.completeDirect H

/-- **From the key to both contracts**: the steps of the module docstring. `H` is Keccak-256. An
    accumulator with scalars for fixed bases is refused (`PlanError.accumulatorTail`), and only
    here. -/
def Plan.build (H : Hash) (I : GenInput) : Except BuildError Contracts := do
  let p₀ ← (Plan.of I ⟨0, 0, 0, 0, 0⟩).mapError .plan
  if p₀.accTail ≠ 0 then throw (.plan .accumulatorTail)
  p₀.complete H

namespace Contracts

variable (A : Contracts)

/-- **The lines of `Halo2Verifier.sol`.** -/
def verifierLines : List SolLine := shellLines A.shell (partsCst A.main.parts)

/-- **The lines of `Halo2VerifyingKey.sol`.** -/
def keyLines : List SolLine := Gen.keyLines A.key

end Contracts

end Midfall.Gen
