import Midfall.Proofs.Algebra.Stages.Transcript
import Midfall.Proofs.Quotient.Fold

/-!
# Midfall.Proofs.Algebra.Stages.Quotient: the quotient block, as a typed stage

## Purpose
Stage 4 of the chain (`StageFns.quotient`). The quotient block of the contract
(`Midfall.Ir.quotientBlockPC`, template `QuotientNumeratorVm.yul`) evaluates every identity of the
circuit at `x` and folds the values with powers of `y`: one fold for the identities that no simple
selector multiplies, and one for each simple selector. Here the same result is a total function on
field elements, `quotientT`, a closed form over the list of identity values. Group W4 of
docs/STAGES.md compares the code with it, and groups V4 and V5 compare it with the Reference's
`linearize`. Layer: algebra (SPEC §10), parts 1 and 2.

## Main definitions
* `IdIn`: the values that the identities read. `idInOf`: from the typed reads and the Lagrange
  values.
* `exprT`, `compT`: the value of an expression, and of a compressed list of expressions.
* `gateIdsT`: the identities of the gates, each with the place its value goes to
  (`Midfall.Gen.Quotient.Target`). `permIds`, `lookupIds`, `trashIds`: the values of the identities
  of the three other families, which all go to the main accumulator. `identsT`: **all identities, in
  the order of the Reference**.
* `othersSum`: the sum over the elements of a list of the product of all others. No inversion.
* `quotientT`: **the typed quotient block**, with the closed sum `batched` of the quotient's
  compiler (`Midfall/Proofs/Quotient/Fold.lean`): the values with one target, each times the power
  of `y` that is the number of identities after it.

## Main statements
* `lookupKats_ok` (a check, not a theorem): on a small field, the lookup values are the Reference's
  where the Reference has any.

## Proof strategy
The check runs by evaluation. That the values are those which the Reference reads: `partiallyVia_ok`
(`Stages/QuotientV/Identities.lean`).

## Assumptions
None in the definitions. Three choices make them total:
* An evaluation that the Reference reports as a panic counts as 0 (`okD`). For the gates, the
  permutation and the trash arguments the values are the Reference's own functions, so the choice
  matters only where the Reference panics. `linearize_err` (`Stages/QuotientV/Linearize.lean`) says
  that this does not happen for a planned key.
* The lookup values are not the Reference's function. `Logup.expressions` inverts each denominator
  and panics when one is 0 (event A1, `logup.rs:460`), and the contract does not: it multiplies all
  others (`Midfall/Ir/Blocks/Quotient/Lookup.lean`). `lookupVals` is what the contract computes, and
  equals the Reference's value whenever that exists (`lookup_ok`, `Stages/QuotientV/Lookup.lean`).
* A gate whose selector is no fixed column of the key would have no bucket (`CError.selectorColumn`,
  refused by the quotient's compiler); it counts as a main identity.

## Not covered
The fold as the code does it, one identity at a time (`Accs.fold`, `folded`): it belongs to the
quotient's compiler, `Midfall/Proofs/Quotient/`. The words: `quotient_refines`
(`Stages/Quotient/Block.lean`). The comparison with `linearize`: `linearize_ok` and `linearize_err`
(`Stages/QuotientV/Linearize.lean`).

## References
Rust: `proofs/src/plonk/mod.rs:488-608` (`partially_evaluate_identities`), `permutation.rs:186-282`,
`logup.rs:382-483`, `trash.rs:58-89`, `linearization/verifier.rs:73-94` (the powers of `y`).
Generator: `src/lowering/quotient.rs:291-358` (gaps and tails), `1655-1703` (the lookups' products).
docs/STAGES.md §1 and §4.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Gen (ProtocolPlan)
open Midfall.Gen.Quotient (Target selectorCols targetOf)
open Midfall.Proofs.Quotient (batched)

/-! ### What the identities read -/

/-- **The values that the identities read**: the evaluations at `x`, the challenges, and three
    Lagrange values. The arrays are indexed as in the Reference: by the number of the query in the
    key's list for the columns, by the number of the challenge, of the column of the permutation, of
    the permutation product, of the lookup, of the trash argument. -/
structure IdIn (F : Type) where
  /-- The advice evaluations, one for each advice query. -/
  advice : Array F
  /-- The fixed evaluations, one for each fixed query; 1 for a simple selector. -/
  fixed : Array F
  /-- The instance evaluations, one for each instance query. -/
  inst : Array F
  /-- The challenges of the user phases, by number. -/
  chal : Array F
  /-- The evaluations of the permutation polynomials. -/
  sigma : Array F
  /-- The evaluations of the permutation products. -/
  sets : Array (Permutation.SetEvaluated F)
  /-- The evaluations of each lookup. -/
  lookups : Array (Logup.Evals F)
  /-- The evaluation of each trash argument. -/
  trash : Array (Trash.Eval F)
  /-- Lookup challenge. -/
  theta : F
  /-- Permutation and lookup challenge. -/
  beta : F
  /-- Permutation challenge. -/
  gamma : F
  /-- Trash challenge. -/
  tau : F
  /-- The evaluation challenge. -/
  x : F
  /-- `l_0(x)`. -/
  l0 : F
  /-- `l_last(x)`. -/
  lLast : F
  /-- The sum of the Lagrange values of the blinding rows. -/
  lBlind : F

section Values
variable {q : ℕ} [Fact (Nat.Prime q)] {G : Type}

variable [One G]

/-- **From the typed reads**: each evaluation by its name in the plan, as in `algebraOf`. The
    evaluation of the public inputs is the Lagrange block's. -/
def idInOf (P : ProtocolPlan) (vk : VerifyingKey (Fr q) G) (rd : Reads (Fr q) G)
    (lg : Lagr (Fr q)) : IdIn (Fr q) where
  advice := (vk.cs.adviceQueries.toList.map fun e =>
    rd.evalNamed P (.advice 0 e.1.index) e.2.int).toArray
  fixed := (vk.cs.fixedQueries.toList.map fun e =>
    if vk.cs.hasSimpleSelectorCol e.1.index then 1
    else rd.evalNamed P (.fixed e.1.index) e.2.int).toArray
  inst := (vk.cs.instanceQueries.toList.map fun e =>
    if e.1.index < 1 then rd.evalNamed P (.instance_ 0 e.1.index) e.2.int
    else lg.instEval).toArray
  chal := ((List.range vk.cs.numChallenges).map (rd.userNamed P)).toArray
  sigma := ((List.range P.permColumns).map fun i => rd.evalNamed P (.sigma i) 0).toArray
  sets := ((List.range P.permSets).map (permEvalsOf P rd)).toArray
  lookups := (P.helpers.mapIdx (lookupEvalsOf P rd)).toArray
  trash := ((List.range P.trash).map fun i => ⟨rd.evalNamed P (.trash 0 i) 0⟩).toArray
  theta := rd.theta
  beta := rd.beta
  gamma := rd.gamma
  tau := rd.trash
  x := rd.x
  l0 := lg.l0
  lLast := lg.lLast
  lBlind := lg.lBlind

end Values

/-! ### The value of an expression -/

section Expressions
variable {q : ℕ} [Fact (Nat.Prime q)] (a : IdIn (Fr q))

/-- The value of a computation of the Reference, or `d` where it fails. -/
def okD {A : Type} (d : A) : Except Fault A → A
  | .ok v => v
  | .error _ => d

/-- **The value of an expression at `x`**: the Reference's evaluator on the values `a`
    (`plonk/mod.rs:530-541`). The lookup and trash arguments call it with closures that differ in
    the line named by a panic only (`logup.rs:416-434`, `trash.rs:67-80`). -/
def exprT (e : Expression (Fr q)) : Fr q :=
  okD 0 (Expression.evaluate (Expression.verifierCallbacks a.advice a.fixed a.inst a.chal) e)

/-- **Expressions compressed by the challenge `c`**: the first one times the highest power
    (`logup.rs:435-439`). -/
def compT (c : Fr q) (es : Array (Expression (Fr q))) : Fr q :=
  es.toList.foldl (fun s e => s * c + exprT a e) 0

/-! ### The identities -/

variable (cs : ConstraintSystem (Fr q))

/-- The target of a gate: the bucket of its first simple selector (`targetOf`), the main fold if it
    has none. -/
def gateTargetT (g : Gate (Fr q)) : Target := okD .main <|
  match targetOf (selectorCols cs) g with
  | .ok t => .ok t
  | .error _ => .error (Fault.panic "")

/-- **The gates' identities** (`plonk/mod.rs:524-551`): every polynomial of every gate, in order. -/
def gateIdsT : List (Target × Fr q) :=
  cs.gates.toList.flatMap fun g => g.polynomials.toList.map fun e => (gateTargetT cs g, exprT a e)

/-- **The permutation's identities** (`permutation.rs:186-282`), the Reference's function: the first
    product starts at 1, the last one ends at 0 or 1, each other one starts where the one before it
    ends, and the products step from row to row. -/
def permIds (deg : Nat) (delta : Fr q) : List (Fr q) :=
  (okD #[] (Permutation.expressions cs deg a.sets ⟨a.sigma⟩ a.advice a.fixed a.inst a.l0 a.lLast
    a.lBlind a.beta a.gamma a.x delta)).toList

/-- **The sum, over the elements of a list, of the product of all other elements.** For non-zero
    elements it is the product times the sum of the inverses. -/
def othersSum {F : Type} [CommSemiring F] : List F → F
  | [] => 0
  | f :: fs => fs.prod + f * othersSum fs

/-- The denominators of a chunk of inputs: each input compressed by `theta`, plus `beta`. -/
def densT (chunk : Array (Array (Expression (Fr q)))) : List (Fr q) :=
  chunk.toList.map fun es => compT a a.theta es + a.beta

/-- **The identities of one lookup**, as the contract computes them, without an inversion:
    the running sum is 0 at the first and the last row; the helper of each chunk is the sum of the
    inverses of the chunk's denominators, both sides times their product; the running sum steps by
    the helpers' sum minus the multiplicity over the table's denominator, both sides times that
    denominator (`logup.rs:441-477`). -/
def lookupVals (ev : Logup.Evals (Fr q)) (l : LogupChunkedArgument (Fr q)) : List (Fr q) :=
  let pairs := l.inputExpressionChunks.toList.zip ev.helperEvals.toList
  [(a.l0 + a.lLast) * ev.accumulatorEval] ++
  pairs.map (fun c => c.2 * (densT a c.1).prod - othersSum (densT a c.1)) ++
  [((ev.accumulatorNextEval - ev.accumulatorEval - exprT a l.selector * (pairs.map (·.2)).sum) *
      (compT a a.theta l.tableExpressions + a.beta) + ev.multiplicitiesEval) *
    (1 - (a.lLast + a.lBlind))]

/-- The lookups of the key, cut into chunks as the Reference cuts them (`chunk_by_degree`); none
    when that fails, which `checkCounts` refuses (`PlanError.lookupChunks`). -/
def chunkedT (deg : Nat) : List (LogupChunkedArgument (Fr q)) :=
  (okD #[] (mapExceptArray (fun l => l.chunkByDegree deg) cs.lookups)).toList

/-- **The lookups' identities** (`plonk/mod.rs:570-589`). -/
def lookupIds (deg : Nat) : List (Fr q) :=
  (a.lookups.toList.zip (chunkedT cs deg)).flatMap fun l => lookupVals a l.1 l.2

/-- **The trash arguments' identities** (`trash.rs:58-89`), the Reference's function: the
    constraints compressed by the trash challenge, minus the evaluation where the selector is not
    1. -/
def trashIds : List (Fr q) :=
  (a.trash.toList.zip cs.trashcans.toList).flatMap fun t =>
    (okD #[0] (Trash.expressions t.1 t.2 a.tau a.advice a.fixed a.inst a.chal)).toList

/-- **All identities**, in the order of the Reference (`plonk/mod.rs:524-604`) and of the contract:
    gates, permutation, lookups, trash. Only a gate can have a selector's bucket as target. `deg` is
    the key's degree, `delta` the generator of the cosets of the permutation argument. -/
def identsT (deg : Nat) (delta : Fr q) : List (Target × Fr q) :=
  gateIdsT a cs ++
    (permIds a cs deg delta ++ lookupIds a cs deg ++ trashIds a cs).map fun v => (.main, v)

end Expressions

/-! ### The stage -/

section Stage
variable {q : ℕ} [Fact (Nat.Prime q)] {G : Type}

/-- **The result of the block on the values `a`**: minus the batch of the main identities, and the
    batch of each bucket. -/
def quotOf (a : IdIn (Fr q)) (cs : ConstraintSystem (Fr q)) (deg : Nat) (delta y : Fr q) :
    Quot (Fr q) :=
  let ids := identsT a cs deg delta
  { eval := -batched y .main ids
    buckets := (List.range (selectorCols cs).length).map fun s => batched y (.sel s) ids }

/-- **The typed quotient block** (stage 4), for the coset generator `delta` (`frDelta` for the
    contract).

    In words: evaluate every identity at `x` from the values of the proof; the identity with `k`
    identities after it gets the weight `y^k`; `eval` is minus the weighted sum of the identities
    that no simple selector multiplies, `buckets` has the weighted sum of the identities of each
    simple selector, in the order of the selectors' columns. A selector without an identity has
    the sum 0.

    Total: the contract's block has no test that can fail. -/
def quotientT (p : Midfall.Gen.Plan) (vk : VerifyingKey (Fr q) G) (delta : Fr q)
    (rd : Reads (Fr q) G) (lg : Lagr (Fr q)) : Quot (Fr q) :=
  quotOf (idInOf p.protocol vk rd lg) vk.cs vk.csDegree delta rd.y

end Stage

/-! ### Known values -/

section Kats

/-- The small field of the known values. -/
local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- The advice column `i`, as an expression. -/
private def advE (i : Nat) : Expression (Fr 17) :=
  .advice { index := some i, columnIndex := i, rotation := .cur, phase := ⟨0⟩ }

/-- A lookup with a chunk of three inputs, one of them with two expressions, and a chunk of one
    input. -/
private def lkArg : LogupChunkedArgument (Fr 17) where
  name := "l"
  selector := advE 0
  inputExpressionChunks := #[#[#[advE 1], #[advE 2, advE 0], #[advE 3]], #[#[advE 2]]]
  tableExpressions := #[advE 3, .constant 7]

/-- **The lookup values are the Reference's** wherever the Reference has any, for all values of
    three columns out of a few; where it has none, a denominator is 0. The table of the test
    contains both cases. -/
def lookupKats_ok : Bool :=
  let vs := [0, 1, 5, 9, 14]
  let ev : Logup.Evals (Fr 17) := ⟨2, #[4, 11], 5, 6⟩
  let runs := vs.flatMap fun u => vs.flatMap fun v => vs.map fun w =>
    let a : IdIn (Fr 17) :=
      { advice := #[2, u, v, w], fixed := #[], inst := #[], chal := #[], sigma := #[], sets := #[],
        lookups := #[ev], trash := #[], theta := 3, beta := 8, gamma := 1, tau := 1, x := 1,
        l0 := 4, lLast := 6, lBlind := 9 }
    let mine := lookupVals a ev lkArg
    match Logup.expressions ev a.l0 a.lLast a.lBlind a.theta a.beta lkArg a.advice a.fixed a.inst
        a.chal with
    | .ok r => (true, r.toList == mine)
    | .error _ => (false, lkArg.inputExpressionChunks.any fun c => (densT a c).any (· == 0))
  runs.all (·.2) && runs.any (·.1) && runs.any fun r => !r.1

#guard lookupKats_ok
#guard othersSum ([] : List (Fr 17)) == 0 && othersSum ([0] : List (Fr 17)) == 1 &&
  othersSum ([0, 0] : List (Fr 17)) == 0 && othersSum ([2, 0, 5] : List (Fr 17)) == 10

end Kats

end Midfall.Proofs.Algebra.Stages
