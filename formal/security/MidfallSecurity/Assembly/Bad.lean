import MidfallSecurity.Statements
import MidfallSecurity.Assembly.Layers
import MidfallSecurity.Core.Sampler
import MidfallSecurity.Core.Batch
import MidfallSecurity.Piop.Logup.Sound
import MidfallSecurity.Piop.Logup.Bridge
import MidfallSecurity.Piop.Permutation.Count
import MidfallSecurity.Piop.Permutation.Polys
import MidfallSecurity.Piop.Vanishing.Quotient
import MidfallSecurity.Opening.Rounds
import MidfallSecurity.Abstract.Accepts
import MidfallSecurity.Abstract.Formulas

/-!
# Assembly.Bad: the per-round bad sets and their counts (SPEC §6.3, proposal C19)

## What this file is
The concrete definitions that fill `Layers.badSet` and `Layers.roundDegree`, and the proof of
`Statements.BadSetsSmall`: every round's bad set has at most its SPEC §6.3 number of elements.

## What it is for
Task W7.S1 (chapter F §2.2, §3.3, §6). The bad set of a round is the union of the layer bad sets
of that round (LogUp `θ`, permutation and LogUp `β`, permutation `γ`, trash, `y`, `x`, opening
`x1` to `x4`), read on the polynomial environment `env` of the prefix (no `τ`, no `Reps`: only the
coefficient polynomials `polys`). The challenge list is
`challengeList vk ch = userChallenges ++ [θ, β, γ, trash, y, x, x1, x2, x3, x4]`, so named rounds
sit at offsets `uLen cs + 0 … uLen cs + 9`; the other offsets have empty bad set.

## Guards
The frozen `BadSetsSmall` has no `KeyOf` or `Reps` hypothesis and `roundDegree` does not receive
`vk` or the prefix data. Each bad set is therefore the layer's set under the exact structural
condition its count lemma needs, and empty when that condition fails (the guard is checked on the
data in `badSet`, never in `roundDegree`). The conditions are reported in the module docstrings
of the round definitions: lookup widths and boolean selectors, the permutation labels and
bijection, the primitive root for `x`, the length bound of the identity list for `y`, the
residual degree bound for `x`, and the key-shape dimension/degree bounds for the opening rounds.

## Main declarations
* `badSet`, `roundDegree`: the definitions of `Layers`.
* `badSets_small`: `Statements.BadSetsSmall` for the record built from them.
* `atMost_bad3_bound`: the count of the opening `x3` set through `card_truncate_fibre_le`.
* `batchErr_mono`: monotonicity of `batchErr`, used to bound the per-set maxima from C alone.
* `badSet_not_univ`: an example at a toy size showing a bad set is not the whole field.

## How to read it
`envOf` is `Circuit.polyEnv` with the advice columns taken from `polys` through `advicePos` (the
same advice mapping as `extractEnv`). Rows and cells are defined from `env`; the opening grouping
is `Grouped.ofRun` on the queries of the abstract verifier's own formulas.

## Trust
No `sorry`, no axiom. The abandoned route where a count would use the whole field as a bound is
not used: every bound is the layer count, with empty/zero fallback where a guard fails.
-/

set_option autoImplicit false

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Vanishing Midfall.Security.Logup
open Midfall.Security.Permutation Midfall.Security.Opening Midfall.Security.Abstract
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

attribute [local instance] Classical.propDecidable

variable {E : VerifierEnv p G₁ G₂ Gₜ} {C : Circuit (Fr p)} {F : Features}
  {vk : VerifyingKey (Fr p) G₁} {N : ℕ} {inst : Array (Fr p)} {ms : List (Msg (Fr p) G₁)}
  {polys : ℕ → Polynomial (Fr p)} {chPrefix : List (Fr p)}

/-! ## 1. The prefix: user challenges, named challenges, and the polynomial environment -/

/-- The user indices listed by `Statements.challengeList` (phase order). -/
def userIdxOf {F : Type} (cs : ConstraintSystem F) : List ℕ :=
  cs.phases.flatMap fun ph =>
    (List.range cs.numChallenges).filter fun i =>
      (cs.challengePhase[i]?.map (·.val)) == some ph.val

/-- The number of user challenges before the ten named challenges in `challengeList`. -/
def uLenOf {F : Type} (cs : ConstraintSystem F) : ℕ := (userIdxOf cs).length

/-- The user challenge array of a prefix, scattered back to the user indices. -/
def userArrOf (cs : ConstraintSystem (Fr p)) (chPrefix : List (Fr p)) : Array (Fr p) :=
  scatterIndexed cs.numChallenges 0 ((userIdxOf cs).zip (chPrefix.take (uLenOf cs)))

/-- The challenges of a prefix: the user array and the ten named challenges at their offsets
    (0 out of range). -/
def chOfPrefix (cs : ConstraintSystem (Fr p)) (chPrefix : List (Fr p)) :
    Challenges (Fr p) :=
  { user := userArrOf cs chPrefix,
    θ := chPrefix.getD (uLenOf cs) 0,
    β := chPrefix.getD (uLenOf cs + 1) 0,
    γ := chPrefix.getD (uLenOf cs + 2) 0,
    trash := chPrefix.getD (uLenOf cs + 3) 0,
    y := chPrefix.getD (uLenOf cs + 4) 0,
    x := chPrefix.getD (uLenOf cs + 5) 0,
    x1 := chPrefix.getD (uLenOf cs + 6) 0,
    x2 := chPrefix.getD (uLenOf cs + 7) 0,
    x3 := chPrefix.getD (uLenOf cs + 8) 0,
    x4 := chPrefix.getD (uLenOf cs + 9) 0 }

/-- The polynomial of advice column `c` from the message-indexed polynomials `polys`. -/
def advicePolyOf (cs : ConstraintSystem (Fr p)) (polys : ℕ → Polynomial (Fr p)) (c : ℕ) :
    Polynomial (Fr p) :=
  match advicePos cs c with
  | some i => polys i
  | none => 0

/-- The polynomial environment of the prefix: `Circuit.polyEnv` with the advice columns read from
    `polys` (the same advice mapping as `extractEnv`). -/
def envOf (C : Circuit (Fr p)) (inst : Array (Fr p)) (polys : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) : PolyEnv (Fr p) :=
  C.polyEnv (userArrOf C.cs chPrefix) inst (advicePolyOf C.cs polys)

/-- The value at row `ω ^ i` of the expression's denoted polynomial in `env`. -/
def rowVal (env : PolyEnv (Fr p)) (e : Expression (Fr p)) (i : ℕ) : Fr p :=
  (denotePoly env e).eval (env.ω ^ i)

/-! ## 2. Key-independent counts of the circuit -/

/-- The circuit's constraint-system degree, `0` when the computation faults. -/
def circDeg (C : Circuit (Fr p)) : ℕ :=
  match C.cs.degree with
  | .ok d => d
  | .error _ => 0

/-- The number of permutation product polynomials of the circuit. -/
def permSetsC (C : Circuit (Fr p)) : ℕ :=
  Permutation.numChunksOf C.cs.permutation.columns.size (circDeg C - 2)

/-- The number of advice commitments (messages) of the circuit. -/
def nAdvC (C : Circuit (Fr p)) : ℕ := (adviceCommitOrder C.cs).length

/-- The number of assistant helper polynomials of each lookup of the circuit. -/
def helperCountsC (C : Circuit (Fr p)) : List ℕ :=
  C.cs.lookups.toList.map fun L => helperCount (circDeg C) L

/-- The number of quotient limbs of the circuit under profile `F`. -/
def quotientLimbsC (C : Circuit (Fr p)) (F : Features) : ℕ :=
  if F.outerSingleHCommitment then 1 else circDeg C - 1

/-- The number of committed messages before the evaluations, from the circuit alone. -/
def nCommitC (C : Circuit (Fr p)) (F : Features) : ℕ :=
  nAdvC C + C.cs.lookups.size + permSetsC C + ((helperCountsC C).map (· + 1)).sum +
    C.cs.trashcans.size + quotientLimbsC C F

/-- Message index of the multiplicity of lookup `l`. -/
def idxLookupMC (C : Circuit (Fr p)) (l : ℕ) : ℕ := nAdvC C + l

/-- Message index of the permutation product `i`. -/
def idxPermProdC (C : Circuit (Fr p)) (i : ℕ) : ℕ := nAdvC C + C.cs.lookups.size + i

/-- First message index of the helpers/accumulator of lookup `l`. -/
def idxLookupBaseC (C : Circuit (Fr p)) (l : ℕ) : ℕ :=
  nAdvC C + C.cs.lookups.size + permSetsC C + ((helperCountsC C).take l |>.map (· + 1)).sum

/-- Message index of helper `j` of lookup `l`. -/
def idxLookupHelperC (C : Circuit (Fr p)) (l j : ℕ) : ℕ := idxLookupBaseC C l + j

/-- Message index of the accumulator of lookup `l`. -/
def idxLookupAccC (C : Circuit (Fr p)) (l : ℕ) : ℕ :=
  idxLookupBaseC C l + (helperCountsC C).getD l 0

/-- Message index of trash argument `i`. -/
def idxTrashC (C : Circuit (Fr p)) (i : ℕ) : ℕ :=
  nAdvC C + C.cs.lookups.size + permSetsC C + ((helperCountsC C).map (· + 1)).sum + i

/-- Message index of quotient limb `i` (the limbs end the commitment block). -/
def idxLimbC (C : Circuit (Fr p)) (F : Features) (i : ℕ) : ℕ :=
  nCommitC C F - quotientLimbsC C F + i

/-- The number of gate identity polynomials of the circuit. -/
def gateCountC (C : Circuit (Fr p)) : ℕ :=
  (C.cs.gates.toList.map fun g => g.polys.size).sum

/-- A bound on the number of constructor identities of the flat identity list. -/
def idBound (C : Circuit (Fr p)) : ℕ :=
  gateCountC C + (3 * permSetsC C + 1) +
    (C.cs.lookups.toList.map fun L => helperCount (circDeg C) L + 2).sum +
    C.cs.trashcans.size

/-- A bound on the number of opening queries, point sets, points per set and members per set,
    computed from the circuit's constraint system alone. -/
def qBound (C : Circuit (Fr p)) : ℕ :=
  C.cs.adviceQueries.size + C.cs.instanceQueries.size + 4 * C.cs.permutation.columns.size +
    (C.cs.lookups.toList.map fun L => L.inputExpressions.size + 3).sum +
    C.cs.trashcans.size + C.cs.fixedQueries.size + 1

/-- The largest degree of an expression of the circuit (0 if none). -/
def maxExprDegC (C : Circuit (Fr p)) : ℕ :=
  let g := C.cs.gates.toList.flatMap fun gate =>
    gate.polys.toList.map Expression.degree
  let l := C.cs.lookups.toList.flatMap fun L =>
    L.selector.degree :: (L.tableExpressions.toList.map Expression.degree ++
      L.inputExpressions.toList.flatMap fun ins => ins.toList.map Expression.degree)
  let t := C.cs.trashcans.toList.flatMap fun T =>
    T.selector.degree :: T.constraintExpressions.toList.map Expression.degree
  (g ++ l ++ t).foldr max 0

/-- The residual degree bound of the `x` round, a function of `C`, `F` and `N`. -/
def residualBound (C : Circuit (Fr p)) (F : Features) (N : ℕ) : ℕ :=
  (maxExprDegC C + 2) * (N + 1) * (C.n + 1) * (idBound C + 1) *
      (quotientLimbsC C F + 1) *
      (C.cs.gates.size + C.cs.lookups.size + C.cs.trashcans.size +
        C.cs.permutation.columns.size + 1) + C.n

theorem keyCircDeg_eq (C : Circuit (Fr p)) :
    keyCircDeg C = circDeg C := rfl

theorem keyMaxExprDeg_eq (C : Circuit (Fr p)) :
    keyMaxExprDeg C = maxExprDegC C := rfl

theorem keyQuotientLimbs_eq (C : Circuit (Fr p)) (F : Features) :
    keyQuotientLimbs C F = quotientLimbsC C F := rfl

/-! ## 3. The layer bad sets of each round -/

/-- The rows of one lookup read from the polynomial environment: selector, input tuples and table
    tuple at each row. -/
def lookupRows (env : PolyEnv (Fr p)) (L : LogupBatchedArgument (Fr p)) :
    Rows (Fr p) (Fin L.inputExpressions.size) where
  sel i := rowVal env L.selector i
  input i j := (L.inputExpressions[j.1]'j.2).toList.map fun e => rowVal env e i
  table i := L.tableExpressions.toList.map fun e => rowVal env e i

/-- The LogUp `θ` bad set: union over lookups of `badTheta`, under uniform tuple width (the
    condition of `atMost_badTheta`). -/
def thetaBad (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) : Set (Fr p) :=
  ⋃ l : Fin C.cs.lookups.size,
    let L := C.cs.lookups[l.1]'l.2
    let R := lookupRows env L
    if _h : WidthUniform C.usable L.tableExpressions.size R then
      badTheta C.usable R
    else ∅

/-- The LogUp `β` bad set: union over lookups of `badBeta` with one chunk (the count depends only
    on the rows and the boolean selector). -/
def logupBetaBad (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) (θ : Fr p)
    (polys : ℕ → Polynomial (Fr p)) : Set (Fr p) :=
  ⋃ l : Fin C.cs.lookups.size,
    let L := C.cs.lookups[l.1]'l.2
    let R := lookupRows env L
    let m : ℕ → Fr p := fun i => (polys (idxLookupMC C l.1)).eval (env.ω ^ i)
    if _h : C.usable < C.n ∧ SelectorBoolean C.usable R then
      badBeta C.usable C.n (fun _ : Fin L.inputExpressions.size => ()) R θ m
    else ∅

/-- The four pieces of the permutation data (`m` columns, `u` usable rows): the cell-value
    function of `env`, the label embedding, the permutation induced by `C.σ` when it is a
    bijection of the usable cells, and the copy constraints (all pairs `(c, τ c)`). -/
def permSpec (C : Circuit (Fr p)) : Prop :=
  ∃ τ : Equiv.Perm (Cell C.cs.permutation.columns.size C.usable),
    ∀ c, (((τ c).1.val, (τ c).2.val) = C.σ (c.1.val, c.2.val))

/-- The permutation on the usable cells given by `C.σ`, or the identity if `C.σ` does not define
    a permutation of the usable cells. -/
def permTau (C : Circuit (Fr p)) : Equiv.Perm (Cell C.cs.permutation.columns.size C.usable) :=
  by classical exact if h : permSpec C then Classical.choose h else Equiv.refl _

/-- The values of the permutation columns on the usable cells, from `env`. -/
def permColVal (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (c : Cell C.cs.permutation.columns.size C.usable) : Fr p :=
  (env.colPoly (C.cs.permutation.columns[c.1.1]'c.1.2)).eval (env.ω ^ c.2.1)

/-- The copy constraints of the permutation argument: all pairs `(c, τ c)`. -/
def permEdges (C : Circuit (Fr p)) :
    List (Cell C.cs.permutation.columns.size C.usable ×
      Cell C.cs.permutation.columns.size C.usable) :=
  (Finset.univ.toList).map fun c => (c, permTau C c)

/-- The guard of the permutation rounds: the labels separate cells, and `C.σ` is a permutation of
    the usable cells. -/
def permGuard (C : Circuit (Fr p)) : Prop :=
  LabelsOk C.n C.cs.permutation.columns.size C.usable C.ω C.δ ∧ permSpec C

/-- The permutation `β` bad set: `badBeta` on the cells of `env`, under `permGuard`. -/
def permBetaBad (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) : Set (Fr p) :=
  if _h : permGuard C then
    badBeta (permEdges C) (permColVal env C) (cellLabel C.δ C.ω) (permTau C)
  else ∅

/-- The permutation `γ` bad set: `badGamma` on the cells of `env`, under `permGuard`. -/
def permGammaBad (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) (β : Fr p) : Set (Fr p) :=
  if _h : permGuard C then
    badGamma (permEdges C) (permColVal env C) (cellLabel C.δ C.ω) (permTau C) β
  else ∅

/-- The `β` bad set: permutation `β` union the LogUp `β` sets of all lookups. -/
def betaBad (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) (θ : Fr p)
    (polys : ℕ → Polynomial (Fr p)) : Set (Fr p) :=
  permBetaBad env C ∪ logupBetaBad env C θ polys

/-- The `γ` bad set: the permutation `γ` set for the prefix challenge `β`. -/
def gammaBad (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) (β : Fr p) : Set (Fr p) :=
  permGammaBad env C β

/-! ### The flat identity list, `y` and `x` -/

/-- The permutation polynomials of the argument, from `env` and the message polynomials: column
    polynomials, sigma polynomials and product polynomials. -/
def permPolysC (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (polys : ℕ → Polynomial (Fr p)) : PermPolys (Fr p) C.cs.permutation.columns.size where
  col j := env.colPoly (C.cs.permutation.columns[j.1]'j.2)
  sigma j := C.sigmaPoly j.1
  z a := polys (idxPermProdC C a)

/-- The permutation identities in the verifier's order. -/
def permIdentitiesC (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (ch : Challenges (Fr p)) : List (Polynomial (Fr p)) :=
  Permutation.permIdentities C.ω C.δ C.n C.blinding (circDeg C - 2) (permSetsC C)
    ch.β ch.γ (permPolysC env C polys)

/-- The three Lagrange polynomials of the lookup argument on the domain: `l_0`, `l_last` and
    `l_blind`. -/
def lagPieces (C : Circuit (Fr p)) :
    Polynomial (Fr p) × Polynomial (Fr p) × Polynomial (Fr p) :=
  (Permutation.lag C.ω C.n 0,
    Permutation.lag C.ω C.n (C.n - (C.blinding + 1)),
    ∑ r ∈ Finset.Ico (C.n - C.blinding) C.n, Permutation.lag C.ω C.n r)

/-- The lookup identities of all lookups of the circuit, flattened: for a lookup whose chunking
    succeeds, `lookupPolys` with the column denotation of `env`, the multiplicity, helpers and
    accumulator polynomials; empty for a lookup whose chunking faults. -/
def lookupIdentitiesC (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (ch : Challenges (Fr p)) : List (Polynomial (Fr p)) :=
  (List.finRange C.cs.lookups.size).flatMap fun l =>
    let L := C.cs.lookups[l.1]'l.2
    match L.chunkByDegree (circDeg C) with
    | .error _ => []
    | .ok cl =>
      let lags := lagPieces C
      let Z := polys (idxLookupAccC C l.1)
      let Zω := Z.comp (Polynomial.C C.ω * X)
      let m := polys (idxLookupMC C l.1)
      let hs : List (Polynomial (Fr p)) :=
        List.ofFn fun j : Fin cl.numChunks => polys (idxLookupHelperC C l.1 j.1)
      lookupPolys (denotePoly env) ch.θ ch.β lags.1 lags.2.1 lags.2.2 Z Zω m hs cl

/-- The trash identities in the verifier's order. -/
def trashIdentitiesC (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (r : Fr p) : List (Polynomial (Fr p)) :=
  trashIdentities env C.cs r (fun i : Fin C.cs.trashcans.size => polys (idxTrashC C i.1))

/-- **The flat identity list** of layer B's quotient check: gate identities, permutation
    identities, lookup identities, trash identities. -/
def flatIdentities (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (ch : Challenges (Fr p)) : List (Polynomial (Fr p)) :=
  gateIdentities env C.cs ++ permIdentitiesC env C polys ch ++
    lookupIdentitiesC env C polys ch ++ trashIdentitiesC env C polys ch.trash

/-- The `y` bad set: `badY` on the flat identity list, under the guard that the list is no longer
    than `idBound C` (the round degree is computed from `C` only). -/
def yBad (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (ch : Challenges (Fr p)) : Set (Fr p) :=
  let I := flatIdentities env C polys ch
  if _h : I.length ≤ idBound C then badY env.ω C.n I else ∅

/-- The quotient limbs as polynomials, from the message polynomials (the last
    `quotientLimbsC C F` commitments before the evaluations). -/
def limbPolys (C : Circuit (Fr p)) (F : Features) (polys : ℕ → Polynomial (Fr p)) :
    Fin (quotientLimbsC C F) → Polynomial (Fr p) :=
  fun i => polys (idxLimbC C F i.1)

/-- The `x` bad set: `badX` on the combined identities and the quotient limbs, under the guard
    that the generator is primitive and the residual has degree at most `residualBound C F N`. -/
def xBad (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) (F : Features) (N : ℕ)
    (polys : ℕ → Polynomial (Fr p)) (ch : Challenges (Fr p)) : Set (Fr p) :=
  let I := flatIdentities env C polys ch
  let Npoly := combine I ch.y
  let h := limbPolys C F polys
  let R := Npoly - (X ^ C.n - 1) * recombine C.n h
  if _h : IsPrimitiveRoot env.ω C.n ∧ R.natDegree ≤ residualBound C F N then
    badX env.ω C.n Npoly h
  else ∅

/-! ### The opening rounds -/

/-- The message index of `f_com`: after the commitment block and the evaluation reads. -/
def idxFCom (vk : VerifyingKey (Fr p) G₁) (F : Features) : ℕ :=
  (commitReads vk F).length + (evalReads vk F).length

/-- The polynomial of a commitment slot, from the message polynomials: advice, permutation
    product, multiplicity, helper, accumulator and trash roles read `polys` at their message
    index; fixed and sigma read the circuit's polynomials; the committed instance is zero. -/
def polyAtSlot (C : Circuit (Fr p)) (vk : VerifyingKey (Fr p) G₁)
    (polys : ℕ → Polynomial (Fr p)) : CommitSlot → Polynomial (Fr p)
  | .advice proof col =>
      if proof = 0 then advicePolyOf vk.cs polys col else 0
  | .instance_ _ _ => 0
  | .permProduct proof i =>
      if proof = 0 then polys (idxPermProdC C i) else 0
  | .lookupM proof l =>
      if proof = 0 then polys (idxLookupMC C l) else 0
  | .lookupHelper proof l j =>
      if proof = 0 then polys (idxLookupHelperC C l j) else 0
  | .lookupAcc proof l =>
      if proof = 0 then polys (idxLookupAccC C l) else 0
  | .trash proof i =>
      if proof = 0 then polys (idxTrashC C i) else 0
  | .fixed col => C.fixedPoly col
  | .sigma i => C.sigmaPoly i
  | .anon _ => 0

/-- The linearisation polynomial from the challenge values, the fixed commitments and the limbs. -/
def linPolyOf (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (ch : Challenges (Fr p)) (polys : ℕ → Polynomial (Fr p))
    (ids : List (Option ℕ × Fr p)) : Polynomial (Fr p) :=
  let n := C.n
  ((List.range (quotientLimbsC C F)).map fun i =>
      Polynomial.C ((1 - ch.x ^ n) * (ch.x ^ (n - 1)) ^ i) *
        polys (idxLimbC C F i)).sum +
  ((List.range vk.fixedCommitments.size).map fun c =>
      Polynomial.C (((List.range ids.length).map fun j =>
        match ids[j]? with
        | some (some c', e) => if c' = c then ch.y ^ (ids.length - 1 - j) * e else 0
        | _ => 0).sum) * C.fixedPoly c).sum

/-- The linearisation evaluation from the identity values. -/
def linEvalOf (ch : Challenges (Fr p)) (ids : List (Option ℕ × Fr p)) : Fr p :=
  - ((List.range ids.length).map fun j =>
      match ids[j]? with
      | some (none, e) => ch.y ^ (ids.length - 1 - j) * e
      | _ => 0).sum

/-- The linearisation commitment from the limbs and the tagged fixed values. -/
def linComOf (vk : VerifyingKey (Fr p) G₁) (ch : Challenges (Fr p))
    (pr : Abstract.Abs.Proof (Fr p) G₁) (ids : List (Option ℕ × Fr p)) : G₁ :=
  Abstract.msm ((List.range pr.limbs.length).map fun i =>
      (1 - ch.x ^ vk.n) * (ch.x ^ (vk.n - 1)) ^ i) pr.limbs *
    Abstract.msm ((List.range vk.fixedCommitments.size).map fun c =>
      ((List.range ids.length).map fun j =>
        match ids[j]? with
        | some (some c', e) => if c' = c then ch.y ^ (ids.length - 1 - j) * e else 0
        | _ => 0).sum) vk.fixedCommitments.toList

/-- The polynomial of query position `k` of `queryShape`, by its commitment slot; the last
    (linearisation) query gets the linearisation polynomial. -/
def queryPoly (C : Circuit (Fr p)) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (ch : Challenges (Fr p)) (polys : ℕ → Polynomial (Fr p))
    (ids : List (Option ℕ × Fr p)) (k : ℕ) : Polynomial (Fr p) :=
  match (queryShape vk F).getD k (none, Rotation.cur) with
  | (some slot, _) => polyAtSlot C vk polys slot
  | (none, _) => linPolyOf C F vk ch polys ids

/-- The empty opening grouping. -/
def emptyGrouped (p : ℕ) [Fact (Nat.Prime p)] : Grouped p where
  m := 0
  pts := fun i => i.elim0
  n := fun i => i.elim0
  poly := fun i => i.elim0
  val := fun i => i.elim0

/-- A grouping built from the point sets of `Formulas.setsOf`, with the polynomial of a member
    chosen as the query polynomial of the first claim with the same commitment (or `0`). -/
def groupedOfSets (sets : List (List (Fr p) × List (G₁ × List (Fr p))))
    (claims : List (Fr p × G₁ × Fr p)) (qpoly : ℕ → Polynomial (Fr p)) : Grouped p := by
  classical
  exact
    { m := sets.length
      pts := fun i => (sets.getD i.1 ([], [])).1.toFinset
      n := fun i => (sets.getD i.1 ([], [])).2.length
      poly := fun i j =>
        let com := ((sets.getD i.1 ([], [])).2.getD j.1 (1, [])).1
        match claims.findIdx? (fun c => decide (c.2.1 = com)) with
        | some k => qpoly k
        | none => 0
      val := fun i j z =>
        let S := sets.getD i.1 ([], [])
        ((S.2.getD j.1 (1, [])).2).getD (S.1.idxOf z) 0 }

/-- The opening grouping of the prefix: the point sets of the abstract formulas and the query
    polynomials by commitment slot (the linearisation polynomial for the last query); the empty
    grouping when the formula data is absent. -/
def openingGrouped (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)) : Grouped p :=
  let ch := chOfPrefix C.cs chPrefix
  let pr := Abstract.Abs.parse vk F ms
  match Formulas.identitiesOf E.delta vk F inst ch pr.evals with
  | none => emptyGrouped p
  | some ids =>
      let linE := linEvalOf ch ids
      let linC := linComOf vk ch pr ids
      match Formulas.claimsOf vk F ch.x pr linC linE with
      | none => emptyGrouped p
      | some claims =>
          match Formulas.setsOf ((queryShape vk F).map (·.1)) claims with
          | none => emptyGrouped p
          | some sets =>
              groupedOfSets sets claims
                (fun k => queryPoly C F vk ch polys ids k)

/-- The opening guard of `x1`: the grouping has at most `qBound C` sets, points per set and
    members per set. -/
def openingGuard1 (Γ : Grouped p) (C : Circuit (Fr p)) : Prop :=
  Γ.m ≤ qBound C ∧ (∀ i, (Γ.pts i).card ≤ qBound C) ∧ ∀ i, Γ.n i ≤ qBound C

/-- The `x1` bad set: `bad1` of the opening grouping, under `openingGuard1`. -/
def x1Bad (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)) : Set (Fr p) :=
  let Γ := openingGrouped E C F vk inst ms polys chPrefix
  if _h : openingGuard1 Γ C then Γ.bad1 F E.field else ∅

/-- The `x2` bad set: `bad2` of the opening grouping, under the single bound on the number of
    sets. -/
def x2Bad (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)) : Set (Fr p) :=
  let ch := chOfPrefix C.cs chPrefix
  let Γ := openingGrouped E C F vk inst ms polys chPrefix
  if _h : Γ.m ≤ qBound C then Γ.bad2 (weight F E.field ch.x1) else ∅

/-- The `x3` bad set: `bad3` of the opening grouping at the cut `x3`, under the degree and point
    bounds needed by `atMost_bad3`. -/
def x3Bad (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)) : Set (Fr p) :=
  let ch := chOfPrefix C.cs chPrefix
  let Γ := openingGrouped E C F vk inst ms polys chPrefix
  let f := polys (idxFCom vk F)
  if _h : 1 ≤ N ∧ (∀ i j, (Γ.poly i j).natDegree < N) ∧ f.natDegree < N ∧
      Γ.allPts.card ≤ qBound C then
    Γ.bad3 F E.field (weight F E.field ch.x1) ch.x2 f
  else ∅

/-- The `x4` bad set: `bad4` of the opening grouping at the read values, under the bound on the
    number of sets. -/
def x4Bad (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)) : Set (Fr p) :=
  let ch := chOfPrefix C.cs chPrefix
  let pr := Abstract.Abs.parse vk F ms
  let Γ := openingGrouped E C F vk inst ms polys chPrefix
  let u : Fin Γ.m → Fr p := fun i => pr.qEvals.getD i.1 0
  let f := polys (idxFCom vk F)
  if _h : Γ.m ≤ qBound C then
    Γ.bad4 F E.field (weight F E.field ch.x1) ch.x2 ch.x3 u f
  else ∅

/-! ## 4. The definitions of `Layers.badSet` and `Layers.roundDegree` -/

/-- **The bad set of round `j`** (the definition to fill `Layers.badSet`). The named rounds sit
    at `uLenOf C.cs + 0 … + 9`; the branch uses `C.cs` for the offset and returns `∅` when
    `vk.cs ≠ C.cs` (so the offset matches the round degree). -/
def badSet (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p)) (j : ℕ)
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)) :
    Set (Fr p) :=
  if vk.cs = C.cs then
    let env := envOf C inst polys chPrefix
    let ch := chOfPrefix C.cs chPrefix
    if j = uLenOf C.cs then thetaBad env C
    else if j = uLenOf C.cs + 1 then betaBad env C ch.θ polys
    else if j = uLenOf C.cs + 2 then gammaBad env C ch.β
    else if j = uLenOf C.cs + 3 then badTrashAll env C.cs C.n
    else if j = uLenOf C.cs + 4 then yBad env C polys ch
    else if j = uLenOf C.cs + 5 then xBad env C F N polys ch
    else if j = uLenOf C.cs + 6 then x1Bad E C F vk inst ms polys chPrefix
    else if j = uLenOf C.cs + 7 then x2Bad E C F vk inst ms polys chPrefix
    else if j = uLenOf C.cs + 8 then x3Bad E C F vk N inst ms polys chPrefix
    else if j = uLenOf C.cs + 9 then x4Bad E C F vk inst ms polys chPrefix
    else ∅
  else ∅

/-- The degree bound of the `θ` round: the sum of `(w - 1) · u` over the lookups. -/
def thetaDeg (C : Circuit (Fr p)) : ℕ :=
  ∑ l : Fin C.cs.lookups.size,
    ((C.cs.lookups[l.1]'l.2).tableExpressions.size - 1) * C.usable

/-- The degree bound of the permutation `β` round: `M · u - 1`. -/
def permBetaDeg (C : Circuit (Fr p)) : ℕ :=
  C.cs.permutation.columns.size * C.usable - 1

/-- The degree bound of the LogUp `β` round: the sum over lookups of `2(uK + u) - 1`. -/
def logupBetaDeg (C : Circuit (Fr p)) : ℕ :=
  ∑ l : Fin C.cs.lookups.size,
    (2 * (C.usable * (C.cs.lookups[l.1]'l.2).inputExpressions.size + C.usable) - 1)

/-- The degree bound of the `γ` round: `2 · M · u - 1`. -/
def gammaDeg (C : Circuit (Fr p)) : ℕ :=
  2 * (C.cs.permutation.columns.size * C.usable) - 1

/-- The degree bound of the opening `x1` round: `qBound² · batchErr (qBound)`. -/
def x1Deg (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features) : ℕ :=
  qBound C * qBound C * batchErr F E.field (qBound C)

/-- The degree bound of the opening `x2` round: `qBound - 1`. -/
def x2Deg (C : Circuit (Fr p)) : ℕ := qBound C - 1

/-- The factor of the `x3` round: the fibre of the 128-bit cut when truncation is on, else 1. -/
def x3Factor (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) : ℕ :=
  if F.truncatedChallenges then truncMult p E.field.numBits else 1

/-- The degree bound of the opening `x3` round: `(N - 1 + qBound) · x3Factor`. -/
def x3Deg (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features) (N : ℕ) : ℕ :=
  (N - 1 + qBound C) * x3Factor E F

/-- The degree bound of the opening `x4` round: `batchErr (qBound + 1)`. -/
def x4Deg (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features) : ℕ :=
  batchErr F E.field (qBound C + 1)

/-- **The degree bound of round `j`** (the definition to fill `Layers.roundDegree`), a function of
    `E`, `C`, `F`, `N` and `j` only. -/
def roundDegree (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (N : ℕ) (j : ℕ) : ℕ :=
  if j = uLenOf C.cs then thetaDeg C
  else if j = uLenOf C.cs + 1 then permBetaDeg C + logupBetaDeg C
  else if j = uLenOf C.cs + 2 then gammaDeg C
  else if j = uLenOf C.cs + 3 then maxTrashLen C.cs - 1
  else if j = uLenOf C.cs + 4 then idBound C - 1
  else if j = uLenOf C.cs + 5 then C.n + residualBound C F N
  else if j = uLenOf C.cs + 6 then x1Deg E C F
  else if j = uLenOf C.cs + 7 then x2Deg C
  else if j = uLenOf C.cs + 8 then x3Deg E C F N
  else if j = uLenOf C.cs + 9 then x4Deg E C F
  else 0

/-- The number of squeezes of the circuit: the user challenges plus the ten named ones. -/
def roundsC (C : Circuit (Fr p)) : ℕ := uLenOf C.cs + 10

/-! ## 5. The count lemmas -/

/-- **Monotonicity of `batchErr`**: adding zero entries to an error vector does not change its
    bad set, so `batchErr F fc n ≤ batchErr F fc n'` when `n ≤ n'`. -/
theorem batchErr_mono (F : Features) (fc : FieldConsts (Fr p)) {n n' : ℕ} (h : n ≤ n') :
    batchErr F fc n ≤ batchErr F fc n' := by
  classical
  -- Strategy: for each error vector `e` of length `n`, pad it with zeros to length `n'`. The sum
  -- defining the bad set is the same (at `j < n` both weights are `weight F fc c j` by
  -- `batchWeights_getD`; at `j ≥ n` the padded entry is zero), so the count for `e` is at most
  -- `batchErr n'`.
  unfold batchErr
  refine ciSup_le' fun e => ?_
  let e' : Fin n' → Fr p := fun j => if hj : j.1 < n then e.1 ⟨j.1, hj⟩ else 0
  have he' : e' ≠ 0 := by
    intro h0
    apply e.2
    funext j
    have := congrFun h0 ⟨j.1, lt_of_lt_of_le j.2 h⟩
    simpa [e', j.2] using this
  have hsub : {c : Fr p | ∑ j : Fin n, (batchWeights F fc c n).getD j 0 * e.1 j = 0} ⊆
      {c : Fr p | ∑ j : Fin n', (batchWeights F fc c n').getD j 0 * e' j = 0} := by
    intro c hc
    simp only [Set.mem_ofPred_eq] at hc ⊢
    -- split the `n'` sum at `n` and cancel the zero tail
    have hsplit : ∑ j : Fin n', (batchWeights F fc c n').getD j 0 * e' j =
        ∑ j : Fin n, (batchWeights F fc c n').getD j 0 * e.1 j := by
      let eN : ℕ → Fr p := fun j => if hj : j < n' then e' ⟨j, hj⟩ else 0
      have heN : ∀ j : Fin n', eN ↑j = e' j := by
        intro j
        simp [eN, j.2]
      have h1a : ∑ j : Fin n', (batchWeights F fc c n').getD j 0 * e' j =
          ∑ j : Fin n', (batchWeights F fc c n').getD (j : ℕ) 0 * eN ↑j :=
        Finset.sum_congr rfl fun j _ => by rw [heN j]
      have h1 : ∑ j : Fin n', (batchWeights F fc c n').getD j 0 * e' j =
          ∑ j ∈ Finset.range n', (batchWeights F fc c n').getD j 0 * eN j := by
        rw [h1a, Fin.sum_univ_eq_sum_range
          (fun j => (batchWeights F fc c n').getD j 0 * eN j) n']
      have h2 : ∑ j ∈ Finset.range n', (batchWeights F fc c n').getD j 0 * eN j =
          ∑ j : Fin n, (batchWeights F fc c n').getD j 0 * e.1 j := by
        have hsplit' : ∑ j ∈ Finset.range n', (batchWeights F fc c n').getD j 0 * eN j =
            ∑ j ∈ Finset.range n, (batchWeights F fc c n').getD j 0 * eN j +
              ∑ j ∈ Finset.range (n' - n), (batchWeights F fc c n').getD (n + j) 0 *
                eN (n + j) := by
          have h0 := Finset.sum_range_add
            (fun j => (batchWeights F fc c n').getD j 0 * eN j) n (n' - n)
          rwa [Nat.add_sub_cancel' h] at h0
        rw [hsplit']
        have htail : ∑ j ∈ Finset.range (n' - n),
            (batchWeights F fc c n').getD (n + j) 0 * eN (n + j) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hjlt : n + j < n' := by have := Finset.mem_range.1 hj; omega
          have hjn : ¬ n + j < n := by omega
          simp [eN, e', hjlt, hjn]
        rw [htail, add_zero]
        rw [← Fin.sum_univ_eq_sum_range
          (fun j => (batchWeights F fc c n').getD j 0 * eN j) n]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hjn' : (j : ℕ) < n' := lt_of_lt_of_le j.2 h
        simp [eN, e', j.2, hjn']
      exact h1.trans h2
    rw [hsplit]
    have hweights : (∑ j : Fin n, (batchWeights F fc c n').getD j 0 * e.1 j) =
        ∑ j : Fin n, (batchWeights F fc c n).getD j 0 * e.1 j :=
      Finset.sum_congr rfl fun j _ => by
        have hj : (j : ℕ) < n' := lt_of_lt_of_le j.2 h
        rw [batchWeights_getD F fc c (n := n') (j := (j : ℕ)) hj,
          batchWeights_getD F fc c (n := n) (j := (j : ℕ)) j.2]
    rw [hweights]
    exact hc
  refine (Set.ncard_le_ncard hsub (Set.toFinite _)).trans ?_
  exact ncard_le_batchErr F fc n' e' he'

/-! ## 6. Counts of the round bad sets -/

/-- **The `x3` count with the cut fibre**: `atMost_bad3` with `fibreMax (x3Of F fc)` replaced by
    `truncMult p fc.numBits` using `card_truncate_fibre_le`. -/
theorem atMost_bad3_bound (Γ : Grouped p) (F : Features) (fc : FieldConsts (Fr p))
    (w1 : ℕ → Fr p) (x2 : Fr p) (f : Polynomial (Fr p)) :
    AtMost (Γ.bad3 F fc w1 x2 f)
      ((Γ.G w1 x2 f).natDegree *
        (if F.truncatedChallenges then truncMult p fc.numBits else 1)) := by
  by_cases hG : Γ.G w1 x2 f = 0
  · exact (atMost_empty _).mono (fun c hc => absurd hG hc.1) (Nat.zero_le _)
  · cases htr : F.truncatedChallenges with
    | true =>
        have hsub : Γ.bad3 F fc w1 x2 f ⊆
            truncate fc.numBits ⁻¹' {c : Fr p | (Γ.G w1 x2 f).eval c = 0} := by
          intro r hr
          simp only [Grouped.bad3, Set.mem_ofPred_eq, x3Of, htr] at hr
          simp only [Set.mem_preimage, Set.mem_ofPred_eq]
          exact hr.2
        have hp := (atMost_roots hG).preimage (truncate fc.numBits)
          (fun c _ => card_truncate_fibre_le (p := p) fc.numBits c)
        simpa [htr] using hp.mono hsub le_rfl
    | false =>
        have hsub : Γ.bad3 F fc w1 x2 f ⊆ {c : Fr p | (Γ.G w1 x2 f).eval c = 0} := by
          intro r hr
          simp only [Grouped.bad3, Set.mem_ofPred_eq, x3Of, htr] at hr ⊢
          exact hr.2
        have hp : AtMost (Γ.bad3 F fc w1 x2 f) (Γ.G w1 x2 f).natDegree :=
          (atMost_roots hG).mono hsub le_rfl
        simpa [htr] using hp

/-- **The `θ` count**: union over lookups of `badTheta`; empty where the width condition fails. -/
theorem thetaBad_atMost (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) :
    AtMost (thetaBad env C) (thetaDeg C) := by
  have h : ∀ l : Fin C.cs.lookups.size,
      AtMost (let L := C.cs.lookups[l.1]'l.2
        let R := lookupRows env L
        if _h : WidthUniform C.usable L.tableExpressions.size R then badTheta C.usable R else ∅)
        (((C.cs.lookups[l.1]'l.2).tableExpressions.size - 1) * C.usable) := by
    intro l
    dsimp only
    by_cases hw : WidthUniform C.usable (C.cs.lookups[l.1]'l.2).tableExpressions.size
        (lookupRows env (C.cs.lookups[l.1]'l.2))
    · rw [dif_pos hw]
      exact atMost_badTheta hw
    · rw [dif_neg hw]
      exact (atMost_empty _).mono subset_rfl (Nat.zero_le _)
  have := AtMost.iUnion h
  simpa [thetaBad, thetaDeg] using this

/-- **The permutation `β` count**: `M · u - 1`, empty without the permutation guard. -/
theorem permBetaBad_atMost (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) :
    AtMost (permBetaBad env C) (permBetaDeg C) := by
  unfold permBetaBad permBetaDeg
  by_cases hg : permGuard C
  · rw [dif_pos hg]
    have hjoins : Joins (permTau C) (permEdges C) := by
      intro e he
      simp only [permEdges, List.mem_map] at he
      obtain ⟨c, -, rfl⟩ := he
      exact ⟨1, by simp⟩
    have hAt := Permutation.atMost_badBeta (permEdges C) (permColVal env C)
      (cellLabel_injective hg.1) hjoins
    have hcard : Fintype.card (Permutation.Cell C.cs.permutation.columns.size C.usable) =
        C.cs.permutation.columns.size * C.usable := by
      simp [Permutation.Cell, Fintype.card_prod]
    rwa [hcard] at hAt
  · rw [dif_neg hg]
    exact atMost_empty _

/-- **The permutation `γ` count**: `2 · M · u - 1`, empty without the permutation guard. -/
theorem permGammaBad_atMost (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) (β : Fr p) :
    AtMost (permGammaBad env C β) (gammaDeg C) := by
  unfold permGammaBad gammaDeg
  by_cases hg : permGuard C
  · rw [dif_pos hg]
    have hAt := Permutation.atMost_badGamma (permEdges C) (permColVal env C)
      (cellLabel C.δ C.ω) (permTau C) β
    have hcard : Fintype.card (Permutation.Cell C.cs.permutation.columns.size C.usable) =
        C.cs.permutation.columns.size * C.usable := by
      simp [Permutation.Cell, Fintype.card_prod]
    rwa [hcard] at hAt
  · rw [dif_neg hg]
    exact atMost_empty _

/-- **The LogUp `β` count**: union over lookups with the `ZMod p` count (no characteristic
    hypothesis needed). -/
theorem logupBetaBad_atMost (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) (θ : Fr p)
    (polys : ℕ → Polynomial (Fr p)) :
    AtMost (logupBetaBad env C θ polys) (logupBetaDeg C) := by
  have h : ∀ l : Fin C.cs.lookups.size,
      AtMost (let L := C.cs.lookups[l.1]'l.2
        let R := lookupRows env L
        let m : ℕ → Fr p := fun i => (polys (idxLookupMC C l.1)).eval (env.ω ^ i)
        if _h : C.usable < C.n ∧ SelectorBoolean C.usable R then
          badBeta C.usable C.n (fun _ : Fin L.inputExpressions.size => ()) R θ m else ∅)
        (2 * (C.usable * (C.cs.lookups[l.1]'l.2).inputExpressions.size + C.usable) - 1) := by
    intro l
    dsimp only
    by_cases hg : C.usable < C.n ∧
        SelectorBoolean C.usable (lookupRows env (C.cs.lookups[l.1]'l.2))
    · rw [dif_pos hg]
      have hAt := atMost_badBetaVals_zmod (p := p) (u := C.usable) (n := C.n)
        (chunkOf := fun _ : Fin (C.cs.lookups[l.1]'l.2).inputExpressions.size => ())
        hg.1
        (s := (lookupRows env (C.cs.lookups[l.1]'l.2)).sel)
        (f := fun i j => Logup.compress θ ((lookupRows env (C.cs.lookups[l.1]'l.2)).input i j))
        (t := fun i => Logup.compress θ ((lookupRows env (C.cs.lookups[l.1]'l.2)).table i))
        (m := fun i => (polys (idxLookupMC C l.1)).eval (env.ω ^ i)) hg.2
      simpa [Logup.badBeta, Fintype.card_fin] using hAt
    · rw [dif_neg hg]
      exact (atMost_empty _).mono subset_rfl (Nat.zero_le _)
  have := AtMost.iUnion h
  simpa [logupBetaBad, logupBetaDeg] using this

/-- **The `β` count**: union of the permutation and LogUp bounds. -/
theorem betaBad_atMost (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) (θ : Fr p)
    (polys : ℕ → Polynomial (Fr p)) :
    AtMost (betaBad env C θ polys) (permBetaDeg C + logupBetaDeg C) := by
  unfold betaBad
  exact (permBetaBad_atMost env C).union (logupBetaBad_atMost env C θ polys)

/-- **The `γ` count**. -/
theorem gammaBad_atMost (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) (β : Fr p) :
    AtMost (gammaBad env C β) (gammaDeg C) :=
  permGammaBad_atMost env C β

/-- **The `y` count**: `badY` on the flat identity list, under the length bound. -/
theorem yBad_atMost (env : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (ch : Challenges (Fr p)) :
    AtMost (yBad env C polys ch) (idBound C - 1) := by
  unfold yBad
  by_cases h : (flatIdentities env C polys ch).length ≤ idBound C
  · rw [dif_pos h]
    have hAt := atMost_badY env.ω C.n (flatIdentities env C polys ch)
    exact hAt.mono subset_rfl (Nat.sub_le_sub_right h 1)
  · rw [dif_neg h]
    exact atMost_empty _

/-- **The `x` count**: `badX` under the primitive-root and residual-degree guards. -/
theorem xBad_atMost (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) (F : Features) (N : ℕ)
    (polys : ℕ → Polynomial (Fr p)) (ch : Challenges (Fr p)) :
    AtMost (xBad env C F N polys ch) (C.n + residualBound C F N) := by
  unfold xBad
  let I := flatIdentities env C polys ch
  let Npoly := combine I ch.y
  let h := limbPolys C F polys
  let R := Npoly - (X ^ C.n - 1) * recombine C.n h
  by_cases hg : IsPrimitiveRoot env.ω C.n ∧ R.natDegree ≤ residualBound C F N
  · rw [dif_pos hg]
    have hn : 0 < C.n := by simpa [Circuit.n] using Nat.two_pow_pos C.k
    exact atMost_badX hg.1 hn Npoly h hg.2
  · rw [dif_neg hg]
    exact atMost_empty _

/-! ## 7. Counts of the opening rounds -/

/-- A bound on the `x1` sum under `openingGuard1`. -/
theorem sum_bad1_le (Γ : Grouped p) (F : Features) (fc : FieldConsts (Fr p))
    (C : Circuit (Fr p)) (hΓ : openingGuard1 Γ C) :
    (∑ i : Fin Γ.m, (Γ.pts i).card * batchErr F fc (Γ.n i)) ≤
      qBound C * qBound C * batchErr F fc (qBound C) := by
  have hterm : ∀ i : Fin Γ.m,
      (Γ.pts i).card * batchErr F fc (Γ.n i) ≤ qBound C * batchErr F fc (qBound C) := by
    intro i
    exact Nat.mul_le_mul (hΓ.2.1 i) (batchErr_mono F fc (hΓ.2.2 i))
  have hsum : (∑ i : Fin Γ.m, (Γ.pts i).card * batchErr F fc (Γ.n i)) ≤
      ∑ _i : Fin Γ.m, qBound C * batchErr F fc (qBound C) :=
    Finset.sum_le_sum fun i _ => hterm i
  have hcard : (∑ _i : Fin Γ.m, qBound C * batchErr F fc (qBound C)) =
      Γ.m * (qBound C * batchErr F fc (qBound C)) := by simp
  rw [hcard] at hsum
  refine hsum.trans ?_
  calc Γ.m * (qBound C * batchErr F fc (qBound C))
      ≤ qBound C * (qBound C * batchErr F fc (qBound C)) :=
        Nat.mul_le_mul_right _ hΓ.1
    _ = qBound C * qBound C * batchErr F fc (qBound C) := by ring

/-- **The `x1` count**: `bad1` under `openingGuard1`. -/
theorem x1BadAtMost (Γ : Grouped p) (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (hΓ : openingGuard1 Γ C) :
    AtMost (Γ.bad1 F E.field) (x1Deg E C F) := by
  unfold x1Deg
  exact (Γ.atMost_bad1 F E.field).mono subset_rfl (sum_bad1_le Γ F E.field C hΓ)

/-- **The `x2` count**: `bad2` under the bound on the number of sets. -/
theorem x2BadAtMost (Γ : Grouped p) (C : Circuit (Fr p)) (w1 : ℕ → Fr p)
    (hΓ : Γ.m ≤ qBound C) :
    AtMost (Γ.bad2 w1) (x2Deg C) := by
  unfold x2Deg
  exact (Γ.atMost_bad2 w1).mono subset_rfl (by omega)

/-- **The `x3` count**: `bad3` under the degree and point bounds, through the cut fibre bound. -/
theorem x3BadAtMost (Γ : Grouped p) (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (N : ℕ) (w1 : ℕ → Fr p) (x2 : Fr p) (f : Polynomial (Fr p))
    (hN : 1 ≤ N) (hP : ∀ i j, (Γ.poly i j).natDegree < N) (hf : f.natDegree < N)
    (hpts : Γ.allPts.card ≤ qBound C) :
    AtMost (Γ.bad3 F E.field w1 x2 f) (x3Deg E C F N) := by
  have hdeg : (Γ.G w1 x2 f).natDegree ≤ N - 1 + qBound C := by
    have h1 := Grouped.natDegree_G_le (Γ := Γ) w1 x2 f N hN hP hf
    exact h1.trans (Nat.add_le_add_left hpts _)
  have hAt := atMost_bad3_bound Γ F E.field w1 x2 f
  have hbound : (Γ.G w1 x2 f).natDegree * x3Factor E F ≤
      (N - 1 + qBound C) * x3Factor E F :=
    Nat.mul_le_mul_right _ hdeg
  exact (hAt.mono subset_rfl hbound).mono subset_rfl (le_of_eq (by unfold x3Deg; rfl))

/-- **The `x4` count**: `bad4` under the bound on the number of sets. -/
theorem x4BadAtMost (Γ : Grouped p) (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (w1 : ℕ → Fr p) (x2 x3 : Fr p) (u : Fin Γ.m → Fr p)
    (f : Polynomial (Fr p)) (hΓ : Γ.m ≤ qBound C) :
    AtMost (Γ.bad4 F E.field w1 x2 x3 u f) (x4Deg E C F) := by
  unfold x4Deg
  have hAt := Γ.atMost_bad4 F E.field w1 x2 x3 u f
  have hmono := batchErr_mono F E.field (n := Γ.m + 1) (n' := qBound C + 1) (by omega)
  exact hAt.mono subset_rfl hmono

/-! ## 8. The headline and the record -/

/-- **Each round's bad set is at most its degree** (SPEC §6.3): the per-round proof. -/
theorem badSets_small (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p)) (j : ℕ)
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)) :
    AtMost (badSet E C F vk N inst j ms polys chPrefix)
      (roundDegree E C F N j) := by
  -- Strategy: unfold both definitions. If `vk.cs ≠ C.cs` the bad set is empty. Otherwise peel
  -- the ten round offsets; each branch is one of the count lemmas above (with its guard), and
  -- the default branch is the empty set.
  unfold badSet roundDegree
  by_cases hcs : vk.cs = C.cs
  · simp only [if_pos hcs]
    by_cases h0 : j = uLenOf C.cs
    · simp only [if_pos h0, if_pos h0]
      exact thetaBad_atMost (envOf C inst polys chPrefix) C
    simp only [if_neg h0]
    by_cases h1 : j = uLenOf C.cs + 1
    · simp only [if_pos h1, if_pos h1]
      exact betaBad_atMost (envOf C inst polys chPrefix) C
        (chOfPrefix C.cs chPrefix).θ polys
    simp only [if_neg h1]
    by_cases h2 : j = uLenOf C.cs + 2
    · simp only [if_pos h2, if_pos h2]
      exact gammaBad_atMost (envOf C inst polys chPrefix) C (chOfPrefix C.cs chPrefix).β
    simp only [if_neg h2]
    by_cases h3 : j = uLenOf C.cs + 3
    · simp only [if_pos h3, if_pos h3]
      exact atMost_badTrashAll (envOf C inst polys chPrefix) C.cs C.n
    simp only [if_neg h3]
    by_cases h4 : j = uLenOf C.cs + 4
    · simp only [if_pos h4, if_pos h4]
      exact yBad_atMost (envOf C inst polys chPrefix) C polys (chOfPrefix C.cs chPrefix)
    simp only [if_neg h4]
    by_cases h5 : j = uLenOf C.cs + 5
    · simp only [if_pos h5, if_pos h5]
      exact xBad_atMost (envOf C inst polys chPrefix) C F N polys (chOfPrefix C.cs chPrefix)
    simp only [if_neg h5]
    by_cases h6 : j = uLenOf C.cs + 6
    · simp only [if_pos h6, if_pos h6]
      unfold x1Bad
      by_cases hg : openingGuard1 (openingGrouped E C F vk inst ms polys chPrefix) C
      · rw [dif_pos hg]
        exact x1BadAtMost (openingGrouped E C F vk inst ms polys chPrefix) E C F hg
      · rw [dif_neg hg]
        exact atMost_empty _
    simp only [if_neg h6]
    by_cases h7 : j = uLenOf C.cs + 7
    · simp only [if_pos h7, if_pos h7]
      unfold x2Bad
      by_cases hg : (openingGrouped E C F vk inst ms polys chPrefix).m ≤ qBound C
      · rw [dif_pos hg]
        exact x2BadAtMost (openingGrouped E C F vk inst ms polys chPrefix) C
          (weight F E.field (chOfPrefix C.cs chPrefix).x1) hg
      · rw [dif_neg hg]
        exact atMost_empty _
    simp only [if_neg h7]
    by_cases h8 : j = uLenOf C.cs + 8
    · simp only [if_pos h8, if_pos h8]
      unfold x3Bad
      by_cases hg : 1 ≤ N ∧
          (∀ i j, ((openingGrouped E C F vk inst ms polys chPrefix).poly i j).natDegree < N) ∧
          (polys (idxFCom vk F)).natDegree < N ∧
          (openingGrouped E C F vk inst ms polys chPrefix).allPts.card ≤ qBound C
      · rw [dif_pos hg]
        exact x3BadAtMost (openingGrouped E C F vk inst ms polys chPrefix) E C F N
          (weight F E.field (chOfPrefix C.cs chPrefix).x1) (chOfPrefix C.cs chPrefix).x2
          (polys (idxFCom vk F)) hg.1 hg.2.1 hg.2.2.1 hg.2.2.2
      · rw [dif_neg hg]
        exact atMost_empty _
    simp only [if_neg h8]
    by_cases h9 : j = uLenOf C.cs + 9
    · simp only [if_pos h9, if_pos h9]
      unfold x4Bad
      by_cases hg : (openingGrouped E C F vk inst ms polys chPrefix).m ≤ qBound C
      · rw [dif_pos hg]
        exact x4BadAtMost (openingGrouped E C F vk inst ms polys chPrefix) E C F
          (weight F E.field (chOfPrefix C.cs chPrefix).x1) (chOfPrefix C.cs chPrefix).x2
          (chOfPrefix C.cs chPrefix).x3
          (fun i => (Abstract.Abs.parse vk F ms).qEvals.getD i.1 0)
          (polys (idxFCom vk F)) hg
      · rw [dif_neg hg]
        exact atMost_empty _
    simp only [if_neg h9, if_neg h9]
    exact atMost_empty _
  · simp only [if_neg hcs]
    exact atMost_empty _

/-- The pending fields of the record: our `badSet` and `roundDegree`, `rounds` the number of
    squeezes, and placeholder values for the other (not read by `BadSetsSmall`) pending fields. -/
def badPending (p : ℕ) [Fact (Nat.Prime p)] (G₁ G₂ Gₜ : Type)
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ] :
    Pending p G₁ G₂ Gₜ where
  badSet := fun E C F vk N inst j ms polys chPrefix =>
    badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst j ms polys
      chPrefix
  roundDegree := fun E C F N j =>
    roundDegree (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F N j
  errPoly := fun _ _ _ _ _ _ _ _ _ => 0
  Prover := fun _ _ _ => Unit
  ksExperiment := fun _ _ _ _ => 0
  rootAdvantage := fun _ _ _ _ => 0
  rounds := fun C => roundsC C
  roundError := fun _ _ _ => 0

/-- **The bad sets are small** for the record built from `badSet` and `roundDegree`. -/
theorem badSetsSmall_ofLayers :
    Statements.BadSetsSmall (Layers.ofLayers (badPending (p := p) (G₁ := G₁) (G₂ := G₂)
      (Gₜ := Gₜ) (P := P))) := by
  intro E C F vk N inst j ms polys chPrefix _
  simpa [Layers.ofLayers, badPending] using
    (badSets_small (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N inst j ms polys chPrefix)

/-- The trash branch of `badSet` is exactly the layer's `badTrashAll` on the prefix
    environment (an adapter for the wiring of `Layers.BadChallenge`). -/
theorem badSet_trash (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (N : ℕ) (inst : Array (Fr p)) (j : ℕ)
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p))
    (hcs : vk.cs = C.cs) (hj : j = uLenOf C.cs + 3) :
    badSet E C F vk N inst j ms polys chPrefix =
      badTrashAll (envOf C inst polys chPrefix) C.cs C.n := by
  have h0 : ¬ (uLenOf C.cs + 3 = uLenOf C.cs) := by omega
  have h1 : ¬ (uLenOf C.cs + 3 = uLenOf C.cs + 1) := by omega
  have h2 : ¬ (uLenOf C.cs + 3 = uLenOf C.cs + 2) := by omega
  simp only [badSet, hcs, hj, if_pos, if_neg h0, if_neg h1, if_neg h2]

/-! ## 9. A toy bad set is not the whole field -/

section Toy

/-- A prime field for the toy example. -/
local instance fact17Bad : Fact (Nat.Prime 17) := ⟨by norm_num⟩

/-- The toy trash argument: selector `1`, two constant constraints `1`. -/
abbrev toyTrashArg : TrashArgument (ZMod 17) :=
  { name := "t", selector := .constant 1,
    constraintExpressions := #[.constant 1, .constant 1] }

/-- A toy constraint system with one trash argument. -/
def toyTrashCs : ConstraintSystem (ZMod 17) :=
  { ConstraintSystem.default (F := ZMod 17) with trashcans := #[toyTrashArg] }

/-- A toy polynomial environment: two rows (`ω = -1`), constant zero columns. -/
abbrev toyTrashEnv : PolyEnv (ZMod 17) :=
  { ω := 16, fixed := fun _ => 0, advice := fun _ => 0, inst := fun _ => 0,
    chal := fun _ => 0 }

/-- The toy trash identity is the constant `r + 1`, for every trash polynomial `t`. -/
theorem toyTrash_identity_eval (r : ZMod 17) (t : Polynomial (ZMod 17)) (x : ZMod 17) :
    (trashIdentity toyTrashEnv toyTrashArg r t).eval x = r + 1 := by
  unfold trashIdentity trashCompressed
  simp only [eval_sub, eval_mul, eval_one, eval_finsetSum, eval_C]
  simp only [Array.size, List.length_cons, List.length_nil]
  rw [Fin.sum_univ_two]
  simp [toyTrashEnv, toyTrashArg, denotePoly]

/-- The trash relation of the toy argument fails on row 0. -/
theorem toyTrash_not_holds : ¬ TrashHoldsOn toyTrashEnv toyTrashArg 2 := by
  intro h
  have hsel : (denotePoly toyTrashEnv toyTrashArg.selector).eval (toyTrashEnv.ω ^ 0) = 1 := by
    simp [toyTrashEnv, toyTrashArg, denotePoly]
  have h0 := h 0 (by decide) hsel
  have hc : Expression.constant (1 : ZMod 17) ∈ toyTrashArg.constraintExpressions := by
    simp [toyTrashArg]
  have hval := h0 _ hc
  simp [toyTrashEnv, denotePoly] at hval

/-- At challenge `r = 16 = -1` the compressed trash identity vanishes on both rows, with
    `t = 0`. -/
theorem toyTrash_zeroOnRows :
    ZeroOnRows toyTrashEnv.ω 2 (trashIdentity toyTrashEnv toyTrashArg (16 : ZMod 17) 0) := by
  intro i hi
  rw [toyTrash_identity_eval]
  decide

/-- `16` is in the toy trash bad set. -/
theorem toyTrash_16_mem : (16 : ZMod 17) ∈ badTrashAll toyTrashEnv toyTrashCs 2 := by
  refine ⟨?_, ?_⟩
  · intro τ hτ
    have hτ' : τ = toyTrashArg := by simpa [toyTrashCs, toyTrashArg] using hτ
    subst hτ'
    exact ⟨0, toyTrash_zeroOnRows⟩
  · intro hall
    exact toyTrash_not_holds (hall _ (by simp [toyTrashCs, toyTrashArg]))

/-- `0` is not in the toy trash bad set. -/
theorem toyTrash_0_not_mem : (0 : ZMod 17) ∉ badTrashAll toyTrashEnv toyTrashCs 2 := by
  intro hbad
  obtain ⟨hzero, -⟩ := hbad
  have hmem : toyTrashArg ∈ toyTrashCs.trashcans := by simp [toyTrashCs, toyTrashArg]
  obtain ⟨t, ht⟩ := hzero toyTrashArg hmem
  have hrow := ht 0 (by decide)
  rw [toyTrash_identity_eval] at hrow
  norm_num at hrow

/-- **The toy trash bad set is not the whole field**: `16` is in it and `0` is not. -/
example : (16 : ZMod 17) ∈ badTrashAll toyTrashEnv toyTrashCs 2 ∧
    (0 : ZMod 17) ∉ badTrashAll toyTrashEnv toyTrashCs 2 :=
  ⟨toyTrash_16_mem, toyTrash_0_not_mem⟩

/-- The toy trash bad set is not `Set.univ`. -/
example : badTrashAll toyTrashEnv toyTrashCs 2 ≠ Set.univ := by
  intro h
  exact toyTrash_0_not_mem (by rw [h]; exact Set.mem_univ _)

end Toy

end Midfall.Security.Assembly
