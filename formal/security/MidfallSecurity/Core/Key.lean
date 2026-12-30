import MidfallSecurity.Core.Relation
import Midfall.Reference.Exec.Kzg.Msm
import Midfall.Reference.Exec.Kzg.Params
import Midfall.Reference.Exec.Native
import Midfall.Spec.Assumptions.Codec
import Midfall.Spec.Quotient
import Midfall.Spec.Schedule
import Midfall.Proofs.Algebra.Stages.TranscriptStep
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# Core.Key: the key of a circuit, the environment, the setup, coefficients (CRUDE)

## What this file is
SECURITY-SPEC §5.5 to §5.7: `commit`, `SrsOf`, `EnvOk`, `DeltaOf`, `DomainOk`, `KeyShape`,
`SelectorsLinear`, `QueriesConsistent`, `LookupSelectorsBoolean`, `PermutationOk`, `KeyOf`, `Rep`,
`Reps`, `extract`.

## What it is for
The hypotheses of T1 to T4 on the key, the environment and the setup, and the data the algebraic
group model supplies.

## Where it sits
Imports `Core/Relation.lean`, the Reference (`gsmul`, `ParamsVerifierKZG`, `VerifierEnv`), the
existing key predicates `TraceKey` (`Proofs/Algebra/Stages/TranscriptStep.lean`), `PointSetsFixed`
(`Spec/Schedule.lean`), `Expression.readable`, `firstSimple`, `quotientPolys` (`Spec/Quotient.lean`),
and `G1CodecLaws` (`Spec/Assumptions/Codec.lean`).

## The main declarations
`commit`, `SrsOf`, `EnvOk`, `DeltaOf`, `DomainOk`, `KeyShape`, `SelectorsLinear`,
`QueriesConsistent`, `LookupSelectorsBoolean`, `PermutationOk`, `maxLookupInputs`, `KeyOf`, `Rep`,
`RepOf`, `Reps`, `Reps.poly`, `adviceCommitOrder`, `advicePos`, `extract`, `advicePos_of_order`,
`advicePos_eq_none_of_le`, `extract_advice_of_order`.

## How to read it
`KeyOf C F τ N vk`: `vk` is the key of circuit `C` for the profile `F` under the setup secret `τ`,
with an SRS of `N` powers. **Difference from SPEC §5.5: `KeyOf` takes `F`**, because `KeyShape`
does (`TraceKey`, `PointSetsFixed` and `CountsAgree` depend on the profile), as T1 already writes
`KeyShape vk F`.

## What it does not do
CRUDE SKELETON (2026-12-24). Fields flagged `CRUDE` are first versions to be checked by the layer
that consumes them (A for `KeyShape`, C for `PermutationOk`, D for `LookupSelectorsBoolean` and
`maxLookupInputs`, I for satisfiability). No example shows `KeyOf` satisfiable yet.
-/

set_option autoImplicit false

open Polynomial Midfall.Halo2

namespace Midfall.Security

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ### Commitments, setup, environment -/

/-- The KZG commitment of `f` under the secret `τ`: `[f(τ)]₁ = gsmul (f.eval τ) g₁`. -/
noncomputable def commit (τ : Fr p) (f : (Fr p)[X]) : G₁ :=
  gsmul (f.eval τ) P.g₁

/-- The verifier parameters are those of the setup with secret `τ`: `[1]₂` and `[τ]₂`. -/
def SrsOf (τ : Fr p) (params : ParamsVerifierKZG G₁ G₂) : Prop :=
  params = ParamsVerifierKZG.ofParams (G₁ := G₁) P.g₂ (gsmul τ P.g₂)

/-- What the statements need of the environment and the features. -/
structure EnvOk (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) : Prop where
  /-- A scalar fits in 32 bytes. -/
  small : p ≤ 2 ^ 256
  /-- The point codec is lawful (canonical, round-trips). -/
  codec : Midfall.Assumptions.G1CodecLaws E.g1
  /-- No dummy queries in the multi-open (deployed value). -/
  dummy : E.dummyQueries = false
  /-- Committed instances on (deployed value). -/
  committed : F.committedInstances = true

/-- The environment's `delta` is the circuit's `δ`. **Not in SPEC §5**: the verifier reads
    `E.delta`, the circuit carries `δ`, and neither `EnvOk` nor `KeyOf` mentions both. -/
def DeltaOf (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) : Prop := E.delta = C.δ

/-! ### The key -/

/-- The key's domain is the circuit's: `n = 2 ^ k`, `ω` of exact order `n`, its inverse, `1/n`.
    CRUDE: the extended-domain fields are not constrained (the verifier does not read them). -/
structure DomainOk (d : EvaluationDomain (Fr p)) (k : ℕ) (ω : Fr p) : Prop where
  /-- `n = 2 ^ k`. -/
  rows : d.n = 2 ^ k
  /-- The recorded `k`. -/
  logRows : d.k = k
  /-- The generator. -/
  omega : d.omega = ω
  /-- `ω` has order exactly `2 ^ k`. -/
  primitive : IsPrimitiveRoot ω (2 ^ k)
  /-- The recorded inverse. -/
  omegaInv : d.omegaInv = ω⁻¹
  /-- The barycentric weight `1 / n`. -/
  bary : d.barycentricWeight = ((2 ^ k : ℕ) : Fr p)⁻¹

/-- Shape conditions under which `Reference.verify` reads what the key prescribes.
    CRUDE: `TraceKey` (with the plan of the key) and `PointSetsFixed` and the blinding bound; the
    failure-site conditions of `Proofs/Algebra/Stages/QuotientV/Linearize.lean` (query indices in
    range, every tag below `fixedCommitments.size`, ...) are still to be added by layer A. -/
structure KeyShape (vk : VerifyingKey (Fr p) G₁) (F : Features) : Prop where
  /-- The existing first-half key condition, at the key's own plan. -/
  trace : Midfall.Proofs.Algebra.Stages.TraceKey vk F (Midfall.Gen.ProtocolPlan.ofKey vk F)
  /-- The number of point sets does not depend on whether `x = 0`. -/
  pointSets : Midfall.Reference.PointSetsFixed vk F
  /-- The blinding factors compute, and `b + 1 < n` (so the Lagrange rotations are distinct rows). -/
  blinding : ∃ b, vk.cs.blindingFactors = .ok b ∧ b + 1 < vk.n

/-- No query of a simple-selector fixed column. -/
def noSimple {F : Type} (cs : ConstraintSystem F) : Expression F → Bool
  | .fixed q => !cs.hasSimpleSelectorCol q.columnIndex
  | .negated a | .scaled a _ => noSimple cs a
  | .sum a b | .product a b => noSimple cs a && noSimple cs b
  | _ => true

/-- `P` is homogeneous of degree one in the query of column `s` at rotation 0, with no other
    simple-selector query (research 04 §7.2). -/
def linearIn {F : Type} (cs : ConstraintSystem F) (s : ℕ) : Expression F → Bool
  | .fixed q => q.columnIndex == s && q.rotation.int == 0
  | .negated a | .scaled a _ => linearIn cs s a
  | .sum a b => linearIn cs s a && linearIn cs s b
  | .product a b => (linearIn cs s a && noSimple cs b) || (noSimple cs a && linearIn cs s b)
  | _ => false

/-- Every gate is its first simple selector times a selector-free polynomial (SPEC §10.2); lookups
    and trash arguments query no simple-selector column. -/
def SelectorsLinear (C : Circuit (Fr p)) : Prop :=
  (∀ g ∈ C.cs.gates, ∀ Q ∈ g.polys,
    match Midfall.Spec.firstSimple g with
    | some s => linearIn C.cs s.index Q = true ∧ C.cs.hasSimpleSelectorCol s.index = true
    | none => noSimple C.cs Q = true) ∧
  (∀ L ∈ C.cs.lookups, noSimple C.cs L.selector = true ∧
    (∀ ins ∈ L.inputExpressions, ∀ e ∈ ins, noSimple C.cs e = true) ∧
    (∀ e ∈ L.tableExpressions, noSimple C.cs e = true)) ∧
  (∀ T ∈ C.cs.trashcans, noSimple C.cs T.selector = true ∧
    ∀ e ∈ T.constraintExpressions, noSimple C.cs e = true)

/-- Every expression of the quotient is readable: no virtual selector, every query's index names
    its column and rotation, every challenge is declared (research 01, D12). -/
def QueriesConsistent (cs : ConstraintSystem (Fr p)) : Prop :=
  ∀ e ∈ Midfall.Spec.quotientPolys cs, e.readable cs = true

/-- Every lookup selector is `0` or `1` on every row, whatever the assignment (SPEC §10.4).
    CRUDE: stated for all assignments, public inputs and challenges, which holds for selectors
    built from fixed columns; layer D to confirm the form it needs. -/
def LookupSelectorsBoolean (C : Circuit (Fr p)) : Prop :=
  ∀ L ∈ C.cs.lookups, ∀ (chal inst : Array (Fr p)) (w : Assignment (Fr p)), ∀ i < C.n,
    C.denote chal inst w i L.selector = 0 ∨ C.denote chal inst w i L.selector = 1

/-- The permutation is sound to use: `σ` permutes the usable cells, `δ ≠ 0`, the cosets
    `δ^i · H` (`i <` number of permutation columns) are disjoint, and no permutation column is a
    simple-selector column (research 02 §3). CRUDE: layer C to confirm. -/
structure PermutationOk (C : Circuit (Fr p)) : Prop where
  /-- `σ` is a bijection of the usable cells onto themselves. -/
  bij : Set.BijOn C.σ C.permCells C.permCells
  /-- `δ ≠ 0`. -/
  delta_ne_zero : C.δ ≠ 0
  /-- The cosets are disjoint. -/
  cosets : ∀ i, 0 < i → i < C.cs.permutation.columns.size → C.δ ^ (i * C.n) ≠ 1
  /-- No permutation column holds a simple selector. -/
  noSelector : ∀ col ∈ C.cs.permutation.columns,
    (match col.columnType with
     | .fixed => C.cs.hasSimpleSelectorCol col.index
     | _ => false) = false

/-- The largest number of input tuples of a lookup (`K` of SPEC §6.3). CRUDE: layer D to confirm
    which dimension of `inputExpressions` the characteristic bound needs. -/
def maxLookupInputs (C : Circuit (Fr p)) : ℕ :=
  (C.cs.lookups.toList.map (fun L => L.inputExpressions.size)).foldl max 0

/-- Key-local copy of the circuit degree used by the C30 degree bound (equal to
    `Assembly.Bad.circDeg`). -/
def Assembly.keyCircDeg {p : ℕ} [Fact (Nat.Prime p)] (C : Circuit (Fr p)) : ℕ :=
  match C.cs.degree with
  | .ok d => d
  | .error _ => 0

/-- Key-local copy of the largest expression degree (equal to `Assembly.Bad.maxExprDegC`). -/
def Assembly.keyMaxExprDeg {p : ℕ} [Fact (Nat.Prime p)] (C : Circuit (Fr p)) : ℕ :=
  let g := C.cs.gates.toList.flatMap fun gate =>
    gate.polys.toList.map Expression.degree
  let l := C.cs.lookups.toList.flatMap fun L =>
    L.selector.degree :: (L.tableExpressions.toList.map Expression.degree ++
      L.inputExpressions.toList.flatMap fun ins => ins.toList.map Expression.degree)
  let t := C.cs.trashcans.toList.flatMap fun T =>
    T.selector.degree :: T.constraintExpressions.toList.map Expression.degree
  (g ++ l ++ t).foldr max 0

/-- Key-local number of quotient limbs (equal to `Assembly.Bad.quotientLimbsC`). -/
def Assembly.keyQuotientLimbs {p : ℕ} [Fact (Nat.Prime p)] (C : Circuit (Fr p))
    (F : Features) : ℕ :=
  if F.outerSingleHCommitment then 1 else Assembly.keyCircDeg C - 1

include P in
/-- `vk` is the key of circuit `C` for the profile `F` under the setup secret `τ`, with `N` powers
    in the setup. -/
structure KeyOf (C : Circuit (Fr p)) (F : Features) (τ : Fr p) (N : ℕ)
    (vk : VerifyingKey (Fr p) G₁) : Prop where
  /-- The constraint system. -/
  cs : vk.cs = C.cs
  /-- The domain. -/
  domain : DomainOk vk.domain C.k C.ω
  /-- The recorded degree is the computed one. -/
  degree : vk.cs.degree = .ok vk.csDegree
  /-- Every advice query reads an allocated advice column (C24). -/
  adviceQueriesBound : ∀ q ∈ vk.cs.adviceQueries.toList, q.1.index < vk.cs.numAdviceColumns
  /-- Every fixed query reads an allocated fixed column (C24). -/
  fixedQueriesBound : ∀ q ∈ vk.cs.fixedQueries.toList, q.1.index < vk.cs.numFixedColumns
  /-- Every permutation column has a current-row query (C24). -/
  permQueried : Midfall.Gen.permQueried vk.cs = true
  /-- Fixed commitment `c` commits to the interpolation of fixed column `c`. -/
  fixed : ∀ c < C.cs.numFixedColumns,
    vk.fixedCommitments[c]? = some (commit (P := P) τ (C.fixedPoly c))
  /-- The fixed commitments are exactly the fixed columns (C29). -/
  fixedSize : vk.fixedCommitments.size = C.cs.numFixedColumns
  /-- The circuit degree is bounded by the residual exponent count (C30). -/
  degreeBound : Midfall.Security.Assembly.keyCircDeg C ≤
    (Midfall.Security.Assembly.keyMaxExprDeg C + 2) *
      (Midfall.Security.Assembly.keyQuotientLimbs C F + 1)
  /-- Sigma commitment `j` commits to the sigma polynomial of column `j`. -/
  sigma : ∀ j < C.cs.permutation.columns.size,
    vk.permutation.commitments[j]? = some (commit (P := P) τ (C.sigmaPoly j))
  /-- The setup is long enough for the key's polynomials (all of degree `< n`). -/
  fits : C.n ≤ N
  /-- The shape conditions. -/
  shape : KeyShape vk F
  /-- Gates are linear in their selectors (SPEC §10.2). -/
  selectors : SelectorsLinear C
  /-- Query indices agree with query nodes. -/
  queries : QueriesConsistent C.cs
  /-- Lookup selectors are boolean (SPEC §10.4). -/
  boolean : LookupSelectorsBoolean C
  /-- Every lookup input tuple has the table width (C31). -/
  lookupWidth : ∀ L ∈ C.cs.lookups, ∀ ins ∈ L.inputExpressions,
    ins.size = L.tableExpressions.size
  /-- The permutation conditions. -/
  perm : PermutationOk C
  /-- LogUp's characteristic bound. -/
  char : C.usable * maxLookupInputs C < p

/-! ### Coefficients (the algebraic group model) -/

/-- The advice columns in the order a proof commits to them: phase by phase
    (`ConstraintSystem.phases`), in column order inside a phase (`Schedule.phaseColumns`). These
    are the first messages of the read schedule (`Schedule.commitReads`), one point each. Used by
    `advicePos` (statement change C15). -/
def adviceCommitOrder {F : Type} (cs : ConstraintSystem F) : List ℕ :=
  cs.phases.flatMap (Midfall.Reference.Schedule.phaseColumns cs)

/-- The position of advice column `c`'s commitment among the messages of a proof: its index in
    `adviceCommitOrder`, or `none` if the column is not committed (no phase, or not an advice
    column). Used by `extract` (statement change C15). -/
def advicePos {F : Type} (cs : ConstraintSystem F) (c : ℕ) : Option ℕ :=
  (adviceCommitOrder cs).idxOf? c

/-- **In phase order, column `c` is message `c`.**

    * In words: if the commitments of the advice columns come in column order
      (`VerifyingKey.WellFormed.advicePhaseColumnOrder`, unfolded), then advice column `c` below
      `numAdviceColumns` is committed at position `c`, and no other column is committed.
    * Hypotheses: `h`, the order condition; `hc`, a column index below the number of columns.
    * Does not say: anything for keys out of phase order.
    * Proof: `List.idxOf?_eq_some_iff` on `List.range`. -/
theorem advicePos_of_order {F : Type} {cs : ConstraintSystem F}
    (h : adviceCommitOrder cs = List.range cs.numAdviceColumns) {c : ℕ}
    (hc : c < cs.numAdviceColumns) : advicePos cs c = some c := by
  -- Entry `j` of `List.range n` is `j`, so `c` is first found at `c`.
  rw [advicePos, h, List.idxOf?_eq_some_iff]
  refine ⟨by simpa using hc, by simp, fun j hj => ?_⟩
  simp only [List.getElem_range]
  omega

/-- **Only advice columns are committed.**

    * In words: a column index at or past `numAdviceColumns` has no position among the
      commitments, so `extract` reads it as `0`.
    * Hypotheses: `hc`, the index is not an advice column.
    * Does not say: that every advice column is committed (a column with no phase is not).
    * Proof: every entry of `adviceCommitOrder` comes from `List.range numAdviceColumns`
      (`Schedule.phaseColumns`), so `c` is not in it (`List.idxOf?_eq_none_iff`). -/
theorem advicePos_eq_none_of_le {F : Type} {cs : ConstraintSystem F} {c : ℕ}
    (hc : cs.numAdviceColumns ≤ c) : advicePos cs c = none := by
  -- A member of `adviceCommitOrder` is some `a < numAdviceColumns` kept by the filter.
  rw [advicePos, List.idxOf?_eq_none_iff]
  intro hmem
  simp only [adviceCommitOrder, Midfall.Reference.Schedule.phaseColumns, List.mem_flatMap,
    List.mem_filterMap, List.mem_range] at hmem
  obtain ⟨_, _, a, ha, hsome⟩ := hmem
  split_ifs at hsome with h
  simp only [Option.some.injEq] at hsome
  omega

section Coefficients

include P

/-- Coefficients for one `G₁` element over the setup `[τ^i]₁, i < N`. -/
structure Rep (τ : Fr p) (N : ℕ) (Q : G₁) where
  /-- The polynomial. -/
  poly : (Fr p)[X]
  /-- Its degree is below the setup length. -/
  deg : poly.natDegree < N
  /-- The element is its commitment. -/
  eq : Q = commit (P := P) τ poly

/-- Coefficients for one message: a `Rep` for a point, nothing for a scalar. -/
def RepOf (τ : Fr p) (N : ℕ) : Msg (Fr p) G₁ → Type
  | .g1 Q => Rep (P := P) τ N Q
  | .fr _ => PUnit

/-- Coefficients for every `G₁` message of a proof. -/
def Reps (τ : Fr p) (N : ℕ) (ms : List (Msg (Fr p) G₁)) : Type :=
  (i : Fin ms.length) → RepOf (P := P) τ N (ms.get i)

/-- The polynomial behind message `i`, if it is a point. -/
noncomputable def RepOf.poly? {τ : Fr p} {N : ℕ} : (m : Msg (Fr p) G₁) → RepOf (P := P) τ N m →
    Option (Fr p)[X]
  | .g1 _, r => some r.poly
  | .fr _, _ => none

/-- The polynomial behind message `i` of the proof, or `0` (out of range, or a scalar). -/
noncomputable def Reps.poly {τ : Fr p} {N : ℕ} {ms : List (Msg (Fr p) G₁)}
    (ρ : Reps (P := P) τ N ms) (i : ℕ) : (Fr p)[X] :=
  if h : i < ms.length then
    ((RepOf.poly? (P := P) (ms.get ⟨i, h⟩) (ρ ⟨i, h⟩)).getD 0)
  else 0

/-- The extractor (straight-line, decision S7): advice column `c` at row `i` is the polynomial of
    the message that commits to column `c`, evaluated at `ω ^ i`. That message is at position
    `advicePos C.cs c`: the commitments come phase by phase (statement change C15, 2026-12-27;
    before it, `extract` read message `c`, which is the same only for keys whose advice columns
    are in phase order, `extract_advice_of_order`). A column with no commitment reads `0`. -/
noncomputable def extract (C : Circuit (Fr p)) (τ : Fr p) (N : ℕ) (ms : List (Msg (Fr p) G₁))
    (ρ : Reps (P := P) τ N ms) : Assignment (Fr p) where
  advice c i :=
    match advicePos C.cs c with
    | some j => (ρ.poly j).eval (C.ω ^ i)
    | none => 0

/-- **In phase order, `extract` reads as before C15.**

    * In words: for a key whose advice columns are in phase order, the extracted advice column
      `c` is the polynomial of message `c` below `numAdviceColumns`, and `0` from there on: the
      definition of `extract` before statement change C15. So C15 changes nothing on such keys
      (the generator's keys satisfy the order condition).
    * Hypotheses: `h`, the order condition on the circuit's constraint system.
    * Does not say: anything for keys out of phase order (there C15 is the correction).
    * Proof: `advicePos_of_order` below the number of columns; past it, `c` is not in
      `List.range`, so `advicePos` is `none`. -/
theorem extract_advice_of_order (C : Circuit (Fr p)) (τ : Fr p) (N : ℕ)
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms)
    (h : adviceCommitOrder C.cs = List.range C.cs.numAdviceColumns) (c i : ℕ) :
    (extract (P := P) C τ N ms ρ).advice c i =
      if c < C.cs.numAdviceColumns then (ρ.poly c).eval (C.ω ^ i) else 0 := by
  -- Cases on `c < numAdviceColumns`.
  simp only [extract]
  split_ifs with hc
  · rw [advicePos_of_order h hc]
  · have hnone : advicePos C.cs c = none := by
      rw [advicePos, h, List.idxOf?_eq_none_iff]
      simpa using hc
    rw [hnone]

end Coefficients

end Midfall.Security
