import Midfall.Proofs.Algebra.Stages.Linearization
import Midfall.Proofs.Algebra.Stages.QuotientV.Collect
import Midfall.Proofs.Algebra.Stages.QuotientV.Identities
import Midfall.Proofs.Algebra.Stages.QuotientV.Linear

/-!
# Midfall.Proofs.Algebra.Stages.QuotientV.Linearize: the linearization agrees with the Reference

## Purpose
The Reference verifier's `linearize` evaluates the identities, builds the linearized polynomial's
query and lists all opening queries. In Rust this is not a function of its own but the lines 477 to
647 of `verify_algebraic_constraints` (`plonk/verifier.rs`). The contract's typed stages
(`quotientT`, `linStage`) compute the same values. This file proves it: if `linearize` succeeds, its
queries are the ones of the contract's plan, with the contract's values; if it fails, a denominator
of a lookup is 0. It is the result of this folder. Layer: algebra (SPEC §10), part 2, groups V4 and
V5 of docs/STAGES.md.

    perm_ok, lookup_run, lagrange_ok ── partially_ok ──┐
                                        linCom_ok ─────┼── linearize_ok, linearize_err
    shapes_ok ── linearize_queries     collect_ok ─────┘

## Main definitions
None.

## Main statements
* `linearize_cases`: both outcomes in one statement.
* `linearize_ok`: **a successful linearization has the contract's queries.**
* `linearize_err`: **the only failure is a denominator 0**, exclusion A1.

## Proof strategy
`linearize` has three steps: the identities (`partially_ok`), the linearization's query
(`linCom_ok`), the list of all queries (`collect_ok`). Only the first can fail. The names and the
points of the queries come from `linearize_queries` (library), whose hypotheses are the sizes
(`shapes_ok`).

## The only failure
`linearizeAt` is a computation in `Except Fault`. These are all its failure sites, in the order of
the run, and what excludes each. "lowering" is the success of `lowerN`, which the quotient's planner
calls on every expression of the key (`QuotOf`); "sizes" is that `algebraOf` and `traceOf` make the
lists from the same counts.

| Site (`proofs/src/plonk/…`) | When | Excluded by |
|---|---|---|
| `circuit.rs:2510` | blinding factors above `i32::MAX` | `PlanError.blindingFactors` |
| `mod.rs:511` | wrong number of Lagrange values | none can: one for each rotation |
| `mod.rs:532` | virtual selector in a gate | lowering (`CError.expr`) |
| `mod.rs:533`-`536` | query without a number, number or challenge too large | lowering; sizes |
| `permutation.rs:237` | sets of 0 columns | `PlanError.degree` (`TraceKey.degree`) |
| `permutation.rs:225` | a product but the last without its value at `ω^last x` | sizes |
| `permutation.rs:240` | no product for a set | sizes |
| `circuit.rs:2074`-`2094` | a permutation column has no query | `PlanError.permutationQuery` |
| `permutation.rs:246`, `249`, `252` | that query's number too large | sizes |
| `logup.rs:237`, `318`, `329` | a lookup cannot be cut | `PlanError.lookupChunks` |
| `logup.rs:422`-`426` | as `mod.rs:532`-`536` | lowering; sizes |
| `logup.rs:443` | no selector value | none can: a list of one |
| **`logup.rs:460`** | **a denominator is 0** | **event A1** |
| `trash.rs:70`-`74` | as `mod.rs:532`-`536` | lowering; sizes |
| `linearization/verifier.rs:84` | an identity's selector has no commitment | `PlanError.keyShape` |
| `query.rs:217`, `222` | lists of different lengths | none can: built together |
| `verifier.rs:605`, `606` | an advice query lacks commitment or value | `keyShape`; sizes |
| `verifier.rs:616` | no committed instance | `TraceKey.committed` |
| `verifier.rs:617` | an instance query without value | sizes |
| `permutation/verifier.rs:161`-`178` | a product without commitment or value | sizes |
| `verifier.rs:640`, `641` | a fixed query lacks commitment or value | `keyShape`; sizes |

## Challenges
`x = 0`, `y = 0`, `θ = 0` and equal challenges are covered: no step of either side divides by a
challenge. `x` in the domain does not occur (`QRef.lagrange`).

## Assumptions
None beside the setting `QRef`.

## Not covered
That the linearization succeeds. How probable a denominator 0 is (docs/SPEC.md §2.5). The
multi-open, which reads these queries: `Stages/OpeningRef.lean`.

## References
Rust: `proofs/src/plonk/verifier.rs:477-647`. `Midfall/Spec/Exclusions.lean` (`linearizeAt`,
`lookupInvertSite`), `Midfall/Proofs/Algebra/Stages/Opening.lean` (`QueriesMatch`).
docs/STAGES.md §4.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Reference.Schedule (TraceShape AlgebraShape committedColumns linearize_queries)
open Midfall.Gen (Plan QuotientBlock)
open Midfall.Gen.Quotient (Target selectorCols)
open Midfall.Proofs.Quotient (batched)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv r G₁ G₂ Gₜ} {H : Hash} {F : Features} {p : Plan}
  {vk : VerifyingKey (Fr r) G₁} {Q : QuotientBlock} {D : QSteps} {inst : Array (Fr r)}
  {rd : Reads (Fr r) G₁} {lg : Lagr (Fr r)} {tr : VerifierTrace (Fr r) G₁}
  {alg : Verifier.AlgebraRead (Fr r) G₁} {t₁ : Transcript}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- **The run of `linearizeAt`**: it stops at the inversion of a lookup's denominator, or it
    succeeds with queries that match the plan's.

    In words: both outcomes of the Reference's linearization, for a planned key and a run whose
    first half agrees with the reads (`QRef`). `linearize_ok` and `linearize_err` are its two
    halves, and their docstrings say what each means.

    Strategy: `hlin` says that the linearization's query exists for the typed list of identities and
    has the typed stage's values. Then each outcome is followed through the three steps of the
    function: a failure can only come from the first step; a success gives the lists of
    `collect_ok`, and `linearize_queries` gives names and points. -/
theorem linearize_cases
    (S : QRef E H F p vk Q D inst rd lg tr alg t₁) :
    match linearizeAt E F vk inst tr alg with
    | .ok qs => QueriesMatch p vk rd (quotientT p vk frDelta rd lg)
        (linStage p.protocol.k rd.x) qs
    | .error e => e = .panic lookupInvertSite := by
  obtain ⟨hT, hA, hn, hs, ht⟩ := shapes_ok S
  have hx : alg.x = rd.x := by rw [S.first.algebra]; rfl
  have hids := partially_ok S
  have hlin : ∀ (es : Array (Option Nat × Fr r)),
      es.toList = (identsT vals vk.cs vk.csDegree frDelta).map (fun i =>
        (i.1.key (selectorCols vk.cs), i.2)) →
      ∃ q, computeLinearizationCommitment es vk alg.x tr.y alg.xn alg.splittingFactor
          alg.quotientLimbComs = .ok q ∧
        q.eval = (quotientT p vk frDelta rd lg).eval ∧
        refValue q.commitment = some (linComT p vk rd (quotientT p vk frDelta rd lg)
          (linStage p.protocol.k rd.x)) := by
    intro es he
    obtain ⟨q, h1, h2, h3⟩ := linCom_ok (vk := vk) hn hs ht rd.x rd.y (rd.x ^ vk.n)
      (rd.x ^ (vk.n - 1)) alg.quotientLimbComs
    have e1 : es = ((identsT vals vk.cs vk.csDegree frDelta).map fun i =>
        (i.1.key (selectorCols vk.cs), i.2)).toArray := by rw [← he]
    have hy : tr.y = rd.y := by rw [S.first.trace]; rfl
    have e2 : alg.xn = rd.x ^ vk.n := by rw [S.first.algebra]; rfl
    have e3 : alg.splittingFactor = rd.x ^ (vk.n - 1) := by rw [S.first.algebra]; rfl
    refine ⟨q, by rw [e1, hx, hy, e2, e3]; exact h1, h2, h3.trans (congrArg some ?_)⟩
    have e4 : alg.quotientLimbComs = ((List.range p.protocol.limbs).map fun i =>
        rd.ptNamed p.protocol (.limb i)).toArray := by rw [S.first.algebra]; rfl
    have e5 : p.protocol.selectors = selectorCols vk.cs := by rw [S.key.plan]; rfl
    have e6 : vk.n = 2 ^ p.protocol.k := by rw [S.key.rows, S.key.plan]; rfl
    unfold linComT
    congr 1
    · rw [e4]
      simp only [List.size_toArray, List.length_map, List.length_range]
      refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
      have hj' : j < p.protocol.limbs := List.mem_range.mp hj
      simp [linStage, e6, hj']
    · rw [e5]
      refine congrArg List.prod (List.map_congr_left fun a ha => ?_)
      have hj : a.2 < (selectorCols vk.cs).length := (List.mem_zipIdx ha).2.1 |> fun h => by omega
      simp [quotientT, quotOf, hj]
  -- the three steps
  have hrun : linearizeAt E F vk inst tr alg = Verifier.linearize E.delta vk
      tr.adviceCommitments solCommitted tr.y tr.beta tr.gamma tr.theta tr.trashChallenge
      tr.challenges alg := by
    unfold linearizeAt
    rw [S.key.committed]
    rfl
  rw [hrun]
  cases hr : Verifier.linearize E.delta vk tr.adviceCommitments solCommitted tr.y tr.beta tr.gamma
      tr.theta tr.trashChallenge tr.challenges alg with
  | error e =>
      dsimp only
      unfold Verifier.linearize at hr
      dsimp only at hr
      revert hids hr
      generalize partiallyEvaluateIdentities (delta := E.delta) (vk := vk) _ _ _ _ _ _ _ _ _ _ _ _
        _ _ = R
      intro hids hr
      cases R with
      | error e' => cases hr; exact hids
      | ok es =>
          obtain ⟨q, h1, -, -⟩ := hlin es hids
          obtain ⟨qs, front, h4, -⟩ := collect_ok S q (quotientT p vk frDelta rd lg) (0, 0)
          simp only [bind, Except.bind, h1] at hr
          rw [h4] at hr
          cases hr
  | ok qs =>
      dsimp only
      have hq := (linearize_queries hT hA (by rfl) hr).1
      unfold Verifier.linearize at hr
      dsimp only at hr
      revert hids hr
      generalize partiallyEvaluateIdentities (delta := E.delta) (vk := vk) _ _ _ _ _ _ _ _ _ _ _ _
        _ _ = R
      intro hids hr
      cases R with
      | error e' => cases hr
      | ok es =>
          obtain ⟨q, h1, h2, h3⟩ := hlin es hids
          obtain ⟨qs', front, h4, h5, h6, h7, h8⟩ := collect_ok S q (quotientT p vk frDelta rd lg)
            (linStage p.protocol.k rd.x)
          simp only [bind, Except.bind, h1] at hr
          rw [h4] at hr
          cases hr
          refine ⟨?_, ?_, ?_⟩
          · rw [hq, S.key.plan]
            simp only [Midfall.Gen.ProtocolPlan.ofKey, List.map_map, hx]
            rfl
          · rw [h5, h6, List.map_append, List.map_append, h7]
            simp [evalT, h2]
          · rw [h5, h6, List.map_append, List.map_append, h8]
            simp [comT, h3]

/-- **When the Reference's linearization succeeds, its queries are those of the contract.**

    In words: let the planner accept the key, let the two runs agree up to the evaluations
    (`FirstHalf`), and let `x` not be in the domain. If `linearizeAt` succeeds with the queries
    `qs`, then `qs` matches the plan's list with the values of `quotientT` and `linStage`: the same
    polynomials and points, the same evaluations, the same commitments as group elements.

    Not claimed: that it succeeds (`linearize_err`).

    This is the field `linearize_ok` of `StageAgrees`, for the relation `QueriesMatch`. -/
theorem linearize_ok
    (S : QRef E H F p vk Q D inst rd lg tr alg t₁)
    {qs : Array (VerifierQuery (Fr r) G₁)} (h : linearizeAt E F vk inst tr alg = .ok qs) :
    QueriesMatch p vk rd (quotientT p vk frDelta rd lg) (linStage p.protocol.k rd.x) qs := by
  have := linearize_cases S
  rwa [h] at this

/-- **The only failure of the Reference's linearization is event A1.**

    In words: in the same setting, if `linearizeAt` fails, it is with the panic at the inversion of
    a lookup's denominator, `logup.rs:460`. The table at the head of this file lists every other
    site with what excludes it.

    This is the field `linearize_err` of `StageAgrees`. -/
theorem linearize_err
    (S : QRef E H F p vk Q D inst rd lg tr alg t₁)
    {e : Fault} (h : linearizeAt E F vk inst tr alg = .error e) :
    e = .panic lookupInvertSite := by
  have := linearize_cases S
  rwa [h] at this

end

end Midfall.Proofs.Algebra.Stages
