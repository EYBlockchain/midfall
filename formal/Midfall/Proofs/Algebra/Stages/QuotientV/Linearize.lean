import Midfall.Proofs.Algebra.Stages.Linearization
import Midfall.Proofs.Algebra.Stages.QuotientV.Collect
import Midfall.Proofs.Algebra.Stages.QuotientV.Identities
import Midfall.Proofs.Algebra.Stages.QuotientV.Linear
import Midfall.Proofs.Quotient.Chunks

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

    perm_ok, lookupVia_run, lagr_ok ── partiallyVia_ok ──┐
                                       linCom_ok ────────┼── linearize_ok, linearize_err,
    shapes_ok ── linearizeVia_queries  collect_ok ───────┘   linearize_zeroSafe

## Main definitions
* `lookupDenominator`: `f(x) + beta` for one input `f` of a lookup, as Rust computes it.
* `SomeDenominatorZero`: some input of some lookup of the key has the denominator 0.

## Main statements
* `linearizeVia_cases`: both outcomes in one statement, for every way to compute the partial
  products of a lookup; `linearize_cases`: for the Rust verifier.
* `linearize_zeroSafe`: **the zero-safe verifier's linearization never fails**, and has the
  contract's queries.
* `linearize_ok`: **a successful linearization has the contract's queries.**
* `linearize_err`: **the only failure is a panic**, exclusion A1.
* `linearize_panics_iff`: **it panics exactly when some lookup input has the denominator 0**.

## Proof strategy
`linearize` has three steps: the identities (`partiallyVia_ok`), the linearization's query
(`linCom_ok`), the list of all queries (`collect_ok`). Only the first can fail. The names and the
points of the queries come from `linearizeVia_queries` (library), whose hypotheses are the sizes
(`shapes_ok`).

## The only failure
`linearizeAt` is a computation in `Except Fault`. These are all its failure sites, in the order of
the run, and what excludes each. "lowering" is the success of `lowerN`, which the quotient's planner
calls on every expression of the key (`QCommon`); "sizes" is that `algebraOf` and `traceOf` make the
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
| `permutation.rs:246`-`252`, `266`-`272` | that query's number too large | sizes |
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
challenge. `x` in the domain does not occur (`QComp.lagrange`).

## Assumptions
None beside the setting `QComp`.

## Not covered
That the linearization succeeds. How probable a denominator 0 is (docs/SPEC.md §2.5). The
multi-open, which reads these queries: `Stages/OpeningRef.lean`.

## References
Rust: `proofs/src/plonk/verifier.rs:477-647`. `Midfall/Spec/Exclusions.lean` (`linearizeAt`,
the event A1), `Midfall/Proofs/Algebra/Stages/Opening.lean` (`QueriesMatch`).
docs/STAGES.md §4.
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages

open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference Midfall.Lowering
open Midfall.Reference.Schedule (TraceShape AlgebraShape committedColumns linearizeVia_queries)
open Midfall.Gen (Plan)
open Midfall.Gen.Quotient (Target selectorCols)
open Midfall.Proofs.Quotient
open Midfall.Proofs.ZeroSafe (linearizeAtVia)

section
variable {G₁ G₂ Gₜ : Type} [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ r] [PrimeOrderWith G₂ r] [PrimeOrderWith Gₜ r]
  [Module (ZMod r) (Additive G₁)] [Module (ZMod r) (Additive G₂)]
  [Module (ZMod r) (Additive Gₜ)] [AdmissiblePairing G₁ G₂ Gₜ]
  {E : VerifierEnv r G₁ G₂ Gₜ} {H : Hash} {F : Features} {p : Plan}
  {vk : VerifyingKey (Fr r) G₁} {inst : Array (Fr r)}
  {rd : Reads (Fr r) G₁} {lg : Lagr (Fr r)} {tr : VerifierTrace (Fr r) G₁}
  {alg : Verifier.AlgebraRead (Fr r) G₁} {t₁ : Transcript}

/-- The values that the identities read. -/
local notation "vals" => idInOf p.protocol vk rd lg

/-- **The run of the linearization**, for every way `cp` to compute the partial products of a
    lookup: it stops where `cp` fails, or it succeeds with queries that match the plan's.

    In words: both outcomes of the Reference's linearization, for a planned key and a run whose
    first half agrees with the reads (`QComp`). `linearize_cases` is the case of the Rust verifier,
    `linearize_zeroSafe` that of the zero-safe one.

    Strategy: `hlin` says that the linearization's query exists for the typed list of identities and
    has the typed stage's values. Then each outcome is followed through the three steps of the
    function: a failure can only come from the first step; a success gives the lists of
    `collect_ok`, and `linearizeVia_queries` gives names and points. -/
theorem linearizeVia_cases {cp : ChunkPartials r} {Fails : List (Fr r) → Prop} {f : Fault}
    (hcp : PartialsLike cp Fails f) (S : QComp E H F p vk inst rd lg tr alg t₁) :
    match linearizeAtVia cp E F vk inst tr alg with
    | .ok qs => QueriesMatch p vk rd (quotientT p vk frDelta rd lg)
        (linStage p.protocol.k rd.x) qs ∧
        ¬ ∃ l ∈ (vals).lookups.toList.zip (chunkedT vk.cs vk.csDegree), SomeChunk Fails vals l.1 l.2
    | .error e => e = f ∧
        ∃ l ∈ (vals).lookups.toList.zip (chunkedT vk.cs vk.csDegree),
          SomeChunk Fails vals l.1 l.2 := by
  obtain ⟨hT, hA, hn, hs, ht⟩ := shapes_ok S
  have hx : alg.x = rd.x := by rw [S.first.algebra]; rfl
  have hids := partiallyVia_ok hcp S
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
  have hrun : linearizeAtVia cp E F vk inst tr alg = linearizeVia cp E.delta vk
      tr.adviceCommitments solCommitted tr.y tr.beta tr.gamma tr.theta tr.trashChallenge
      tr.challenges alg := by
    unfold linearizeAtVia
    rw [S.key.committed]
    rfl
  rw [hrun]
  cases hr : linearizeVia cp E.delta vk tr.adviceCommitments solCommitted tr.y tr.beta tr.gamma
      tr.theta tr.trashChallenge tr.challenges alg with
  | error e =>
      dsimp only
      unfold linearizeVia at hr
      revert hids hr
      generalize partiallyEvaluateIdentitiesVia cp (delta := E.delta) (vk := vk) _ _ _ _ _ _ _
        _ _ _ _ _
        _ _ = R
      intro hids hr
      cases R with
      | error e' => cases hr; exact hids
      | ok es =>
          obtain ⟨q, h1, -, -⟩ := hlin es hids.1
          obtain ⟨qs, front, h4, -⟩ := collect_ok S q (quotientT p vk frDelta rd lg) (0, 0)
          simp only [bind, Except.bind, h1] at hr
          rw [h4] at hr
          cases hr
  | ok qs =>
      dsimp only
      have hq := (linearizeVia_queries hT hA (by rfl) hr).1
      unfold linearizeVia at hr
      revert hids hr
      generalize partiallyEvaluateIdentitiesVia cp (delta := E.delta) (vk := vk) _ _ _ _ _ _ _
        _ _ _ _ _
        _ _ = R
      intro hids hr
      cases R with
      | error e' => cases hr
      | ok es =>
          obtain ⟨q, h1, h2, h3⟩ := hlin es hids.1
          obtain ⟨qs', front, h4, h5, h6, h7, h8⟩ := collect_ok S q (quotientT p vk frDelta rd lg)
            (linStage p.protocol.k rd.x)
          simp only [bind, Except.bind, h1] at hr
          rw [h4] at hr
          cases hr
          refine ⟨⟨?_, ?_, ?_⟩, hids.2⟩
          · rw [hq, S.key.plan]
            simp only [Midfall.Gen.ProtocolPlan.ofKey, List.map_map, hx]
            rfl
          · rw [h5, h6, List.map_append, List.map_append, h7]
            simp [evalT, h2]
          · rw [h5, h6, List.map_append, List.map_append, h8]
            simp [comT, h3]

/-- **The run of `linearizeAt`**: it stops at the inversion of a lookup's denominator, or it
    succeeds with queries that match the plan's. `linearizeVia_cases` at Rust's way.

    `linearize_ok` and `linearize_err` are its two halves, and their docstrings say what each
    means. -/
theorem linearize_cases (S : QComp E H F p vk inst rd lg tr alg t₁) :
    match linearizeAt E F vk inst tr alg with
    | .ok qs => QueriesMatch p vk rd (quotientT p vk frDelta rd lg)
        (linStage p.protocol.k rd.x) qs ∧
        ¬ ∃ l ∈ (vals).lookups.toList.zip (chunkedT vk.cs vk.csDegree), ZeroDen vals l.1 l.2
    | .error e => e = .panic lookupInvertSite ∧
        ∃ l ∈ (vals).lookups.toList.zip (chunkedT vk.cs vk.csDegree), ZeroDen vals l.1 l.2 :=
  linearizeVia_cases rustPartials_like S

/-- **The zero-safe linearization always succeeds, with the contract's queries.**

    In words: in the same setting, `linearizeAtVia zeroSafePartials` succeeds, and its queries match
    the plan's list with the values of `quotientT` and `linStage`; also when a denominator of a
    lookup is 0, where the Rust verifier panics. This is the fact that removes exclusion A1 from the
    soundness statement. Used by `zeroSafeLinearizes_gen` (`Midfall/Proofs/Algebra/ZeroSafe.lean`).
     -/
theorem linearize_zeroSafe (S : QComp E H F p vk inst rd lg tr alg t₁) :
    ∃ qs, linearizeAtVia zeroSafePartials E F vk inst tr alg = .ok qs ∧
      QueriesMatch p vk rd (quotientT p vk frDelta rd lg) (linStage p.protocol.k rd.x) qs := by
  have h := linearizeVia_cases (zeroSafePartials_like (.panic "")) S
  split at h
  · exact ⟨_, ‹_›, h.1⟩
  · obtain ⟨-, _, -, _, -, h⟩ := h
    exact h.elim

/-- **When the Reference's linearization succeeds, its queries are those of the contract.**

    In words: let the planner accept the key, let the two runs agree up to the evaluations
    (`FirstHalf`), and let `x` not be in the domain. If `linearizeAt` succeeds with the queries
    `qs`, then `qs` matches the plan's list with the values of `quotientT` and `linStage`: the same
    polynomials and points, the same evaluations, the same commitments as group elements.

    Not claimed: that it succeeds (`linearize_err`).

    This is the field `linearize_ok` of `StageAgrees`, for the relation `QueriesMatch`. -/
theorem linearize_ok
    (S : QComp E H F p vk inst rd lg tr alg t₁)
    {qs : Array (VerifierQuery (Fr r) G₁)} (h : linearizeAt E F vk inst tr alg = .ok qs) :
    QueriesMatch p vk rd (quotientT p vk frDelta rd lg) (linStage p.protocol.k rd.x) qs := by
  have := linearize_cases S
  rw [h] at this
  exact this.1

/-- **The only failure of the Reference's linearization is event A1.**

    In words: in the same setting, if `linearizeAt` fails, it is by a panic: that at the inversion
    of a lookup's denominator. The table at the head of this file lists every other site with what
    excludes it. When it happens is `linearize_panics_iff`.

    This is the field `linearize_err` of `StageAgrees`. -/
theorem linearize_err
    (S : QComp E H F p vk inst rd lg tr alg t₁)
    {e : Fault} (h : linearizeAt E F vk inst tr alg = .error e) :
    ∃ site, e = .panic site := by
  have := linearize_cases S
  rw [h] at this
  exact ⟨_, this.1⟩

/-! ### Event A1 in terms of the key -/

/-- **The denominator of one lookup input**, `f(x) + beta`, as the Rust verifier computes it
    (`logup.rs:416-457`): evaluate the input's expressions on the evaluations of the proof,
    compress them by `theta`, add `beta`. It is a computation that may fail; for a generated
    contract it does not. `tr` and `alg` are what the first half of the Rust run read. -/
def lookupDenominator (tr : VerifierTrace (Fr r) G₁) (alg : Verifier.AlgebraRead (Fr r) G₁)
    (es : Array (Expression (Fr r))) : Except Fault (Fr r) := do
  let vs ← mapExceptArray (fun e => Expression.evaluate (Logup.evalCallbacks
    (alg.adviceEvals.getD 0 #[]) alg.fixedEvals (alg.instanceEvals.getD 0 #[]) tr.challenges) e) es
  pure (vs.foldl (fun acc v => acc * tr.theta + v) 0 + tr.beta)

/-- **Some lookup input of the key has the denominator 0**: event A1 without Rust's control flow and
    without a place in its source. -/
def SomeDenominatorZero (vk : VerifyingKey (Fr r) G₁) (tr : VerifierTrace (Fr r) G₁)
    (alg : Verifier.AlgebraRead (Fr r) G₁) : Prop :=
  ∃ l ∈ vk.cs.lookups, ∃ es ∈ l.inputExpressions, lookupDenominator tr alg es = .ok 0

/-- **The Reference's linearization panics exactly when some lookup input has the denominator 0.**

    In words: let the planner accept the key, let the first half of the two runs agree, and let `x`
    not be in the domain (`QComp`). Then `linearizeAt` panics if and only if, for some lookup of the
    key and some of its inputs `f`, `f(x) + beta = 0`.

    Why this is said: the event A1 in `Midfall/Spec/Exclusions.lean` is "the linearization panics".
    This theorem says what that means, in terms of the key and the proof.

    Strategy: `linearize_cases` gives the equivalence for the chunks that the Reference walks over
    (`ZeroDen`). Then (1) every chunk has a helper evaluation, because the plan reads as many as
    there are chunks, so the walk leaves no chunk out; (2) the inputs of the chunks are the inputs
    of the key (`chunkByDegree_mem`); (3) every expression has a value, so the denominator is the
    typed one.

    Not said: anything when `x` is in the domain (event A2).

    Used by `linearize_panics_iff_gen` (`Midfall/Proofs/Algebra/Main.lean`). -/
theorem linearize_panics_iff (S : QComp E H F p vk inst rd lg tr alg t₁) :
    (∃ site, linearizeAt E F vk inst tr alg = .error (.panic site)) ↔
      SomeDenominatorZero vk tr alg := by
  -- the panic, in terms of chunks
  have h0 : (∃ site, linearizeAt E F vk inst tr alg = .error (.panic site)) ↔
      ∃ l ∈ (vals).lookups.toList.zip (chunkedT vk.cs vk.csDegree), ZeroDen vals l.1 l.2 := by
    have h := linearize_cases S
    cases hr : linearizeAt E F vk inst tr alg with
    | ok qs => rw [hr] at h; exact ⟨fun ⟨_, h'⟩ => (by cases h'), fun h' => absurd h' h.2⟩
    | error e => rw [hr] at h; exact ⟨fun _ => h.2, fun _ => ⟨_, by rw [h.1]⟩⟩
  rw [h0]
  obtain ⟨_, _, _, T⟩ := S.planned
  have hs := sized T rd lg
  -- the cut lookups, one for each lookup of the key
  obtain ⟨C, hC⟩ : ∃ C, List.Forall₂ (fun l c => l.chunkByDegree vk.csDegree = .ok c)
      vk.cs.lookups.toList C := by
    have := S.key.chunks
    generalize vk.cs.lookups.toList = ls at this ⊢
    induction ls with
    | nil => exact ⟨[], .nil⟩
    | cons l ls ih =>
      obtain ⟨⟨c, h1⟩, h2⟩ := List.forall_mem_cons.1 this
      obtain ⟨C, h3⟩ := ih h2
      exact ⟨c :: C, .cons h1 h3⟩
  have hT : chunkedT vk.cs vk.csDegree = C := by
    unfold chunkedT; rw [mapExceptArray_ok hC]; rfl
  -- (3) the denominator of an input is the typed one
  have hden : ∀ l ∈ vk.cs.lookups.toList, ∀ c, l.chunkByDegree vk.csDegree = .ok c →
      ∀ ch ∈ c.inputExpressionChunks, ∀ es ∈ ch,
        lookupDenominator tr alg es = .ok (compT vals (vals).theta es + (vals).beta) := by
    intro l hl c hc ch hch es hes
    have e1 : alg.adviceEvals.getD 0 #[] = (vals).advice := by rw [S.first.algebra]; rfl
    have e2 : alg.instanceEvals.getD 0 #[] = (vals).inst := by
      rw [S.first.algebra, idInOf, S.lagr_ok.2]; rfl
    have e3 : alg.fixedEvals = (vals).fixed := by rw [S.first.algebra]; rfl
    have e4 : tr.challenges = (vals).chal ∧ tr.theta = (vals).theta ∧ tr.beta = (vals).beta := by
      rw [S.first.trace]; exact ⟨rfl, rfl, rfl⟩
    have h := compress_ok (a := vals) (es := es) fun e he => by
      obtain ⟨x, hx⟩ := lookups_lowered T l hl c hc e (.inr (.inr ⟨ch, hch, es, hes, he⟩))
      exact (evaluate_ok hx hs).2.1
    unfold lookupDenominator
    rw [e1, e2, e3, e4.1, e4.2.1, e4.2.2]
    generalize mapExceptArray (fun e => Expression.evaluate (Logup.evalCallbacks (vals).advice
      (vals).fixed (vals).inst (vals).chal) e) es = R at h ⊢
    cases R with
    | error e => cases h
    | ok vs =>
        have h : Array.foldl (fun acc v => acc * (vals).theta + v) 0 vs =
          compT vals (vals).theta es := Except.ok.inj h
        rw [← h]; rfl
  -- (1) lookup number `i` has as many helper evaluations as chunks
  have hlen : ∀ (i : Nat) (h1 : i < vk.cs.lookups.toList.length) (h2 : i < C.length),
      ∃ h3 : i < (vals).lookups.toList.length,
        ((vals).lookups.toList[i]).helperEvals.size = C[i].inputExpressionChunks.size := by
    intro i h1 h2
    have h6 : p.protocol.helpers = Midfall.Reference.Schedule.helperCounts vk := by
      rw [S.key.plan]; rfl
    have h7 : (vals).lookups.toList = (Midfall.Reference.Schedule.helperCounts vk).mapIdx
        (lookupEvalsOf p.protocol rd) := by simp only [idInOf, h6]
    have h8 : i < (Midfall.Reference.Schedule.helperCounts vk).length := by
      simpa [Midfall.Reference.Schedule.helperCounts] using h1
    refine ⟨by rw [h7]; simpa using h8, ?_⟩
    simp only [h7, List.getElem_mapIdx, lookupEvalsOf, List.size_toArray, List.length_map,
      List.length_range]
    have h9 := (List.forall₂_iff_get.1 hC).2 i h1 h2
    simp only [List.get_eq_getElem, Array.getElem_toList] at h9
    simp [Midfall.Reference.Schedule.helperCounts, Midfall.Reference.Schedule.helperCount, h9,
      LogupChunkedArgument.numChunks]
  rw [hT]
  constructor
  · rintro ⟨⟨ev, c⟩, hz, ⟨ch, ev'⟩, hc, h⟩
    have hc := Array.mem_toList_iff.1 (List.of_mem_zip hc).1
    obtain ⟨l, hl, hlc⟩ := forall₂_mem hC c (List.of_mem_zip hz).2
    obtain ⟨es, hes, h⟩ := List.mem_map.1 h
    have hes := Array.mem_toList_iff.1 hes
    exact ⟨l, Array.mem_toList_iff.1 hl, es, (chunkByDegree_mem hlc es).1 ⟨ch, hc, hes⟩,
      by rw [hden l hl c hlc ch hc es hes, h]⟩
  · rintro ⟨l, hl, es, hes, h⟩
    obtain ⟨i, h1, rfl⟩ := List.getElem_of_mem (Array.mem_toList_iff.2 hl)
    have h2 : i < C.length := hC.length_eq ▸ h1
    have hlc : (vk.cs.lookups.toList[i]).chunkByDegree vk.csDegree = .ok C[i] :=
      (List.forall₂_iff_get.1 hC).2 i h1 h2
    obtain ⟨h3, h4⟩ := hlen i h1 h2
    obtain ⟨ch, hch, hes⟩ := (chunkByDegree_mem hlc es).2 hes
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (Array.mem_toList_iff.2 hch)
    have hj' : j < ((vals).lookups.toList[i]).helperEvals.toList.length := by
      rw [Array.length_toList, h4]; simpa using hj
    refine ⟨((vals).lookups.toList[i], C[i]), ?_,
      (C[i].inputExpressionChunks.toList[j], ((vals).lookups.toList[i]).helperEvals.toList[j]),
      ?_, ?_⟩
    · exact List.mem_iff_getElem.2 ⟨i, by simp only [List.length_zip]; omega, by simp⟩
    · exact List.mem_iff_getElem.2 ⟨j, by simp only [List.length_zip]; omega, by simp⟩
    · have h' := hden _ (List.getElem_mem h1) _ hlc _ hch es hes
      rw [h] at h'
      exact List.mem_map.2 ⟨es, Array.mem_toList_iff.2 hes, (Except.ok.inj h').symm⟩

end

end Midfall.Proofs.Algebra.Stages
