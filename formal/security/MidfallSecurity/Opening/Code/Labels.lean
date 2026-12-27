import MidfallSecurity.Opening.Code.Base
import Midfall.Proofs.Algebra.Schedule.Queries

/-!
# Layer E, the labels of the verifier's queries (obligation of proposal C10)

## What this file is
`phases_spec` and `opening_sound_run` take `hlab : ∀ k, LabelsCover queries[k].commitment`: a
`Linear` commitment carries at least as many labels as terms, so `buildQ`'s zip of terms with
labels (`kzg/mod.rs:383`, rule R3) drops none. This file proves `hlab` for the queries the verifier
actually hands to the multi-open, the result of `linearizeVia` (`ZeroSafe.prepareFromAlgebraVia`).

## Main statements
* `labelsCover_newLinear`: a query made by `VerifierQuery.newLinear` has as many labels as terms
  (the constructor checks it, `query.rs:222`).
* `labelsCover_linearization`: so has the linearization query.
* `labelsCover_linearizeVia`: every query of a successful `linearizeVia` satisfies `LabelsCover`.

## Where it sits
Imports `Opening/Code/Base` and the main package's `Schedule/Queries` (for `linearization_query`'s
pattern and `collectQueries_shape`). Not imported by `Guard`: the assembly imports it to discharge
`hlab`.

## Assumptions
Those of `linearizeVia_queries` (main package): the trace and the algebra read have the key's
shape (`TraceShape`, `AlgebraShape`) and one committed-instance row. No `sorry`, no axiom.

## References
Chapter E §7.3 (C10); `Midfall/Proofs/Algebra/Schedule/Queries.lean`; Rust
`proofs/src/poly/query.rs:197-233`, `proofs/src/poly/kzg/mod.rs:379-383`.
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Midfall Midfall.Halo2 Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs (bind_ok)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ : Type}

omit [Fact (Nat.Prime p)] in
/-- **A query made by `newLinear` covers its terms with labels.**

    * In words: if `VerifierQuery.newLinear` succeeds, the query's commitment has as many labels
      as points.
    * Hypotheses: `h`, the constructor succeeded.
    * Does not say: anything about the scalars beyond the constructor's own check.
    * Proof: the constructor's second check (`query.rs:222`) is the equality. -/
theorem labelsCover_newLinear {x : Fr p} {l : CommitmentLabel} {pts : Array G₁}
    {ss : Array (Fr p)} {ls : Array CommitmentLabel} {e : Fr p} {q : VerifierQuery (Fr p) G₁}
    (h : VerifierQuery.newLinear x l pts ss ls e = .ok q) : LabelsCover q.commitment := by
  simp only [VerifierQuery.newLinear] at h
  split at h
  · split at h
    · rename_i h2
      cases h
      exact Nat.le_of_eq (by simpa using h2)
    · cases h
  · cases h

/-- **The linearization query covers its terms with labels.**

    * In words: if `computeLinearizationCommitment` succeeds, its query satisfies `LabelsCover`.
    * Hypotheses: `h`, the computation succeeded.
    * Does not say: which terms the commitment has.
    * Proof: the query is made by `newLinear` (`labelsCover_newLinear`). -/
theorem labelsCover_linearization {es : Array (Option Nat × Fr p)}
    {vk : VerifyingKey (Fr p) G₁} {x y xn s : Fr p} {limbs : Array G₁}
    {q : VerifierQuery (Fr p) G₁}
    (h : computeLinearizationCommitment es vk x y xn s limbs = .ok q) :
    LabelsCover q.commitment := by
  unfold computeLinearizationCommitment at h
  split at h
  · cases h
  obtain ⟨⟨pts, scals, labs, e⟩, -, h⟩ := bind_ok h
  exact labelsCover_newLinear h

/-- **Every query the verifier hands to the multi-open covers its terms with labels** (discharges
    `hlab` of `phases_spec` and `opening_sound_run`).

    * In words: for a trace and an algebra read of the key's shape and one committed-instance row,
      if `linearizeVia` succeeds, each of its queries satisfies `LabelsCover`.
    * Hypotheses: those of the main package's `linearizeVia_queries` (`ht`, `ha`, `hc`, `h`).
    * Does not say: anything about queries built otherwise (the dummy-query pass is not used).
    * Proof: the queries are slot queries (one-piece commitments, `LabelsCover` is `True`) and the
      linearization query last (`collectQueries_shape`, `labelsCover_linearization`). -/
theorem labelsCover_linearizeVia {chunkPartials : ChunkPartials p}
    {vk : VerifyingKey (Fr p) G₁} {F : Features} {tr : VerifierTrace (Fr p) G₁}
    (ht : TraceShape vk tr)
    {alg : Verifier.AlgebraRead (Fr p) G₁} (ha : AlgebraShape vk (committedColumns F) alg)
    {committed : Array (Array G₁)} (hc : committed.size = 1)
    {delta y beta gamma theta trash : Fr p} {chal : Array (Fr p)}
    {qs : Array (VerifierQuery (Fr p) G₁)}
    (h : linearizeVia chunkPartials delta vk tr.adviceCommitments committed y beta gamma theta trash
      chal alg = .ok qs) :
    ∀ k : Fin qs.size, LabelsCover qs[k].commitment := by
  unfold linearizeVia at h
  obtain ⟨es, -, h⟩ := bind_ok h
  obtain ⟨lin, hlin, h⟩ := bind_ok h
  obtain ⟨-, front, h2, h3⟩ :=
    collectQueries_shape ha hc ht.advice (linearization_query hlin) h
  intro k
  have hm : qs[k] ∈ qs.toList := Array.getElem_mem_toList k.2
  rw [h2] at hm
  rcases List.mem_append.mp hm with hm | hm
  · have hs := h3 _ hm
    revert hs
    cases qs[k].commitment with
    | onePiece _ _ => intro _; trivial
    | linear _ _ _ => intro hs; simp [slotOf] at hs
  · rw [List.mem_singleton.mp hm]
    exact labelsCover_linearization hlin

end Midfall.Security.Opening
