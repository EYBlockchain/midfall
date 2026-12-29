import MidfallSecurity.Abstract.Run
import MidfallSecurity.Abstract.RowNamed
import Midfall.Proofs.Algebra.Schedule.Queries
import Midfall.Proofs.Algebra.Stages.QuotientV.Linear
import Midfall.Proofs.Algebra.Stages.QuotientV.Collect
import MidfallSecurity.Opening.Code.Labels

/-!
# Rows M7 and M8 of T1: the queries of `linearize` (layer A)

* What this file is: `queries_row` (the points of the opening claims are those of the key's query
  shapes) and `linLast_row` (the last claim is the linearisation, with the own formulas
  `linComOf`, `linEvalOf`).
* What it is for: fields `queries`, `linLast` (and through `linComOf`, `linEvalOf`, `linEval`,
  `linCom`) of `Abs.AcceptsZS`.
* Where it sits: imports `Abstract/Run`, `Proofs/Algebra/Schedule/Queries` and
  `Proofs/Algebra/Stages/QuotientV/Linear`; used by `Abstract/Refinement`.
* Main declarations: `queries_row`, `linLast_row` (both **[proved]**); helpers
  `rowLin_traceShape`, `rowLin_algebraShape` (the records made by name have the key's sizes),
  `rowLin_batched`, `rowLin_newLinear`, `rowLin_collect_last`, `rowLin_linCom` (the
  linearisation query of the Reference, for every prime).
* How to read it: pure statements about `linearizeAt` (it reads nothing). The work is the main
  package's, generic in the prime: `linearizeVia_queries` (`Proofs/Algebra/Schedule/Queries`),
  and `group_terms`, `prod_groups`, `sum_groups`, `limb_scalars`, `grouped_spec`
  (`Stages/QuotientV/Linear`, `Proofs/Quotient/Fold`); `rowLin_linCom` is `linCom_terms` for
  identity values of any form.
* What it does not do: say anything about the multi-open (`Abstract/RowOpening`).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs.Algebra.Stages
open Midfall.Proofs (bind_ok)
open Midfall.Proofs.ZeroSafe (linearizeAtVia)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ### The sizes of the records made by name -/

/-- **The trace made by name has the key's sizes.** For any typed reads `rd`, `traceOf` at the
    key's own plan has one row of advice commitments, `permSets vk` permutation products, the
    key's helper counts and one trash commitment per argument (`TraceShape`). No hypothesis: each
    list is built from a count of the plan, and the plan's counts are the key's by definition.
    Copied from the first part of `shapes_ok` (`Stages/QuotientV/Shapes.lean`, at `Fr r` and for
    a `QComp`), here for every prime and every `rd`. -/
theorem rowLin_traceShape {G : Type} [One G] (vk : VerifyingKey (Fr p) G) (F : Features)
    (rd : Reads (Fr p) G) :
    TraceShape vk (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd) := by
  have hh : (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers = helperCounts vk := rfl
  refine ⟨rfl, ?_, ?_, ?_⟩
  · simp [traceOf, permComsOf, Midfall.Gen.ProtocolPlan.ofKey]
  · simp only [traceOf, hh, List.map_cons, List.map_nil]
    exact congrArg (· :: []) (List.ext_getElem (by simp) fun i _ _ => by simp [lookupComsOf])
  · simp [traceOf, Midfall.Gen.ProtocolPlan.ofKey]

/-- **The evaluation record made by name has the key's sizes** (`AlgebraShape`), with one
    committed instance column. **Hypothesis** `hk`: the committed column is on
    (`TraceKey.committed`), and the key has one permutation commitment per permutation column
    (`CountsAgree`). Copied from the second part of `shapes_ok`, for every prime and every `rd`. -/
theorem rowLin_algebraShape {G : Type} [One G] (vk : VerifyingKey (Fr p) G) (F : Features)
    (inst : Array (Fr p)) (rd : Reads (Fr p) G)
    (hk : Midfall.Proofs.Algebra.Stages.TraceKey vk F (Midfall.Gen.ProtocolPlan.ofKey vk F)) :
    AlgebraShape vk (committedColumns F)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) := by
  have hc : committedColumns F = 1 := by unfold committedColumns; rw [hk.committed]; rfl
  have hh : (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers = helperCounts vk := rfl
  refine ⟨hc.symm, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · simp [algebraOf, Midfall.Gen.ProtocolPlan.ofKey, hk.counts.2.1]
  · simp [algebraOf, Midfall.Gen.ProtocolPlan.ofKey]
  · simp only [algebraOf, hh, List.map_cons, List.map_nil]
    exact congrArg (· :: []) (List.ext_getElem (by simp) fun i _ _ => by
      simp [lookupComsOf, lookupEvalsOf])
  · simp [algebraOf, Midfall.Gen.ProtocolPlan.ofKey]

/-! ### The linearisation query, for every prime -/

/-- **A batch as a sum by position.** `batched y k l` (`Proofs/Quotient/Fold.lean`: the values of
    key `k`, each times `y` to the number of entries after it) is the sum over the positions `j`
    of `l` of `y^(|l|−1−j)·e_j` for the entries `(k, e_j)` of key `k`, and 0 for the others. The
    form in which `Abs.linComOf` and `Abs.linEvalOf` write it. -/
theorem rowLin_batched {K : Type} [DecidableEq K] (y : Fr p) (k : K) :
    ∀ l : List (K × Fr p), Midfall.Proofs.Quotient.batched y k l =
      ((List.range l.length).map fun j =>
        match l[j]? with
        | some t => if t.1 = k then y ^ (l.length - 1 - j) * t.2 else 0
        | none => 0).sum
  | [] => rfl
  | t :: l => by
      -- Strategy: the first entry is position 0, with `y^|l|`; the others are the positions of
      -- `l` shifted by one, with the same powers.
      rw [Midfall.Proofs.Quotient.batched, rowLin_batched y k l, List.length_cons,
        List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
      simp only [Function.comp_apply, List.getElem?_cons_succ, Nat.succ_eq_add_one]
      rw [show l.length + 1 - 1 - (j + 1) = l.length - 1 - j by omega]

/-- **A linear query of matching lengths is built.** `VerifierQuery.newLinear` checks that the
    points, scalars and labels have one length (`poly/query.rs:217`, `:222`); when they have, it
    returns the query with these fields. -/
theorem rowLin_newLinear {F C : Type} (x : F) (lab : CommitmentLabel) (pts : Array C)
    (scs : Array F) (lbs : Array CommitmentLabel) (ev : F) (h1 : pts.size = scs.size)
    (h2 : pts.size = lbs.size) :
    VerifierQuery.newLinear x lab pts scs lbs ev =
      .ok { point := x, commitmentLabel := lab, commitment := .linear pts scs lbs, eval := ev } := by
  unfold VerifierQuery.newLinear
  simp [h1, h1.symm.trans h2]
  rfl

/-- **The last query of `collectQueries` is the one it is given** (the linearisation's,
    `plonk/verifier.rs:646`): on success, the last claim of its list is that query's. -/
theorem rowLin_collect_last (nb : Nat) (vk : VerifyingKey (Fr p) G₁) (x : Fr p)
    (ci ac : Array (Array G₁)) (ie ae : Array (Array (Fr p)))
    (pe : Array (Permutation.Evaluated (Fr p) G₁)) (le : Array (Array (Logup.Evaluated (Fr p) G₁)))
    (te : Array (Array (Trash.Evaluated (Fr p) G₁))) (fe : Array (Fr p))
    (pc : Permutation.CommonEvaluated (Fr p)) (lin : VerifierQuery (Fr p) G₁)
    (qs : Array (VerifierQuery (Fr p) G₁))
    (h : Verifier.collectQueries nb vk x ci ac ie ae pe le te fe pc lin = .ok qs) :
    (Abs.claimsOf qs).getLast? = some (lin.point, Abs.comValue lin.commitment, lin.eval) := by
  -- Strategy: the two binds succeed, and the result is a list ending with `[lin]`.
  unfold Verifier.collectQueries at h
  obtain ⟨perProof, -, h⟩ := bind_ok h
  obtain ⟨fixed, -, h⟩ := bind_ok h
  cases h
  simp [Abs.claimsOf]

/-- **The linearisation query of the Reference, for every prime.** If
    `computeLinearizationCommitment` succeeds on the identity values `es`, its query is at `x`,
    its value is minus the batch of the untagged values, and the group element of its commitment
    is the combination of the limbs with the scalars `(1 − xn)·s^j` times the combination of the
    fixed commitments, column `c` with the batch of the values tagged `c`.
    **Hypotheses.** None beside the success (which excludes the panic at
    `linearization/verifier.rs:84`: every tag is a column with a commitment).
    **Does not say** anything about the terms one by one, their order or their labels.
    **Proof.** As `linCom_terms` (`Stages/QuotientV/Linear.lean`), whose identity values have the
    form `ids.map (key cols)`; here they are any array. The success says that the guard did not
    fire, so every tag is in range; the groups are `refGroups` (`grouped_spec`: sorted, so with
    different keys, each the batch of its key); `group_terms` runs the loop; `prod_groups` and
    `sum_groups` move from the groups to all keys `none, some 0, …`, a key without a group having
    batch 0 (`batched_none`) and `gsmul 0 = 1`. -/
theorem rowLin_linCom (vk : VerifyingKey (Fr p) G₁) (es : Array (Option Nat × Fr p))
    (x y xn s : Fr p) (limbs : Array G₁) (lq : VerifierQuery (Fr p) G₁)
    (h : computeLinearizationCommitment es vk x y xn s limbs = .ok lq) :
    lq.point = x ∧ lq.eval = -Midfall.Proofs.Quotient.batched y none es.toList ∧
      Abs.comValue lq.commitment =
        msm ((List.range limbs.size).map fun j => (1 - xn) * s ^ j) limbs.toList *
          msm ((List.range vk.fixedCommitments.size).map fun c =>
            Midfall.Proofs.Quotient.batched y (some c) es.toList) vk.fixedCommitments.toList := by
  set l := es.toList with hl
  set N := vk.fixedCommitments.size with hN
  -- (1) the guard of `linearization/verifier.rs:84` did not fire: every tag is a column
  have hguard : (es.toList.any fun e =>
      match e.1 with | some ci => ci ≥ vk.fixedCommitments.size | none => false) = false := by
    have h' := h
    unfold computeLinearizationCommitment at h'
    split at h'
    · cases h'
    · exact Bool.eq_false_iff.mpr ‹_›
  have hsize : ∀ t ∈ l, ∀ c, t.1 = some c → c < N := by
    intro t ht c hc
    by_contra hlt
    have : (es.toList.any fun e =>
        match e.1 with | some ci => ci ≥ vk.fixedCommitments.size | none => false) = true :=
      List.any_eq_true.mpr ⟨t, ht, by simp [hc]; omega⟩
    rw [hguard] at this
    cases this
  -- (2) the groups: sorted, so with different keys; each the batch of its key; all in range
  obtain ⟨g1, g2, g3⟩ := Midfall.Proofs.Quotient.grouped_spec y l
  have hgs : ∀ t ∈ Midfall.Proofs.Quotient.refGroups y l, ∀ c, t.1 = some c → c < N := by
    intro t ht c hc
    obtain ⟨u, hu, e⟩ := (g3 t.1).1 ⟨t, ht, rfl⟩
    exact hsize u hu c (e.trans hc)
  have hgn : ((Midfall.Proofs.Quotient.refGroups y l).map Prod.fst).Nodup := by
    refine List.Pairwise.map _ (fun a b h => ?_) g1
    have hirr : ∀ k, optionNatLt k k = false := fun k => by cases k <;> simp [optionNatLt]
    intro e
    rw [e, hirr] at h
    cases h
  set L : List (Option Nat) := none :: (List.range N).map some with hL
  have hKn : L.Nodup := by
    simp [hL, List.nodup_cons, List.nodup_range.map (Option.some_injective _)]
  have hg : ∀ t ∈ Midfall.Proofs.Quotient.refGroups y l, t.1 ∈ L := by
    intro t ht
    cases e : t.1 with
    | none => simp [hL]
    | some c => simp [hL, hgs t ht c e]
  have h0 : ∀ k ∈ L, (∀ t ∈ Midfall.Proofs.Quotient.refGroups y l, t.1 ≠ k) →
      Midfall.Proofs.Quotient.batched y k l = 0 :=
    fun k _ h => batched_none y k fun t ht e => by
      obtain ⟨u, hu, e'⟩ := (g3 k).2 ⟨t, ht, e⟩
      exact h u hu e'
  have hsum := sum_groups hgn (f := fun k => Midfall.Proofs.Quotient.batched y k l) g2 hKn hg
    (fun k v => k.elim v fun _ => (0 : Fr p)) fun k hk h => by cases k <;> simp [h0 _ hk h]
  have hprod := prod_groups hgn (f := fun k => Midfall.Proofs.Quotient.batched y k l) g2 hKn hg
    (fun k v => k.elim (1 : G₁) fun c => gsmul v (vk.fixedCommitments.getD c 1)) fun k hk h => by
      cases k <;> simp [h0 _ hk h, gsmul_zero]
  simp only [hL, List.map_cons, List.sum_cons, List.prod_cons, List.map_map, Function.comp_def,
    Option.elim_none, Option.elim_some, List.map_const', List.sum_replicate, smul_zero, add_zero,
    one_mul] at hsum hprod
  -- (3) the run is the loop over the groups (as `hrun` in `linCom_terms`)
  have hrun : computeLinearizationCommitment es vk x y xn s limbs = (do
      let t ← (Midfall.Proofs.Quotient.refGroups y l).foldlM (groupStep vk) (limbs.toList,
        (List.range limbs.size).map fun j => (1 - xn) * s ^ j,
        List.replicate limbs.size CommitmentLabel.noLabel, (0 : Fr p))
      VerifierQuery.newLinear x (CommitmentLabel.custom "linearization_poly") t.1.toArray
        t.2.1.toArray t.2.2.1.toArray t.2.2.2) := by
    have := limb_scalars s limbs.size [] (1 - xn)
    unfold computeLinearizationCommitment
    refine (ite_eq_right fun h => Bool.false_ne_true (hguard.symm.trans h)).trans ?_
    dsimp only
    rw [this]
    refine congrArg (· >>= _) (congrFun (congrArg (List.foldlM · _) ?_) _)
    funext st ⟨k, v⟩
    cases k <;> unfold groupStep <;> rfl
  obtain ⟨ps, ss, ls, e, e2, e3, e4⟩ := group_terms (Midfall.Proofs.Quotient.refGroups y l)
    (limbs.toList, (List.range limbs.size).map (fun j => (1 - xn) * s ^ j),
      List.replicate limbs.size CommitmentLabel.noLabel, (0 : Fr p)) hgs
  rw [hrun, e] at h
  change VerifierQuery.newLinear _ _ _ _ _ _ = _ at h
  rw [rowLin_newLinear _ _ _ _ _ _ (by simp [e2]) (by simp [e3])] at h
  cases h
  refine ⟨rfl, ?_, ?_⟩
  · show 0 - _ = _
    rw [hsum, zero_sub]
  · show msm _ _ = _
    unfold msm
    rw [List.zip_append (by simp), List.map_append, List.prod_append]
    congr 1
    rw [← List.zip_swap, List.map_map]
    refine (Eq.trans ?_ e4).trans (hprod.trans ?_)
    · rfl
    · refine congrArg List.prod (List.ext_getElem (by simp [hN]) fun j h1 h2 => ?_)
      simp only [List.length_map, List.length_range] at h1
      rw [hN] at h1
      simp [Array.getElem?_eq_getElem h1]

/-- **M8. In words.** On the records made by name from typed reads `rd` (as the run's are, by
    `FirstHalf`), the opening claims of `linearize` are at the points the key's query shapes
    give, rotated from `x`.
    **Hypotheses.** `hk` (through `TraceKey`: the committed column is on, and `CountsAgree`).
    The proof does not use `hE`, `hpts`, `hev`: the records `traceOf`, `algebraOf` take every
    size from the plan, whatever the lengths of the reads.
    **Does not say** anything about the commitments or the values of the claims.
    **Proof** **[proved]**. `collectQueries` builds the claims family by family in the order of
    `queryShape` (advice, committed instance, permutation, lookups, trash, fixed, sigma,
    linearisation); `linearizeVia_queries` (`Proofs/Algebra/Schedule/Queries.lean`, generic in
    the prime) says so once the records have the key's sizes (`rowLin_traceShape`,
    `rowLin_algebraShape`). `linearizeAt` is `linearizeVia rustPartials` by definition. -/
theorem queries_row_via (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (cp : ChunkPartials p) (hE : EnvOk E F) (hk : KeyShape vk F)
    (rd : Reads (Fr p) G₁)
    (hpts : rd.pts.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).points.length)
    (hev : rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length)
    (qs : Array (VerifierQuery (Fr p) G₁))
    (h : linearizeAtVia cp E F vk inst (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) = .ok qs) :
    (Abs.claimsOf qs).map (·.1) = (queryShape vk F).map fun s => vk.domain.rotateOmega rd.x s.2 := by
  -- Strategy: the main package's `linearizeVia_queries` (generic in the prime) gives slot and
  -- point of every query, once the records have the key's sizes (`TraceShape`, `AlgebraShape`,
  -- proved as in `shapes_ok` from the definitions of `traceOf` and `algebraOf`) and one row of
  -- committed instances is passed (`solCommitted`, since the committed column is on). The
  -- points are the second components.
  have hcom : F.committedInstances = true := hk.trace.committed
  have ht := rowLin_traceShape vk F rd
  have ha := rowLin_algebraShape vk F inst rd hk.trace
  have hc : (if F.committedInstances then (solCommitted : Array (Array G₁))
      else arrayReplicate (solInstances inst).size (#[] : Array G₁)).size = 1 := by
    rw [hcom]; rfl
  have hlin : Midfall.Reference.linearizeVia cp E.delta vk
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).adviceCommitments
      (if F.committedInstances then (solCommitted : Array (Array G₁))
        else arrayReplicate (solInstances inst).size (#[] : Array G₁))
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).y
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).beta
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).gamma
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).theta
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).trashChallenge
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).challenges
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) = .ok qs := by
    simpa [linearizeAtVia] using h
  obtain ⟨h1, -⟩ := linearizeVia_queries (chunkPartials := cp) (F := F) ht ha hc hlin
  have h2 := congrArg (List.map Prod.snd) h1
  simp only [List.map_map] at h2
  unfold Abs.claimsOf
  rw [List.map_map]
  exact h2

theorem queries_row (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (hE : EnvOk E F) (hk : KeyShape vk F) (rd : Reads (Fr p) G₁)
    (hpts : rd.pts.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).points.length)
    (hev : rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length)
    (qs : Array (VerifierQuery (Fr p) G₁))
    (h : linearizeAt E F vk inst (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) = .ok qs) :
    (Abs.claimsOf qs).map (·.1) = (queryShape vk F).map fun s => vk.domain.rotateOmega rd.x s.2 := by
  exact queries_row_via E F vk inst (rustPartials (p := p)) hE hk rd hpts hev qs
    (by simpa [Midfall.Proofs.ZeroSafe.linearizeAtVia_rust] using h)


/-- **M7, M8. In words.** The last claim of `linearize` is the linearisation: at `x`, with the
    commitment `linComOf` (limbs and fixed commitments weighted as the own formula says) and the
    value `linEvalOf`, both of the identity values `ids` the same call computed.
    **Hypotheses.** `hxn`, `hsf`: the record's `x^n` and `x^(n−1)` are the powers (true of the
    run for `n ≥ 1`); `hids`: the identity values of the call.
    **Does not say** anything about the other claims.
    **Proof** **[proved]**. `collectQueries` puts the query of `computeLinearizationCommitment`
    last (`rowLin_collect_last`); that query is the linear combination of the limbs (scalars
    `(1 − xn)·sf^i`) and of the fixed commitments grouped by tag (scalars `Σ y^(m−1−j)·e_j`), at
    `x`, with value `− Σ` over the untagged values (`rowLin_linCom`); a column with no tagged
    value has scalar 0 in `linComOf`, which multiplies by the identity. The sums by position are
    the batches of `Proofs/Quotient/Fold.lean` (`rowLin_batched`). -/
theorem linLast_row_via (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (cp : ChunkPartials p) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁)
    (qs : Array (VerifierQuery (Fr p) G₁)) (ids : Array (Option Nat × Fr p))
    (hxn : alg.xn = alg.x ^ vk.n) (hsf : alg.splittingFactor = alg.x ^ (vk.n - 1))
    (hids : partiallyEvaluateIdentitiesVia cp E.delta vk alg.fixedEvals alg.instanceEvals
      alg.adviceEvals (alg.permutationsEvaluated.map (·.sets))
      (alg.lookupsEvaluated.map (·.map (·.evaluated)))
      (alg.trashcansEvaluated.map (·.map (·.evaluated))) alg.permutationsCommon alg.x alg.xn
      tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges = .ok ids)
    (h : linearizeAtVia cp E F vk inst tr alg = .ok qs) :
    (Abs.claimsOf qs).getLast? = some (alg.x,
      Abs.linComOf vk alg.x tr.y alg.quotientLimbComs.toList ids, Abs.linEvalOf tr.y ids) := by
  -- Strategy: cut `linearize` into its three binds; the first is `hids`, so its values are
  -- `ids`; the last bind (`collectQueries`) ends its list with the query of the second
  -- (`computeLinearizationCommitment`), which `rowLin_linCom` computes; the own formulas are the
  -- same sums written by position (`rowLin_batched`), with `xn = x^n` and `sf = x^(n−1)`.
  unfold linearizeAtVia Midfall.Reference.linearizeVia at h
  obtain ⟨es, hes, h⟩ := bind_ok h
  obtain ⟨lq, hlq, h⟩ := bind_ok h
  obtain rfl : es = ids := Except.ok.inj (hes.symm.trans hids)
  -- the last query is the linearisation's
  have hlast := rowLin_collect_last _ _ _ _ _ _ _ _ _ _ _ _ lq qs h
  obtain ⟨hp, hev, hcv⟩ := rowLin_linCom vk es alg.x tr.y alg.xn alg.splittingFactor
    alg.quotientLimbComs lq hlq
  rw [hlast, hp, hev, hcv]
  simp only [Option.some.injEq, Prod.mk.injEq, true_and]
  constructor
  · unfold Abs.linComOf
    rw [hxn, hsf, Array.length_toList]
    congr 2
    refine List.map_congr_left fun c _ => ?_
    rw [rowLin_batched, Array.length_toList]
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    rw [Array.getElem?_toList]
    rcases es[j]? with _ | ⟨_ | c', e⟩ <;> simp
  · unfold Abs.linEvalOf
    rw [rowLin_batched, Array.length_toList]
    congr 1
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    rw [Array.getElem?_toList]
    rcases es[j]? with _ | ⟨_ | c', e⟩ <;> simp


/-! ### The named reads and the own slot formulas -/

theorem linLast_row (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁)
    (qs : Array (VerifierQuery (Fr p) G₁)) (ids : Array (Option Nat × Fr p))
    (hxn : alg.xn = alg.x ^ vk.n) (hsf : alg.splittingFactor = alg.x ^ (vk.n - 1))
    (hids : partiallyEvaluateIdentities E.delta vk alg.fixedEvals alg.instanceEvals
      alg.adviceEvals (alg.permutationsEvaluated.map (·.sets))
      (alg.lookupsEvaluated.map (·.map (·.evaluated)))
      (alg.trashcansEvaluated.map (·.map (·.evaluated))) alg.permutationsCommon alg.x alg.xn
      tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges = .ok ids)
    (h : linearizeAt E F vk inst tr alg = .ok qs) :
    (Abs.claimsOf qs).getLast? = some (alg.x,
      Abs.linComOf vk alg.x tr.y alg.quotientLimbComs.toList ids, Abs.linEvalOf tr.y ids) := by
  exact linLast_row_via E F vk inst (rustPartials (p := p)) tr alg qs ids hxn hsf
    (by simpa [Midfall.Proofs.ZeroSafe.partiallyEvaluateIdentitiesVia_rust] using hids)
    (by simpa [Midfall.Proofs.ZeroSafe.linearizeAtVia_rust] using h)


/-- The evaluation arrays of `algebraOf`, rewritten by `algebraOf_named`, give the named-read
    descriptions needed by the slot formulas: advice, sigma, fixed, trash, lookups and permutation
    products. The last two are records rather than bare evaluation lists. -/
theorem rowLin_namedEvals (vk : VerifyingKey (Fr p) G₁) (F : Features) (inst : Array (Fr p))
    (hk : KeyShape vk F) (rd : Reads (Fr p) G₁)
    (hlen : rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length) :
    let P := Midfall.Gen.ProtocolPlan.ofKey vk F
    let e := Formulas.splitEvals vk F rd.evals
    (vk.cs.adviceQueries.toList.map (fun q => rd.evalNamed P (.advice 0 q.1.index) q.2.int) =
        e.advice) ∧
      ((List.range P.permColumns).map (fun i => rd.evalNamed P (.sigma i) 0) = e.sigma) ∧
      (vk.cs.fixedQueries.toList.map (fun q => if vk.cs.hasSimpleSelectorCol q.1.index then 1 else
        rd.evalNamed P (.fixed q.1.index) q.2.int) = Formulas.fixedEvalsOf vk.cs e.fixedRead) ∧
      ((List.range P.trash).map (fun i => rd.evalNamed P (.trash 0 i) 0) = e.trash) ∧
      ((P.helpers.mapIdx (lookupEvalsOf P rd)) = e.lookups.map (fun ev =>
        (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p)))) ∧
      ((List.range P.permSets).map (permEvalsOf P rd) = permSetsOf e.perm (permSets vk)) := by
  dsimp only
  obtain ⟨hfx, ⟨ie, hie1, hie2⟩, hae, hpc, hpe, hle, hte⟩ :=
    algebraOf_named vk F inst hk rd hlen
  have hae' : (vk.cs.adviceQueries.toList.map (fun q =>
      rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.advice 0 q.1.index) q.2.int)).toArray =
      (Formulas.splitEvals vk F rd.evals).advice.toArray := by
    simpa [algebraOf] using hae
  have hpc' : (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permColumns).map (fun i =>
      rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.sigma i) 0) =
      (Formulas.splitEvals vk F rd.evals).sigma := by
    simpa [algebraOf] using hpc
  have hte0 : (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (fun i =>
      (⟨rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.trash 0 i) 0⟩ : Trash.Eval (Fr p))) =
      (Formulas.splitEvals vk F rd.evals).trash.map (fun t => (⟨t⟩ : Trash.Eval (Fr p))) := by
    simpa [algebraOf, Function.comp_def] using hte
  have hte' : (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (fun i =>
      rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.trash 0 i) 0) =
      (Formulas.splitEvals vk F rd.evals).trash := by
    have hc := congrArg (List.map fun t : Trash.Eval (Fr p) => t.trashEval) hte0
    simpa [List.map_map, Function.comp_def] using hc
  have hae'' := congrArg Array.toList hae'
  have hlook0 : (((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.mapIdx (fun l n =>
      (⟨lookupComsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd l n,
        lookupEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd l n⟩ :
          Logup.Evaluated (Fr p) G₁))).map (·.evaluated)) =
      (Formulas.splitEvals vk F rd.evals).lookups.map (fun ev =>
        (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p))) := by
    simpa [algebraOf, Function.comp_def] using hle
  rw [map_mapIdx] at hlook0
  have hlook : ((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.mapIdx
      (lookupEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd)) =
      (Formulas.splitEvals vk F rd.evals).lookups.map (fun ev =>
        (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p))) := by
    simpa using hlook0
  have hsets : (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
      (permEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd) =
      permSetsOf (Formulas.splitEvals vk F rd.evals).perm (permSets vk) := by
    simpa [algebraOf] using hpe
  exact ⟨by simpa using hae'', hpc', by simpa [algebraOf] using hfx, hte', hlook, hsets⟩

/-- The permutation segment of a full list of typed reads has exactly the planned length. This
    length is what turns the `getD` fields of `permSetsOf` into successful `getElem?` reads. -/
theorem rowLin_perm_length (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (hk : KeyShape vk F)
    (hlen : rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length) :
    (Formulas.splitEvals vk F rd.evals).perm.length = permEvals (permSets vk) := by
  simp only [Formulas.splitEvals, List.length_take, List.length_drop]
  rw [hlen]
  simp only [Midfall.Gen.ProtocolPlan.evals, List.length_append, List.length_map,
    List.length_range]
  have h1 : (Midfall.Gen.ProtocolPlan.ofKey vk F).instanceQueries.length =
      committedInstanceEvals vk F := by
    simp [Midfall.Gen.ProtocolPlan.ofKey, Midfall.Gen.queryKeys, committedInstanceEvals,
      committedColumns, List.filter_map, Function.comp_def]
  have h2 : (Midfall.Gen.ProtocolPlan.ofKey vk F).fixedQueries.length = fixedEvals vk := by
    rw [hk.trace.counts.1]
    simp [Midfall.Gen.ProtocolPlan.ofKey, Midfall.Gen.queryKeys, openedFixedQueries,
      List.filter_map, Function.comp_def]
  have h3 : ((Midfall.Gen.ProtocolPlan.ofKey vk F).permEvals 0
      (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).length = permEvals (permSets vk) := by
    simp [Midfall.Gen.ProtocolPlan.ofKey, permEvals_length, Schedule.permEvals]
  have h4 : (Midfall.Gen.ProtocolPlan.lookupEvals 0
      (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers).length =
      ((helperCounts vk).map (· + 3)).sum := by
    simp [Midfall.Gen.ProtocolPlan.ofKey, lookupEvals_length]
  have hA : (Midfall.Gen.ProtocolPlan.ofKey vk F).adviceQueries.length =
      vk.cs.adviceQueries.size := by
    simp [Midfall.Gen.ProtocolPlan.ofKey, Midfall.Gen.queryKeys]
  have hPC : (Midfall.Gen.ProtocolPlan.ofKey vk F).permColumns =
      vk.permutation.commitments.size := by
    simpa [Midfall.Gen.ProtocolPlan.ofKey] using hk.trace.counts.2.1.symm
  have hT : (Midfall.Gen.ProtocolPlan.ofKey vk F).trash = vk.cs.trashcans.size := rfl
  simp only [h1, h2, h3, h4, hA, hPC, hT]
  omega

/-- The committed-instance segment is the list of evaluations named by the committed instance
    queries. This is the one segment not exposed directly by `algebraOf_named`. -/
theorem rowLin_committed_named (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (hk : KeyShape vk F) (rd : Reads (Fr p) G₁)
    (hlen : rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length) :
    (vk.cs.instanceQueries.toList.filter fun q => decide (q.1.index < 1)).map (fun q =>
      rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.instance_ 0 q.1.index) q.2.int) =
      (Formulas.splitEvals vk F rd.evals).committed := by
  let P := Midfall.Gen.ProtocolPlan.ofKey vk F
  let f : CommitSlot × Int → Fr p := fun e => rd.evalNamed P e.1 e.2
  let S1 := P.instanceQueries.map (fun q => (CommitSlot.instance_ 0 q.1, q.2))
  have hmap : P.evals.map f = rd.evals := evals_named hk.trace.evals hlen
  have hcomm : F.committedInstances = true := hk.trace.committed
  have hlen1 : S1.length = committedInstanceEvals vk F := by
    simp [S1, P, Midfall.Gen.ProtocolPlan.ofKey, Midfall.Gen.queryKeys, committedInstanceEvals,
      committedColumns, hcomm, List.filter_map, Function.comp_def]
  have hE : P.evals = S1 ++ (P.adviceQueries.map (fun q => (.advice 0 q.1, q.2)) ++
      (P.fixedQueries.map (fun q => (.fixed q.1, q.2)) ++
        ((List.range P.permColumns).map (fun i => (.sigma i, 0)) ++
          (P.permEvals 0 P.permSets ++
            (Midfall.Gen.ProtocolPlan.lookupEvals 0 P.helpers ++
              (List.range P.trash).map (fun i => (.trash 0 i, 0))))))) := by
    simp only [Midfall.Gen.ProtocolPlan.evals, S1, List.append_assoc]
  have hslice1 : (P.evals.drop 0).take S1.length = S1 := by rw [hE]; simp
  have hseg1 : S1.map f = (rd.evals.drop 0).take S1.length := by
    have h := map_slice_eq f hmap 0 S1.length
    rw [hslice1] at h
    exact h
  have he : S1.map f = (Formulas.splitEvals vk F rd.evals).committed := by
    simp only [Formulas.splitEvals]
    rw [← hlen1]
    simpa using hseg1
  rw [← he]
  simp [S1, P, Midfall.Gen.ProtocolPlan.ofKey, Midfall.Gen.queryKeys, committedColumns, hcomm, f,
    List.filter_map, Function.comp_def, List.map_map]

/-- A found advice query has the evaluation named by its column and rotation. -/
theorem rowLin_advice_eval_at (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (q : Column × Rotation) (i : ℕ)
    (hfind : vk.cs.adviceQueries.toList.findIdx?
      (fun q' => q'.1.index == q.1.index && q'.2 == q.2) = some i)
    (hadv : vk.cs.adviceQueries.toList.map (fun q =>
      rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.advice 0 q.1.index) q.2.int) =
      (Formulas.splitEvals vk F rd.evals).advice) :
    Formulas.slotEval vk F rd.evals (.advice 0 q.1.index) q.2 =
      some (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.advice 0 q.1.index) q.2.int) := by
  obtain ⟨hi, hq⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
  have hb := hq.1
  simp at hb
  have hcol : (vk.cs.adviceQueries.toList[i]'hi).1.index = q.1.index := hb.1
  have hb2 := hb.2
  change ((vk.cs.adviceQueries.toList[i]'hi).2.int == q.2.int) = true at hb2
  have hrot : (vk.cs.adviceQueries.toList[i]'hi).2.int = q.2.int := beq_iff_eq.mp hb2
  unfold Formulas.slotEval
  simp only [ne_eq, hfind]
  rw [← hadv, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp only [Option.map_some, not_true_eq_false, ↓reduceIte]
  rw [hcol, hrot]

/-- A found committed-instance query has the evaluation named by its column and rotation. -/
theorem rowLin_instance_eval_at (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (q : Column × Rotation) (i : ℕ)
    (hfind : (vk.cs.instanceQueries.toList.filter fun q' =>
      decide (q'.1.index < committedColumns F)).findIdx?
      (fun q' => q'.1.index == q.1.index && q'.2 == q.2) = some i)
    (hins : (vk.cs.instanceQueries.toList.filter fun q' =>
      decide (q'.1.index < committedColumns F)).map (fun q' =>
        rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.instance_ 0 q'.1.index) q'.2.int) =
      (Formulas.splitEvals vk F rd.evals).committed) :
    Formulas.slotEval vk F rd.evals (.instance_ 0 q.1.index) q.2 =
      some (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.instance_ 0 q.1.index) q.2.int) := by
  obtain ⟨hi, hq⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
  have hb := hq.1
  simp at hb
  have hcol : ((vk.cs.instanceQueries.toList.filter fun q' =>
    decide (q'.1.index < committedColumns F))[i]'hi).1.index = q.1.index := hb.1
  have hb2 := hb.2
  change (((vk.cs.instanceQueries.toList.filter fun q' =>
    decide (q'.1.index < committedColumns F))[i]'hi).2.int == q.2.int) = true at hb2
  have hrot : ((vk.cs.instanceQueries.toList.filter fun q' =>
    decide (q'.1.index < committedColumns F))[i]'hi).2.int = q.2.int := beq_iff_eq.mp hb2
  unfold Formulas.slotEval
  simp only [ne_eq, hfind]
  rw [← hins, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp only [Option.map_some, not_true_eq_false, ↓reduceIte]
  rw [hcol, hrot]

/-- A found fixed query has the evaluation named by its column and rotation (simple selectors do
    not occur in `queryShape`; the hypothesis also describes their back-filled value 1). -/
theorem rowLin_fixed_eval_at (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (q : Column × Rotation) (i : ℕ)
    (hfind : vk.cs.fixedQueries.toList.findIdx?
      (fun q' => q'.1.index == q.1.index && q'.2 == q.2) = some i)
    (hfx : vk.cs.fixedQueries.toList.map (fun q' =>
      if vk.cs.hasSimpleSelectorCol q'.1.index then 1 else
        rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.fixed q'.1.index) q'.2.int) =
      Formulas.fixedEvalsOf vk.cs (Formulas.splitEvals vk F rd.evals).fixedRead)
    (hsimple : vk.cs.hasSimpleSelectorCol q.1.index = false) :
    Formulas.slotEval vk F rd.evals (.fixed q.1.index) q.2 =
      some (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.fixed q.1.index) q.2.int) := by
  obtain ⟨hi, hq⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
  have hb := hq.1
  simp at hb
  have hcol : (vk.cs.fixedQueries.toList[i]'hi).1.index = q.1.index := hb.1
  have hb2 := hb.2
  change ((vk.cs.fixedQueries.toList[i]'hi).2.int == q.2.int) = true at hb2
  have hrot : (vk.cs.fixedQueries.toList[i]'hi).2.int = q.2.int := beq_iff_eq.mp hb2
  have hnot : vk.cs.hasSimpleSelectorCol (vk.cs.fixedQueries.toList[i]'hi).1.index = false := by
    rw [hcol]
    exact hsimple
  unfold Formulas.slotEval
  simp only [hfind]
  rw [← hfx, List.getElem?_map, List.getElem?_eq_getElem hi]
  simp only [Option.map_some, hnot, ↓reduceIte]
  rw [hcol, hrot]
  simp

/-- The lookup evaluation record at a valid lookup number is the corresponding tuple of the own
    split. -/
theorem rowLin_lookup_named_at (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (l : ℕ)
    (hlook : ((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.mapIdx
      (lookupEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd)) =
      (Formulas.splitEvals vk F rd.evals).lookups.map (fun ev =>
        (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p))))
    (hl : l < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length) :
    ∃ ev, (Formulas.splitEvals vk F rd.evals).lookups[l]? = some ev ∧
      lookupEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd l
          ((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers[l]'hl) =
        (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p)) := by
  have helen : l < (Formulas.splitEvals vk F rd.evals).lookups.length := by
    have hlen := congrArg List.length hlook
    simp only [List.length_mapIdx, List.length_map] at hlen
    omega
  have hget := congrArg (fun xs => xs[l]?) hlook
  rw [List.getElem?_eq_getElem (by simpa using hl),
    List.getElem?_eq_getElem (by simpa using helen)] at hget
  simp only [List.getElem_mapIdx, List.getElem_map] at hget
  refine ⟨(Formulas.splitEvals vk F rd.evals).lookups[l]'helen,
    List.getElem?_eq_getElem helen, Option.some.inj hget⟩

/-- The permutation evaluation record at a valid product number is the corresponding member of
    `permSetsOf`. -/
theorem rowLin_perm_named_at (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (i : ℕ)
    (hsets : (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
      (permEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd) =
      permSetsOf (Formulas.splitEvals vk F rd.evals).perm (permSets vk))
    (hi : i < permSets vk) :
    permEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd i =
      (permSetsOf (Formulas.splitEvals vk F rd.evals).perm (permSets vk))[i]'(by
        simp [permSetsOf, hi]) := by
  have hiP : i < (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets := hi
  have hget := congrArg (fun xs => xs[i]?) hsets
  rw [List.getElem?_eq_getElem (by
      simp only [List.length_map, List.length_range]
      exact hiP),
    List.getElem?_eq_getElem (by simp [permSetsOf, hi])] at hget
  simpa only [List.getElem_map, List.getElem_range] using Option.some.inj hget

/-- Boolean equality of rotations is equality of their integer rotations. -/
theorem rowLin_rotation_beq_iff (r s : Rotation) : (r == s) = true ↔ r.int = s.int := by
  change (r.int == s.int) = true ↔ r.int = s.int
  exact beq_iff_eq

/-- The evaluation of a permutation product at one of its three opened rotations is its named
    evaluation. -/
theorem rowLin_perm_eval (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (i : ℕ) (rot : Rotation)
    (hsets : (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
      (permEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd) =
      permSetsOf (Formulas.splitEvals vk F rd.evals).perm (permSets vk))
    (hplen : (Formulas.splitEvals vk F rd.evals).perm.length = permEvals (permSets vk))
    (hi : i < permSets vk)
    (hrot : rot = .cur ∨ rot = .next ∨
      (i + 1 < permSets vk ∧ rot = .value (Permutation.negI32
        (Permutation.asI32 (blinding vk + 1))))) :
    Formulas.slotEval vk F rd.evals (.permProduct 0 i) rot =
      some (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.permProduct 0 i) rot.int) := by
  have hlen : permEvals (permSets vk) = 3 * permSets vk - 1 := by
    simp [Schedule.permEvals]
  have hcur : (Rotation.cur == Rotation.cur) = true := by decide
  have hnext : (Rotation.next == Rotation.next) = true := by decide
  have hcurnext : (Rotation.cur == Rotation.next) = false := by decide
  have hnextcur : (Rotation.next == Rotation.cur) = false := by decide
  rcases hrot with rfl | rfl | ⟨hilast, rfl⟩
  · have hbound : 3 * i < (Formulas.splitEvals vk F rd.evals).perm.length := by
      rw [hplen, hlen]
      omega
    have hget := congrArg Permutation.SetEvaluated.permutationProductEval
      (rowLin_perm_named_at vk F rd i hsets hi)
    have hget' : rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.permProduct 0 i) 0 =
        (Formulas.splitEvals vk F rd.evals).perm.getD (3 * i) 0 := by
      simpa [permEvalsOf, permSetsOf, hi, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hbound] using hget
    have hval : (Formulas.splitEvals vk F rd.evals).perm[3 * i]'hbound =
        rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.permProduct 0 i) 0 := by
      rw [hget']
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbound]
    simp [Formulas.slotEval, hcur, hval]
    rw [List.getElem?_eq_getElem hbound, hval]
    rfl
  · have hbound : 3 * i + 1 < (Formulas.splitEvals vk F rd.evals).perm.length := by
      rw [hplen, hlen]
      omega
    have hget := congrArg Permutation.SetEvaluated.permutationProductNextEval
      (rowLin_perm_named_at vk F rd i hsets hi)
    have hget' : rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.permProduct 0 i) 1 =
        (Formulas.splitEvals vk F rd.evals).perm.getD (3 * i + 1) 0 := by
      simpa [permEvalsOf, permSetsOf, hi, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hbound] using hget
    have hval : (Formulas.splitEvals vk F rd.evals).perm[3 * i + 1]'hbound =
        rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.permProduct 0 i) 1 := by
      rw [hget']
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbound]
    simp [Formulas.slotEval, hnextcur, hnext, hval]
    rw [List.getElem?_eq_getElem hbound, hval]
    rfl
  · have hbound : 3 * i + 2 < (Formulas.splitEvals vk F rd.evals).perm.length := by
      rw [hplen, hlen]
      omega
    have hget := congrArg Permutation.SetEvaluated.permutationProductLastEval
      (rowLin_perm_named_at vk F rd i hsets hi)
    have hilastP : i + 1 < (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets := hilast
    have hget' : rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.permProduct 0 i)
        (-((Midfall.Gen.ProtocolPlan.ofKey vk F).rotationLast : Int)) =
        (Formulas.splitEvals vk F rd.evals).perm.getD (3 * i + 2) 0 := by
      simpa [permEvalsOf, permSetsOf, hi, hilast, hilastP, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hbound] using hget
    have hli := lastRow_int (Midfall.Proofs.blinding_le vk)
    have hn0 : -((blinding vk + 1 : ℕ) : Int) ≠ 0 := by omega
    have hn1 : -((blinding vk + 1 : ℕ) : Int) ≠ 1 := by omega
    have hnot0 : (Rotation.value (Permutation.negI32 (Permutation.asI32 (blinding vk + 1))) ==
        Rotation.cur) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have hi := (rowLin_rotation_beq_iff _ _).mp h
      simp only [Rotation.int] at hi
      rw [hli] at hi
      exact hn0 hi
    have hnot1 : (Rotation.value (Permutation.negI32 (Permutation.asI32 (blinding vk + 1))) ==
        Rotation.next) = false := by
      apply Bool.eq_false_iff.mpr
      intro h
      have hi := (rowLin_rotation_beq_iff _ _).mp h
      simp only [Rotation.int] at hi
      rw [hli] at hi
      exact hn1 hi
    have heq : (Rotation.value (Permutation.negI32 (Permutation.asI32 (blinding vk + 1))) ==
        Rotation.value (Permutation.negI32 (Permutation.asI32 (blinding vk + 1)))) = true := by
      apply (rowLin_rotation_beq_iff _ _).mpr
      rfl
    have hval : (Formulas.splitEvals vk F rd.evals).perm[3 * i + 2]'hbound =
        rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.permProduct 0 i)
          (Rotation.value (Permutation.negI32 (Permutation.asI32 (blinding vk + 1)))).int := by
      change _ = rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.permProduct 0 i)
        (Permutation.negI32 (Permutation.asI32 (blinding vk + 1)))
      rw [hli]
      change _ = rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.permProduct 0 i)
        (-((Midfall.Gen.ProtocolPlan.ofKey vk F).rotationLast : Int))
      rw [hget']
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbound]
    simp [Formulas.slotEval, hnot0, hnot1, heq, hilast, hval]
    rw [List.getElem?_eq_getElem hbound, hval]

/-- The multiplicity evaluation of a lookup is its named read. -/
theorem rowLin_lookupM_eval (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (l : ℕ)
    (hlook : ((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.mapIdx
      (lookupEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd)) =
      (Formulas.splitEvals vk F rd.evals).lookups.map (fun ev =>
        (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p))))
    (hl : l < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length) :
    Formulas.slotEval vk F rd.evals (.lookupM 0 l) .cur =
      some (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.lookupM 0 l) 0) := by
  obtain ⟨ev, hev, hget⟩ := rowLin_lookup_named_at vk F rd l hlook hl
  have hm := congrArg Logup.Evals.multiplicitiesEval hget
  have hm' : ev.1 = rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.lookupM 0 l) 0 := by
    simpa [lookupEvalsOf] using hm.symm
  have hcur : (Rotation.cur == Rotation.cur) = true := by decide
  simp [Formulas.slotEval, hev, hcur, hm']

/-- A helper evaluation of a lookup is the named read at its helper number. -/
theorem rowLin_lookupHelper_eval (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (l j : ℕ)
    (hlook : ((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.mapIdx
      (lookupEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd)) =
      (Formulas.splitEvals vk F rd.evals).lookups.map (fun ev =>
        (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p))))
    (hl : l < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length)
    (hj : j < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers[l]'hl) :
    Formulas.slotEval vk F rd.evals (.lookupHelper 0 l j) .cur =
      some (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.lookupHelper 0 l j) 0) := by
  obtain ⟨ev, hev, hget⟩ := rowLin_lookup_named_at vk F rd l hlook hl
  have hh := congrArg Logup.Evals.helperEvals hget
  have hhlist := congrArg Array.toList hh
  have hvals : (List.range ((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers[l]'hl)).map (fun k =>
      rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.lookupHelper 0 l k) 0) = ev.2.1 := by
    simpa [lookupEvalsOf] using hhlist
  have hjR : j < (List.range ((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers[l]'hl)).length := by
    simp only [List.length_range]
    exact hj
  have hgetj : ev.2.1[j]? = some (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F)
      (.lookupHelper 0 l j) 0) := by
    rw [← hvals, List.getElem?_map, List.getElem?_eq_getElem hjR]
    simp only [List.getElem_range, Option.map_some]
  have hcur : (Rotation.cur == Rotation.cur) = true := by decide
  simp [Formulas.slotEval, hev, hcur, hgetj]

/-- The accumulator evaluation of a lookup at the current or next row is its named read. -/
theorem rowLin_lookupAcc_eval (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (l : ℕ) (rot : Rotation)
    (hlook : ((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.mapIdx
      (lookupEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd)) =
      (Formulas.splitEvals vk F rd.evals).lookups.map (fun ev =>
        (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p))))
    (hl : l < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length)
    (hrot : rot = .cur ∨ rot = .next) :
    Formulas.slotEval vk F rd.evals (.lookupAcc 0 l) rot =
      some (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.lookupAcc 0 l) rot.int) := by
  obtain ⟨ev, hev, hget⟩ := rowLin_lookup_named_at vk F rd l hlook hl
  have hcur : (Rotation.cur == Rotation.cur) = true := by decide
  have hnext : (Rotation.next == Rotation.next) = true := by decide
  have hnextcur : (Rotation.next == Rotation.cur) = false := by decide
  rcases hrot with rfl | rfl
  · have ha := congrArg Logup.Evals.accumulatorEval hget
    have ha' : ev.2.2.1 = rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.lookupAcc 0 l) 0 := by
      simpa [lookupEvalsOf] using ha.symm
    simp [Formulas.slotEval, hev, hcur, ha']
    rfl
  · have ha := congrArg Logup.Evals.accumulatorNextEval hget
    have ha' : ev.2.2.2 = rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.lookupAcc 0 l) 1 := by
      simpa [lookupEvalsOf] using ha.symm
    simp [Formulas.slotEval, hev, hnextcur, hnext, ha']
    rfl

/-- A sigma evaluation at the current row is the named sigma read. -/
theorem rowLin_sigma_eval (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (i : ℕ)
    (hsig : (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permColumns).map
      (fun j => rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.sigma j) 0) =
      (Formulas.splitEvals vk F rd.evals).sigma)
    (hi : i < (Midfall.Gen.ProtocolPlan.ofKey vk F).permColumns) :
    Formulas.slotEval vk F rd.evals (.sigma i) .cur =
      some (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.sigma i) 0) := by
  have hcur : (Rotation.cur == Rotation.cur) = true := by decide
  have hiR : i < (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permColumns).length := by
    simp only [List.length_range]
    exact hi
  simp only [Formulas.slotEval, ne_eq, not_false_eq_true, ↓reduceIte, hcur]
  rw [← hsig, List.getElem?_map, List.getElem?_eq_getElem hiR]
  simp only [List.getElem_range, Option.map_some]
  simp

/-- A trash evaluation at the current row is the named trash read. -/
theorem rowLin_trash_eval (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (i : ℕ)
    (hte : (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map
      (fun j => rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.trash 0 j) 0) =
      (Formulas.splitEvals vk F rd.evals).trash)
    (hi : i < (Midfall.Gen.ProtocolPlan.ofKey vk F).trash) :
    Formulas.slotEval vk F rd.evals (.trash 0 i) .cur =
      some (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.trash 0 i) 0) := by
  have hcur : (Rotation.cur == Rotation.cur) = true := by decide
  have hiR : i < (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).length := by
    simp only [List.length_range]
    exact hi
  simp only [Formulas.slotEval, ne_eq, not_false_eq_true, ↓reduceIte, hcur]
  rw [← hte, List.getElem?_map, List.getElem?_eq_getElem hiR]
  simp only [List.getElem_range, Option.map_some]
  simp

/-- A list search succeeds at a member satisfying its predicate. -/
theorem rowLin_findIdx_of_mem {α : Type} (qs : List α) (pred : α → Bool) (q : α)
    (hq : q ∈ qs) (hp : pred q = true) : ∃ i, qs.findIdx? pred = some i := by
  have hs : (qs.findIdx? pred).isSome = true := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨q, hq, hp⟩
  cases h : qs.findIdx? pred with
  | none => rw [h] at hs; cases hs
  | some i => exact ⟨i, rfl⟩

/-- The `i`th entry of `List.range n` is `i`, when `i < n`. -/
theorem rowLin_range_getElem (n i : ℕ) (hi : i < n) : (List.range n)[i]? = some i := by
  rw [List.getElem?_eq_getElem (by simpa using hi)]
  simp

/-- Adding one to every member adds the list's length to its sum. -/
theorem rowLin_sum_add_one (ns : List ℕ) : (ns.map (· + 1)).sum = ns.sum + ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih]; omega

/-- **Slot evaluations are the named reads.** On every entry of `queryShape` carrying a slot,
    the own `slotEval` succeeds with the evaluation that the key's protocol plan names. The proof
    splits by slot family; the permutation last-row block is treated separately because `dropLast`
    is precisely the condition that the third evaluation exists. -/
theorem rowLin_slotEval_of_mem (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (hk : KeyShape vk F) (rd : Reads (Fr p) G₁)
    (hlen : rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length)
    (slot : CommitSlot) (rot : Rotation)
    (hs : (some slot, rot) ∈ queryShape vk F) :
    Formulas.slotEval vk F rd.evals slot rot =
      some (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) slot rot.int) := by
  obtain ⟨hadv, hsig, hfx, hte, hlook, hsets⟩ :=
    rowLin_namedEvals vk F (#[] : Array (Fr p)) hk rd hlen
  have hplen := rowLin_perm_length vk F rd hk hlen
  have hins0 := rowLin_committed_named vk F hk rd hlen
  have hcc : committedColumns F = 1 := by
    unfold committedColumns
    rw [hk.trace.committed]
    rfl
  have hins : (vk.cs.instanceQueries.toList.filter fun q =>
      decide (q.1.index < committedColumns F)).map (fun q =>
        rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.instance_ 0 q.1.index) q.2.int) =
      (Formulas.splitEvals vk F rd.evals).committed := by
    rw [hcc]
    exact hins0
  cases slot with
  | advice proof col =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with ⟨q, hq, hp, hc⟩ | hs
      · subst proof
        subst col
        have hr : (rot == rot) = true := (rowLin_rotation_beq_iff _ _).mpr rfl
        obtain ⟨i, hf⟩ := rowLin_findIdx_of_mem vk.cs.adviceQueries.toList
          (fun q' => q'.1.index == q.index && q'.2 == rot) (q, rot) (by simpa using hq)
          (by simp [hr])
        exact rowLin_advice_eval_at vk F rd (q, rot) i hf hadv
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
  | instance_ proof col =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with ⟨q, hq, hp, hc⟩ | hs
      · subst proof
        subst col
        have hq' : (q, rot) ∈ vk.cs.instanceQueries.toList.filter
            (fun q' => decide (q'.1.index < committedColumns F)) := by
          exact List.mem_filter.mpr ⟨by simpa using hq.1, by simpa using hq.2⟩
        have hr : (rot == rot) = true := (rowLin_rotation_beq_iff _ _).mpr rfl
        obtain ⟨i, hf⟩ := rowLin_findIdx_of_mem (vk.cs.instanceQueries.toList.filter fun q' =>
          decide (q'.1.index < committedColumns F))
          (fun q' => q'.1.index == q.index && q'.2 == rot) (q, rot) hq' (by simp [hr])
        exact rowLin_instance_eval_at vk F rd (q, rot) i hf hins
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
  | permProduct proof i =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with ⟨a, ha, hcur | hnext⟩ | hs
      · obtain ⟨⟨hp, hi⟩, hr⟩ := hcur
        subst proof
        subst i
        subst rot
        exact rowLin_perm_eval vk F rd a .cur hsets hplen ha (Or.inl rfl)
      · obtain ⟨⟨hp, hi⟩, hr⟩ := hnext
        subst proof
        subst i
        subst rot
        exact rowLin_perm_eval vk F rd a .next hsets hplen ha (Or.inr (Or.inl rfl))
      · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hs
        have hj' : j + 1 < permSets vk := by
          simp only [List.length_dropLast, List.length_map, List.length_range] at hj
          omega
        rw [List.getElem_dropLast hj] at heq
        simp only [List.getElem_map, List.getElem_range, Prod.mk.injEq, Option.some.injEq,
          CommitSlot.permProduct.injEq] at heq
        obtain ⟨⟨hp, hi⟩, hr⟩ := heq
        subst proof
        subst i
        subst rot
        exact rowLin_perm_eval vk F rd j _ hsets hplen (by omega)
          (Or.inr (Or.inr ⟨hj', rfl⟩))
  | lookupM proof l =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨hn, hp, hr⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · subst proof
        subst rot
        obtain ⟨n, hn⟩ := hn
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hn
        simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at heq
        obtain ⟨hl, -⟩ := heq
        subst l
        have hl' : k < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length := by
          simpa [helperCounts, Midfall.Gen.ProtocolPlan.ofKey] using hk
        exact rowLin_lookupM_eval vk F rd k hlook hl'
  | lookupHelper proof l j =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨n, hn, hj, hp, hr⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · subst proof
        subst rot
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hn
        simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at heq
        obtain ⟨hl, hn'⟩ := heq
        subst l
        subst n
        have hl' : k < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length := by
          simpa [helperCounts, Midfall.Gen.ProtocolPlan.ofKey] using hk
        exact rowLin_lookupHelper_eval vk F rd k j hlook hl' hj
  | lookupAcc proof l =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨n, hn, ⟨⟨hp, hl⟩, hr⟩ | ⟨⟨hp, hl⟩, hr⟩⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · subst proof
        obtain ⟨x, hx⟩ := hn
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hx
        simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at heq
        obtain ⟨hl', -⟩ := heq
        subst l
        subst n
        have hl'' : k < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length := by
          simpa [helperCounts, Midfall.Gen.ProtocolPlan.ofKey] using hk
        subst rot
        exact rowLin_lookupAcc_eval vk F rd k .cur hlook hl'' (Or.inl rfl)
      · subst proof
        obtain ⟨x, hx⟩ := hn
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hx
        simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at heq
        obtain ⟨hl', -⟩ := heq
        subst l
        subst n
        have hl'' : k < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length := by
          simpa [helperCounts, Midfall.Gen.ProtocolPlan.ofKey] using hk
        subst rot
        exact rowLin_lookupAcc_eval vk F rd k .next hlook hl'' (Or.inr rfl)
  | trash proof i =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨hi, hp, hr⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · subst proof
        subst rot
        exact rowLin_trash_eval vk F rd i hte
          (by simpa [Midfall.Gen.ProtocolPlan.ofKey] using hi)
  | fixed col =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨q, ⟨⟨hq, hsimple⟩, hc⟩⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · rw [← hc]
        have hq' : (q, rot) ∈ vk.cs.fixedQueries.toList := by simpa using hq
        have hr : (rot == rot) = true := (rowLin_rotation_beq_iff _ _).mpr rfl
        obtain ⟨i, hf⟩ := rowLin_findIdx_of_mem vk.cs.fixedQueries.toList
          (fun q' => q'.1.index == q.index && q'.2 == rot) (q, rot) hq' (by simp [hr])
        exact rowLin_fixed_eval_at vk F rd (q, rot) i hf hfx (by simpa using hsimple)
  | sigma i =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨hi, hr⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · subst rot
        apply rowLin_sigma_eval vk F rd i hsig
        change i < vk.cs.permutation.columns.size
        rw [← hk.trace.counts.2.1]
        exact hi
  | anon n =>
      simp [queryShape, permShape, lookupShape] at hs
      have hs' := List.mem_of_mem_dropLast hs
      simp at hs'

/-- Reading a list after the length of a prefix is reading the middle block. -/
theorem rowLin_getElem_append_add {α : Type} (A B C : List α) (i : ℕ) (hi : i < B.length) :
    (A ++ B ++ C)[A.length + i]? = B[i]? := by
  simp only [List.getElem?_append, List.length_append]
  have h1 : ¬ A.length + i < A.length := by omega
  have h2 : A.length + i - A.length = i := by omega
  simp [h1, h2, hi]

/-- The positions of a lookup helper and accumulator in `lookupComs` are exactly the offsets used
    by `slotCommitment`: the sum of `n + 1` over the preceding lookups. -/
theorem rowLin_lookupComs_at (ns : List ℕ) (m l j : ℕ)
    (hl : l < ns.length) (hj : j < ns.getD l 0) :
    (Midfall.Gen.ProtocolPlan.lookupComs m ns)[((ns.take l).map (· + 1)).sum + j]? =
        some (.lookupHelper 0 (m + l) j) ∧
      (Midfall.Gen.ProtocolPlan.lookupComs m ns)[((ns.take l).map (· + 1)).sum +
        ns.getD l 0]? = some (.lookupAcc 0 (m + l)) := by
  induction ns generalizing m l with
  | nil => simp at hl
  | cons n ns ih =>
      cases l with
      | zero =>
          simp only [List.take_zero, List.map_nil, List.sum_nil, Nat.zero_add,
            List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some,
            Midfall.Gen.ProtocolPlan.lookupComs, List.length_map, List.length_range,
            List.length_append, List.length_cons, List.length_nil]
          constructor
          · have h := rowLin_getElem_append_add ([] : List CommitSlot)
              ((List.range n).map (CommitSlot.lookupHelper 0 m))
              ([CommitSlot.lookupAcc 0 m] ++ Midfall.Gen.ProtocolPlan.lookupComs (m + 1) ns) j
              (by simpa using hj)
            have hjR : (List.range n)[j]? = some j := by
              rw [List.getElem?_eq_getElem (by simpa using hj)]
              simp
            rw [List.getElem?_map, hjR] at h
            simpa using h
          · have h := rowLin_getElem_append_add
              ((List.range n).map (CommitSlot.lookupHelper 0 m))
              ([CommitSlot.lookupAcc 0 m] : List CommitSlot)
              (Midfall.Gen.ProtocolPlan.lookupComs (m + 1) ns) 0 (by simp)
            simpa using h
      | succ l =>
          have hl' : l < ns.length := by simpa using hl
          have hj' : j < ns.getD l 0 := by simpa using hj
          obtain ⟨h1, h2⟩ := ih (m + 1) l hl' hj'
          have hprefix : (((List.range n).map (CommitSlot.lookupHelper 0 m)) ++
              [CommitSlot.lookupAcc 0 m]).length = n + 1 := by simp
          constructor
          · have h := rowLin_getElem_append_add
              (((List.range n).map (CommitSlot.lookupHelper 0 m)) ++ [CommitSlot.lookupAcc 0 m])
              (Midfall.Gen.ProtocolPlan.lookupComs (m + 1) ns) ([] : List CommitSlot)
              (((ns.take l).map (· + 1)).sum + j)
              (List.getElem?_eq_some_iff.mp h1).1
            simp only [List.append_nil, hprefix] at h
            rw [show (((n :: ns).take (l + 1)).map (· + 1)).sum + j =
              n + 1 + (((ns.take l).map (· + 1)).sum + j) by simp; omega]
            simpa [Midfall.Gen.ProtocolPlan.lookupComs, List.append_assoc, Nat.add_assoc, Nat.add_left_comm,
              Nat.add_comm] using h.trans h1
          · have h := rowLin_getElem_append_add
              (((List.range n).map (CommitSlot.lookupHelper 0 m)) ++ [CommitSlot.lookupAcc 0 m])
              (Midfall.Gen.ProtocolPlan.lookupComs (m + 1) ns) ([] : List CommitSlot)
              (((ns.take l).map (· + 1)).sum + ns.getD l 0)
              (List.getElem?_eq_some_iff.mp h2).1
            simp only [List.append_nil, hprefix] at h
            rw [show (((n :: ns).take (l + 1)).map (· + 1)).sum + (n :: ns).getD (l + 1) 0 =
              n + 1 + (((ns.take l).map (· + 1)).sum + ns.getD l 0) by simp; omega]
            simpa [Midfall.Gen.ProtocolPlan.lookupComs, List.append_assoc, Nat.add_assoc, Nat.add_left_comm,
              Nat.add_comm] using h.trans h2

/-- The accumulator position in `lookupComs` is the sum of `n + 1` over the preceding lookups
    plus the current helper count; unlike helper positions, it also exists when that count is 0. -/
theorem rowLin_lookupAcc_at (ns : List ℕ) (m l : ℕ) (hl : l < ns.length) :
    (Midfall.Gen.ProtocolPlan.lookupComs m ns)[((ns.take l).map (· + 1)).sum +
      ns.getD l 0]? = some (.lookupAcc 0 (m + l)) := by
  induction ns generalizing m l with
  | nil => simp at hl
  | cons n ns ih =>
      cases l with
      | zero =>
          have h := rowLin_getElem_append_add
            ((List.range n).map (CommitSlot.lookupHelper 0 m))
            ([CommitSlot.lookupAcc 0 m] : List CommitSlot)
            (Midfall.Gen.ProtocolPlan.lookupComs (m + 1) ns) 0 (by simp)
          simpa [Midfall.Gen.ProtocolPlan.lookupComs] using h
      | succ l =>
          have hl' : l < ns.length := by simpa using hl
          have h2 := ih (m + 1) l hl'
          have hprefix : (((List.range n).map (CommitSlot.lookupHelper 0 m)) ++
              [CommitSlot.lookupAcc 0 m]).length = n + 1 := by simp
          have h := rowLin_getElem_append_add
            (((List.range n).map (CommitSlot.lookupHelper 0 m)) ++ [CommitSlot.lookupAcc 0 m])
            (Midfall.Gen.ProtocolPlan.lookupComs (m + 1) ns) ([] : List CommitSlot)
            (((ns.take l).map (· + 1)).sum + ns.getD l 0)
            (List.getElem?_eq_some_iff.mp h2).1
          simp only [List.append_nil, hprefix] at h
          rw [show (((n :: ns).take (l + 1)).map (· + 1)).sum + (n :: ns).getD (l + 1) 0 =
            n + 1 + (((ns.take l).map (· + 1)).sum + ns.getD l 0) by simp; omega]
          simpa [Midfall.Gen.ProtocolPlan.lookupComs, List.append_assoc, Nat.add_assoc,
            Nat.add_left_comm, Nat.add_comm] using h.trans h2

/-- A successful indexed read in the mapped commitment list gives the named commitment. -/
theorem rowLin_com_at (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (pr : Abs.Proof (Fr p) G₁) (slot : CommitSlot) (i : ℕ)
    (hcom : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.map (fun s =>
      rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com s)) = pr.coms)
    (hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[i]? = some slot) :
    pr.coms[i]? = some (rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com slot)) := by
  rw [← hcom, List.getElem?_map, hAt]
  rfl

/-- An advice commitment at its position in `adviceReadOrder` is the named advice commitment. -/
theorem rowLin_advice_com (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (pr : Abs.Proof (Fr p) G₁) (col i : ℕ)
    (hcom : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.map (fun s =>
      rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com s)) = pr.coms)
    (hfind : Formulas.adviceCommitPos vk.cs col = some i) :
    Formulas.slotCommitment vk F pr (.advice 0 col) =
      some (rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com (.advice 0 col))) := by
  obtain ⟨hi, hcol⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
  have hcol' : (adviceReadOrder vk.cs)[i]'hi = col := by simpa using hcol.1
  have horder : adviceReadOrder vk.cs =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten := rfl
  have hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[i]? = some (.advice 0 col) := by
    let A := (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map (CommitSlot.advice 0)
    let R := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length).map
        (CommitSlot.lookupM 0) ++
      (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
        (CommitSlot.permProduct 0) ++
      Midfall.Gen.ProtocolPlan.lookupComs 0 (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers ++
      (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (CommitSlot.trash 0)
    have hC : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments = A ++ R := by
      simp only [A, R, Midfall.Gen.ProtocolPlan.commitments, List.append_assoc]
    have hi' : i < A.length := by
      dsimp only [A]
      rw [List.length_map, ← horder]
      exact hi
    have hA : A[i]? = some (.advice 0 col) := by
      dsimp only [A]
      rw [List.getElem?_map, ← horder, List.getElem?_eq_getElem hi]
      simp [hcol']
    rw [hC, List.getElem?_append]
    simp only [hi', ↓reduceIte, hA]
  unfold Formulas.slotCommitment
  simp only [ne_eq, hfind, Option.bind_some]
  exact rowLin_com_at vk F rd pr (.advice 0 col) i hcom hAt

/-- Every input of a successful `Except` list walk has a successful step. -/
theorem rowLin_mapM_ok_mem {α β : Type} {f : α → Except Fault β} {l : List α} {bs : List β}
    (h : l.mapM f = .ok bs) : ∀ a ∈ l, ∃ b, f a = .ok b := by
  induction l generalizing bs with
  | nil => simp
  | cons a l ih =>
      rw [List.mapM_cons] at h
      obtain ⟨b, hb, h⟩ := bind_ok h
      obtain ⟨bs', hbs', h⟩ := bind_ok h
      cases h
      intro a' ha'
      rcases List.mem_cons.mp ha' with rfl | ha'
      · exact ⟨b, hb⟩
      · exact ih hbs' a' ha'

/-- Successful linearization checks the two query-column bounds used by the own commitment
    formulas. The advice bound comes from the advice commitment read; the fixed bound comes from
    the fixed key commitment read. -/
theorem rowLin_queryBounds_via (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (cp : ChunkPartials p)
    (hk : KeyShape vk F)
    (rd : Reads (Fr p) G₁) (qs : Array (VerifierQuery (Fr p) G₁))
    (h : linearizeAtVia cp E F vk inst (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) = .ok qs) :
    (∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns) ∧
      (∀ e ∈ vk.cs.fixedQueries, vk.cs.hasSimpleSelectorCol e.1.index = false →
        e.1.index < vk.fixedCommitments.size) := by
  have ht := rowLin_traceShape vk F rd
  have ha := rowLin_algebraShape vk F inst rd hk.trace
  have hcom : F.committedInstances = true := hk.trace.committed
  have hc : (if F.committedInstances then (solCommitted : Array (Array G₁))
      else arrayReplicate (solInstances inst).size (#[] : Array G₁)).size = 1 := by
    rw [hcom]
    rfl
  unfold linearizeAtVia Midfall.Reference.linearizeVia at h
  obtain ⟨es, hes, h⟩ := bind_ok h
  obtain ⟨lc, hlc, h⟩ := bind_ok h
  obtain ⟨ci, hci⟩ := eq_singleton hc
  obtain ⟨ac, hac⟩ := eq_singleton ht.advice
  obtain ⟨ie, hie⟩ := eq_singleton ha.inst
  obtain ⟨ae, hae⟩ := eq_singleton ha.advice
  obtain ⟨pe, hpe, hsets⟩ := eq_singleton_of_map ha.perm
  obtain ⟨le, hle, hlk⟩ := eq_singleton_of_map ha.lookups
  obtain ⟨te, hte, htr⟩ := eq_singleton_of_map ha.trash
  rw [hci, hac, hie, hae, hpe, hle, hte, ha.committed] at h
  unfold Verifier.collectQueries at h
  obtain ⟨perProof, hper, h⟩ := bind_ok h
  obtain ⟨fixed, hfix, h⟩ := bind_ok h
  cases h
  simp only [List.zip_cons_cons, List.zip_nil_right, List.length_cons, List.length_nil,
    zero_add, List.range_one, List.mapM_cons, List.mapM_nil] at hper
  obtain ⟨one, hone, hper⟩ := bind_ok hper
  cases hper
  obtain ⟨adv, hadvq, hone⟩ := bind_ok hone
  obtain ⟨ins, hinsq, hone⟩ := bind_ok hone
  obtain ⟨bf, hbf, hone⟩ := bind_ok hone
  obtain ⟨perm, hperm, hone⟩ := bind_ok hone
  cases hone
  constructor
  · intro e he
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (Array.mem_def.1 he)
    have hzip : (i, e) ∈ (List.range vk.cs.adviceQueries.toList.length).zip
        vk.cs.adviceQueries.toList := by
      apply List.mem_iff_getElem.mpr
      refine ⟨i, by simpa using hi, ?_⟩
      simp only [List.getElem_zip, List.getElem_range, heq]
    obtain ⟨q, hq⟩ := rowLin_mapM_ok_mem hadvq (i, e) hzip
    obtain ⟨com, hcom, hq⟩ := bind_ok hq
    obtain ⟨ev, hev, hq⟩ := bind_ok hq
    have hget0 : ac[(i, e).2.1.index]? = some com := by
      unfold Permutation.atIndex at hcom
      cases hg : ac[(i, e).2.1.index]? with
      | none => rw [hg] at hcom; cases hcom
      | some c => rw [hg] at hcom; cases hcom; rfl
    have hget : ac[e.1.index]? = some com := by simpa using hget0
    have hi' := (Array.getElem?_eq_some_iff.mp hget).1
    have hacSize : ac.size = vk.cs.numAdviceColumns := by
      have hh := hac
      simp [traceOf] at hh
      rw [← hh]
      simp
    rwa [hacSize] at hi'
  · intro e he hsimple
    obtain ⟨i, hi, heq⟩ := List.getElem_of_mem (Array.mem_def.1 he)
    have hzip : (i, e) ∈ ((List.range vk.cs.fixedQueries.toList.length).zip
        vk.cs.fixedQueries.toList).filter (fun q => !vk.cs.hasSimpleSelectorCol q.2.1.index) := by
      apply List.mem_filter.mpr
      refine ⟨?_, by simpa using hsimple⟩
      apply List.mem_iff_getElem.mpr
      refine ⟨i, by simpa using hi, ?_⟩
      simp only [List.getElem_zip, List.getElem_range, heq]
    obtain ⟨q, hq⟩ := rowLin_mapM_ok_mem hfix (i, e) hzip
    obtain ⟨com, hcom, hq⟩ := bind_ok hq
    obtain ⟨ev, hev, hq⟩ := bind_ok hq
    have hget0 : vk.fixedCommitments[(i, e).2.1.index]? = some com := by
      unfold Permutation.atIndex at hcom
      cases hg : vk.fixedCommitments[(i, e).2.1.index]? with
      | none => rw [hg] at hcom; cases hcom
      | some c => rw [hg] at hcom; cases hcom; rfl
    have hget : vk.fixedCommitments[e.1.index]? = some com := by simpa using hget0
    exact (Array.getElem?_eq_some_iff.mp hget).1

theorem rowLin_queryBounds (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (hk : KeyShape vk F)
    (rd : Reads (Fr p) G₁) (qs : Array (VerifierQuery (Fr p) G₁))
    (h : linearizeAt E F vk inst (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) = .ok qs) :
    (∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns) ∧
      (∀ e ∈ vk.cs.fixedQueries, vk.cs.hasSimpleSelectorCol e.1.index = false →
        e.1.index < vk.fixedCommitments.size) := by
  exact rowLin_queryBounds_via E F vk inst (rustPartials (p := p)) hk rd qs
    (by simpa [Midfall.Proofs.ZeroSafe.linearizeAtVia_rust] using h)


/-- The commitment named by a slot: proof commitments are read by name, committed instances are
    the identity, and fixed and sigma commitments come from the key. This is the `some`-slot case of
    the main package's `comT`, without its unused quotient parameters. -/
def rowLin_slotPoint (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) : CommitSlot → G₁
  | .fixed c => vk.fixedCommitments.getD c 1
  | .sigma i => vk.permutation.commitments.getD i 1
  | .instance_ _ _ => 1
  | .anon _ => 1
  | s => rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com s)

/-- A successful indexed read in a commitment list whose prefix is the plan's commitments. -/
theorem rowLin_com_at_prefix (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (pr : Abs.Proof (Fr p) G₁) (slot : CommitSlot) (i : ℕ)
    (hcom : pr.coms.take (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.length =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.map (fun s =>
        rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com s)))
    (hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[i]? = some slot) :
    pr.coms[i]? = some (rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com slot)) := by
  have hi : i < (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.length :=
    (List.getElem?_eq_some_iff.mp hAt).1
  have h1 : (pr.coms.take (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.length)[i]? =
      pr.coms[i]? := by
    rw [List.getElem?_take]; simp [hi]
  rw [← h1, hcom, List.getElem?_map, hAt]
  rfl

theorem rowLin_advice_com_prefix (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (rd : Reads (Fr p) G₁) (pr : Abs.Proof (Fr p) G₁) (col i : ℕ)
    (hcom : pr.coms.take (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.length =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.map (fun s =>
        rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com s)))
    (hfind : Formulas.adviceCommitPos vk.cs col = some i) :
    Formulas.slotCommitment vk F pr (.advice 0 col) =
      some (rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com (.advice 0 col))) := by
  obtain ⟨hi, hcol⟩ := List.findIdx?_eq_some_iff_getElem.mp hfind
  have hcol' : (adviceReadOrder vk.cs)[i]'hi = col := by simpa using hcol.1
  have horder : adviceReadOrder vk.cs =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten := rfl
  have hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[i]? = some (.advice 0 col) := by
    let A := (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map (CommitSlot.advice 0)
    let R := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length).map
        (CommitSlot.lookupM 0) ++
      (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
        (CommitSlot.permProduct 0) ++
      Midfall.Gen.ProtocolPlan.lookupComs 0 (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers ++
      (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (CommitSlot.trash 0)
    have hC : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments = A ++ R := by
      simp only [A, R, Midfall.Gen.ProtocolPlan.commitments, List.append_assoc]
    have hi' : i < A.length := by
      dsimp only [A]
      rw [List.length_map, ← horder]
      exact hi
    have hA : A[i]? = some (.advice 0 col) := by
      dsimp only [A]
      rw [List.getElem?_map, ← horder, List.getElem?_eq_getElem hi]
      simp [hcol']
    rw [hC, List.getElem?_append]
    simp only [hi', ↓reduceIte, hA]
  unfold Formulas.slotCommitment
  simp only [ne_eq, hfind, Option.bind_some]
  exact rowLin_com_at_prefix vk F rd pr (.advice 0 col) i hcom hAt

/-- **Slot commitments are the named commitments.** With query columns in range (a consequence of
    successful `collectQueries`), every slotted entry of `queryShape` has the commitment named by
    the protocol plan or by the key. -/
theorem rowLin_slotCommitment_of_mem_prefix (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (hk : KeyShape vk F) (rd : Reads (Fr p) G₁) (pr : Abs.Proof (Fr p) G₁)
    (hcom : pr.coms.take (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.length =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.map (fun s =>
        rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com s)))
    (hadv : ∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns)
    (hfix : ∀ e ∈ vk.cs.fixedQueries, vk.cs.hasSimpleSelectorCol e.1.index = false →
      e.1.index < vk.fixedCommitments.size)
    (slot : CommitSlot) (rot : Rotation)
    (hs : (some slot, rot) ∈ queryShape vk F) :
    Formulas.slotCommitment vk F pr slot = some (rowLin_slotPoint vk F rd slot) := by
  have horder : adviceReadOrder vk.cs =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten := rfl
  have hcc : committedColumns F = 1 := by
    unfold committedColumns
    rw [hk.trace.committed]
    rfl
  have hLenAdvice : ((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map
      (CommitSlot.advice 0)).length = (adviceReadOrder vk.cs).length := by
    rw [List.length_map, ← horder]
  have hPhelpers : (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length = vk.cs.lookups.size := by
    simp only [Midfall.Gen.ProtocolPlan.ofKey, helperCounts, List.length_map, Array.length_toList]
  have hPsets : (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets = permSets vk := rfl
  have hHelperLen : (helperCounts vk).length = vk.cs.lookups.size := by
    simp [helperCounts]
  have hPtrash : (Midfall.Gen.ProtocolPlan.ofKey vk F).trash = vk.cs.trashcans.size := rfl
  cases slot with
  | advice proof col =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with ⟨q, hq, hp, hc⟩ | hs
      · subst proof
        subst col
        have hq' : (q, rot) ∈ vk.cs.adviceQueries := hq
        have hcol : q.index < vk.cs.numAdviceColumns := hadv (q, rot) hq'
        have hm := mem_advice vk.cs hk.trace.adviceSize hcol
        have hm' : q.index ∈ adviceReadOrder vk.cs := by
          rw [horder]
          exact hm
        obtain ⟨i, hi⟩ := rowLin_findIdx_of_mem (adviceReadOrder vk.cs) (· == q.index) q.index hm'
          (beq_self_eq_true _)
        exact rowLin_advice_com_prefix vk F rd pr q.index i hcom hi
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
  | instance_ proof col =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with ⟨q, hq, hp, hc⟩ | hs
      · subst proof
        subst col
        have hz : q.index = 0 := by
          have hb := hq.2
          rw [hcc] at hb
          omega
        simp [Formulas.slotCommitment, rowLin_slotPoint, hcc, hq.2, hz]
        rfl
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
  | permProduct proof i =>
      simp [queryShape, permShape, lookupShape] at hs
      have hi : i < permSets vk := by
        rcases hs with ⟨a, ha, h⟩ | hs
        · obtain ⟨⟨-, hi⟩ | ⟨-, hi⟩⟩ := h <;> simp_all
        · have hs' := List.mem_of_mem_dropLast hs
          simp at hs'
          omega
      have hp : proof = 0 := by
        rcases hs with ⟨a, ha, h⟩ | hs
        · obtain ⟨⟨hp, -⟩ | ⟨hp, -⟩⟩ := h <;> simp_all
        · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hs
          rw [List.getElem_dropLast hj] at heq
          simp only [List.getElem_map, List.getElem_range, Prod.mk.injEq, Option.some.injEq,
            CommitSlot.permProduct.injEq] at heq
          exact heq.1.1.symm
      subst proof
      let A := (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map
          (CommitSlot.advice 0) ++
        (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length).map
          (CommitSlot.lookupM 0)
      let B := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
        (CommitSlot.permProduct 0)
      let C := Midfall.Gen.ProtocolPlan.lookupComs 0
          (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers ++
        (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (CommitSlot.trash 0)
      have hC : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments = A ++ B ++ C := by
        simp only [A, B, C, Midfall.Gen.ProtocolPlan.commitments, List.append_assoc]
      have hbase : A.length + i = (adviceReadOrder vk.cs).length + vk.cs.lookups.size + i := by
        simp only [A, List.length_append, List.length_map, List.length_range, hLenAdvice, hPhelpers]
      have hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[
          (adviceReadOrder vk.cs).length + vk.cs.lookups.size + i]? =
          some (.permProduct 0 i) := by
        rw [hC, ← hbase]
        have hiP : i < (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets := hi
        have hi' : i < B.length := by simpa only [B, List.length_map, List.length_range] using hiP
        rw [rowLin_getElem_append_add A B C i hi']
        simp only [B, List.getElem?_map, rowLin_range_getElem _ _ hiP, Option.map_some]
      simpa [Formulas.slotCommitment, rowLin_slotPoint] using
        rowLin_com_at_prefix vk F rd pr (.permProduct 0 i) _ hcom hAt
  | lookupM proof l =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨hn, hp, hr⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · subst proof
        obtain ⟨x, hx⟩ := hn
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hx
        simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at heq
        obtain ⟨hl, -⟩ := heq
        subst l
        let A := (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map
          (CommitSlot.advice 0)
        let B := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length).map
          (CommitSlot.lookupM 0)
        let C := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
            (CommitSlot.permProduct 0) ++
          Midfall.Gen.ProtocolPlan.lookupComs 0 (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (CommitSlot.trash 0)
        have hC : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments = A ++ B ++ C := by
          simp only [A, B, C, Midfall.Gen.ProtocolPlan.commitments, List.append_assoc]
        have hbase : A.length + k = (adviceReadOrder vk.cs).length + k := by
          simp only [A, hLenAdvice]
        have hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[
            (adviceReadOrder vk.cs).length + k]? = some (.lookupM 0 k) := by
          rw [hC, ← hbase]
          have hk0 : k < vk.cs.lookups.size := by
            have hm := (List.of_mem_zip hx).1
            exact List.mem_range.mp hm
          have hk' : k < B.length := by
            simp only [B, List.length_map, List.length_range, hPhelpers]
            exact hk0
          rw [rowLin_getElem_append_add A B C k hk']
          have hkP : k < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length := by
            rw [hPhelpers]
            exact hk0
          simp only [B, List.getElem?_map, rowLin_range_getElem _ _ hkP, Option.map_some]
        simpa [Formulas.slotCommitment, rowLin_slotPoint] using
          rowLin_com_at_prefix vk F rd pr (.lookupM 0 k) _ hcom hAt
  | lookupHelper proof l j =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨n, hn, hj, hp, hr⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · subst proof
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hn
        simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at heq
        obtain ⟨hl, hn'⟩ := heq
        subst l
        subst n
        have hl' : k < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length := by
          simpa [helperCounts, Midfall.Gen.ProtocolPlan.ofKey] using hk
        have hj' : j < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.getD k 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']
          exact hj
        have hAtB := (rowLin_lookupComs_at (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers 0 k j
          hl' hj').1
        let A := (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map
            (CommitSlot.advice 0) ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length).map
            (CommitSlot.lookupM 0) ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
            (CommitSlot.permProduct 0)
        let B := Midfall.Gen.ProtocolPlan.lookupComs 0
          (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers
        let C := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (CommitSlot.trash 0)
        have hC : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments = A ++ B ++ C := by
          simp only [A, B, C, Midfall.Gen.ProtocolPlan.commitments, List.append_assoc]
        have hbase : A.length + (((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.take k).map
            (· + 1)).sum + j = (adviceReadOrder vk.cs).length + vk.cs.lookups.size +
              permSets vk + (((helperCounts vk).take k).map (· + 1)).sum + j := by
          simp only [A, List.length_append, List.length_map, List.length_range, hLenAdvice, hPhelpers]
          rfl
        have hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[
            (adviceReadOrder vk.cs).length + vk.cs.lookups.size + permSets vk +
              (((helperCounts vk).take k).map (· + 1)).sum + j]? =
            some (.lookupHelper 0 k j) := by
          rw [hC, ← hbase]
          simpa [Nat.add_assoc] using
            (rowLin_getElem_append_add A B C _ (List.getElem?_eq_some_iff.mp hAtB).1).trans hAtB
        simpa [Formulas.slotCommitment, rowLin_slotPoint] using
          rowLin_com_at_prefix vk F rd pr (.lookupHelper 0 k j) _ hcom hAt
  | lookupAcc proof l =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨n, hn, h⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · obtain ⟨x, hx⟩ := hn
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hx
        simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at heq
        obtain ⟨hl, hn'⟩ := heq
        have hh : proof = 0 ∧ l = n := by
          rcases h with hcur | hnext
          · exact hcur.1
          · exact hnext.1
        have hp : proof = 0 := hh.1
        have hl0 : l = n := hh.2
        subst proof
        subst l
        subst n
        have hl' : k < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length := by
          simpa [helperCounts, Midfall.Gen.ProtocolPlan.ofKey] using hk
        have hAtB := rowLin_lookupAcc_at (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers 0 k hl'
        let A := (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map
            (CommitSlot.advice 0) ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length).map
            (CommitSlot.lookupM 0) ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
            (CommitSlot.permProduct 0)
        let B := Midfall.Gen.ProtocolPlan.lookupComs 0
          (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers
        let C := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (CommitSlot.trash 0)
        have hC : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments = A ++ B ++ C := by
          simp only [A, B, C, Midfall.Gen.ProtocolPlan.commitments, List.append_assoc]
        have hbase : A.length + (((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.take k).map
            (· + 1)).sum + (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.getD k 0 =
            (adviceReadOrder vk.cs).length + vk.cs.lookups.size + permSets vk +
              (((helperCounts vk).take k).map (· + 1)).sum + (helperCounts vk).getD k 0 := by
          simp only [A, List.length_append, List.length_map, List.length_range, hLenAdvice, hPhelpers]
          rfl
        have hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[
            (adviceReadOrder vk.cs).length + vk.cs.lookups.size + permSets vk +
              (((helperCounts vk).take k).map (· + 1)).sum + (helperCounts vk).getD k 0]? =
            some (.lookupAcc 0 k) := by
          rw [hC, ← hbase]
          simpa [Nat.add_assoc] using
            (rowLin_getElem_append_add A B C _ (List.getElem?_eq_some_iff.mp hAtB).1).trans hAtB
        simpa [Formulas.slotCommitment, rowLin_slotPoint] using
          rowLin_com_at_prefix vk F rd pr (.lookupAcc 0 k) _ hcom hAt
  | trash proof i =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨hi, hp, hr⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · subst proof
        let A := (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map
            (CommitSlot.advice 0) ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length).map
            (CommitSlot.lookupM 0) ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
            (CommitSlot.permProduct 0) ++
          Midfall.Gen.ProtocolPlan.lookupComs 0 (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers
        let B := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (CommitSlot.trash 0)
        let C : List CommitSlot := []
        have hC : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments = A ++ B ++ C := by
          simp only [A, B, C, Midfall.Gen.ProtocolPlan.commitments, List.append_assoc,
            List.append_nil]
        have hbase : A.length + i = (adviceReadOrder vk.cs).length + vk.cs.lookups.size +
            permSets vk + ((helperCounts vk).map (· + 1)).sum + i := by
          simp only [A, List.length_append, List.length_map, List.length_range, hLenAdvice,
            hPhelpers, Midfall.Proofs.Algebra.Stages.lookupComs_length, rowLin_sum_add_one]
          simp only [hPsets, hHelperLen]
          rfl
        have hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[
            (adviceReadOrder vk.cs).length + vk.cs.lookups.size + permSets vk +
              ((helperCounts vk).map (· + 1)).sum + i]? = some (.trash 0 i) := by
          rw [hC, ← hbase]
          have hiP : i < (Midfall.Gen.ProtocolPlan.ofKey vk F).trash := by
            rw [hPtrash]
            exact hi
          have hi' : i < B.length := by
            simp only [B, List.length_map, List.length_range]
            exact hiP
          rw [rowLin_getElem_append_add A B C i hi']
          simp only [B, List.getElem?_map, rowLin_range_getElem _ _ hiP, Option.map_some]
        simpa [Formulas.slotCommitment, rowLin_slotPoint] using
          rowLin_com_at_prefix vk F rd pr (.trash 0 i) _ hcom hAt
  | fixed col =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨q, ⟨⟨hq, hsimple⟩, hc⟩⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · rw [← hc]
        have hcol : q.index < vk.fixedCommitments.size := hfix (q, rot) (by simpa using hq)
          (by simpa using hsimple)
        simp [Formulas.slotCommitment, rowLin_slotPoint, Array.getElem?_eq_getElem hcol,
          Array.getD_eq_getD_getElem?]
  | sigma i =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨hi, hr⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · simp [Formulas.slotCommitment, rowLin_slotPoint, Array.getElem?_eq_getElem hi,
          Array.getD_eq_getD_getElem?]
  | anon n =>
      simp [queryShape, permShape, lookupShape] at hs
      have hs' := List.mem_of_mem_dropLast hs
      simp at hs'

/-- **Slot commitments are the named commitments.** With query columns in range (a consequence of
    successful `collectQueries`), every slotted entry of `queryShape` has the commitment named by
    the protocol plan or by the key. -/
theorem rowLin_slotCommitment_of_mem (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (hk : KeyShape vk F) (rd : Reads (Fr p) G₁) (pr : Abs.Proof (Fr p) G₁)
    (hcom : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.map (fun s =>
      rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com s)) = pr.coms)
    (hadv : ∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns)
    (hfix : ∀ e ∈ vk.cs.fixedQueries, vk.cs.hasSimpleSelectorCol e.1.index = false →
      e.1.index < vk.fixedCommitments.size)
    (slot : CommitSlot) (rot : Rotation)
    (hs : (some slot, rot) ∈ queryShape vk F) :
    Formulas.slotCommitment vk F pr slot = some (rowLin_slotPoint vk F rd slot) := by
  have horder : adviceReadOrder vk.cs =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten := rfl
  have hcc : committedColumns F = 1 := by
    unfold committedColumns
    rw [hk.trace.committed]
    rfl
  have hLenAdvice : ((Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map
      (CommitSlot.advice 0)).length = (adviceReadOrder vk.cs).length := by
    rw [List.length_map, ← horder]
  have hPhelpers : (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length = vk.cs.lookups.size := by
    simp only [Midfall.Gen.ProtocolPlan.ofKey, helperCounts, List.length_map, Array.length_toList]
  have hPsets : (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets = permSets vk := rfl
  have hHelperLen : (helperCounts vk).length = vk.cs.lookups.size := by
    simp [helperCounts]
  have hPtrash : (Midfall.Gen.ProtocolPlan.ofKey vk F).trash = vk.cs.trashcans.size := rfl
  cases slot with
  | advice proof col =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with ⟨q, hq, hp, hc⟩ | hs
      · subst proof
        subst col
        have hq' : (q, rot) ∈ vk.cs.adviceQueries := hq
        have hcol : q.index < vk.cs.numAdviceColumns := hadv (q, rot) hq'
        have hm := mem_advice vk.cs hk.trace.adviceSize hcol
        have hm' : q.index ∈ adviceReadOrder vk.cs := by
          rw [horder]
          exact hm
        obtain ⟨i, hi⟩ := rowLin_findIdx_of_mem (adviceReadOrder vk.cs) (· == q.index) q.index hm'
          (beq_self_eq_true _)
        exact rowLin_advice_com vk F rd pr q.index i hcom hi
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
  | instance_ proof col =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with ⟨q, hq, hp, hc⟩ | hs
      · subst proof
        subst col
        have hz : q.index = 0 := by
          have hb := hq.2
          rw [hcc] at hb
          omega
        simp [Formulas.slotCommitment, rowLin_slotPoint, hcc, hq.2, hz]
        rfl
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
  | permProduct proof i =>
      simp [queryShape, permShape, lookupShape] at hs
      have hi : i < permSets vk := by
        rcases hs with ⟨a, ha, h⟩ | hs
        · obtain ⟨⟨-, hi⟩ | ⟨-, hi⟩⟩ := h <;> simp_all
        · have hs' := List.mem_of_mem_dropLast hs
          simp at hs'
          omega
      have hp : proof = 0 := by
        rcases hs with ⟨a, ha, h⟩ | hs
        · obtain ⟨⟨hp, -⟩ | ⟨hp, -⟩⟩ := h <;> simp_all
        · obtain ⟨j, hj, heq⟩ := List.getElem_of_mem hs
          rw [List.getElem_dropLast hj] at heq
          simp only [List.getElem_map, List.getElem_range, Prod.mk.injEq, Option.some.injEq,
            CommitSlot.permProduct.injEq] at heq
          exact heq.1.1.symm
      subst proof
      let A := (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map
          (CommitSlot.advice 0) ++
        (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length).map
          (CommitSlot.lookupM 0)
      let B := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
        (CommitSlot.permProduct 0)
      let C := Midfall.Gen.ProtocolPlan.lookupComs 0
          (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers ++
        (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (CommitSlot.trash 0)
      have hC : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments = A ++ B ++ C := by
        simp only [A, B, C, Midfall.Gen.ProtocolPlan.commitments, List.append_assoc]
      have hbase : A.length + i = (adviceReadOrder vk.cs).length + vk.cs.lookups.size + i := by
        simp only [A, List.length_append, List.length_map, List.length_range, hLenAdvice, hPhelpers]
      have hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[
          (adviceReadOrder vk.cs).length + vk.cs.lookups.size + i]? =
          some (.permProduct 0 i) := by
        rw [hC, ← hbase]
        have hiP : i < (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets := hi
        have hi' : i < B.length := by simpa only [B, List.length_map, List.length_range] using hiP
        rw [rowLin_getElem_append_add A B C i hi']
        simp only [B, List.getElem?_map, rowLin_range_getElem _ _ hiP, Option.map_some]
      simpa [Formulas.slotCommitment, rowLin_slotPoint] using
        rowLin_com_at vk F rd pr (.permProduct 0 i) _ hcom hAt
  | lookupM proof l =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨hn, hp, hr⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · subst proof
        obtain ⟨x, hx⟩ := hn
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hx
        simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at heq
        obtain ⟨hl, -⟩ := heq
        subst l
        let A := (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map
          (CommitSlot.advice 0)
        let B := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length).map
          (CommitSlot.lookupM 0)
        let C := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
            (CommitSlot.permProduct 0) ++
          Midfall.Gen.ProtocolPlan.lookupComs 0 (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (CommitSlot.trash 0)
        have hC : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments = A ++ B ++ C := by
          simp only [A, B, C, Midfall.Gen.ProtocolPlan.commitments, List.append_assoc]
        have hbase : A.length + k = (adviceReadOrder vk.cs).length + k := by
          simp only [A, hLenAdvice]
        have hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[
            (adviceReadOrder vk.cs).length + k]? = some (.lookupM 0 k) := by
          rw [hC, ← hbase]
          have hk0 : k < vk.cs.lookups.size := by
            have hm := (List.of_mem_zip hx).1
            exact List.mem_range.mp hm
          have hk' : k < B.length := by
            simp only [B, List.length_map, List.length_range, hPhelpers]
            exact hk0
          rw [rowLin_getElem_append_add A B C k hk']
          have hkP : k < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length := by
            rw [hPhelpers]
            exact hk0
          simp only [B, List.getElem?_map, rowLin_range_getElem _ _ hkP, Option.map_some]
        simpa [Formulas.slotCommitment, rowLin_slotPoint] using
          rowLin_com_at vk F rd pr (.lookupM 0 k) _ hcom hAt
  | lookupHelper proof l j =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨n, hn, hj, hp, hr⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · subst proof
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hn
        simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at heq
        obtain ⟨hl, hn'⟩ := heq
        subst l
        subst n
        have hl' : k < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length := by
          simpa [helperCounts, Midfall.Gen.ProtocolPlan.ofKey] using hk
        have hj' : j < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.getD k 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl']
          exact hj
        have hAtB := (rowLin_lookupComs_at (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers 0 k j
          hl' hj').1
        let A := (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map
            (CommitSlot.advice 0) ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length).map
            (CommitSlot.lookupM 0) ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
            (CommitSlot.permProduct 0)
        let B := Midfall.Gen.ProtocolPlan.lookupComs 0
          (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers
        let C := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (CommitSlot.trash 0)
        have hC : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments = A ++ B ++ C := by
          simp only [A, B, C, Midfall.Gen.ProtocolPlan.commitments, List.append_assoc]
        have hbase : A.length + (((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.take k).map
            (· + 1)).sum + j = (adviceReadOrder vk.cs).length + vk.cs.lookups.size +
              permSets vk + (((helperCounts vk).take k).map (· + 1)).sum + j := by
          simp only [A, List.length_append, List.length_map, List.length_range, hLenAdvice, hPhelpers]
          rfl
        have hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[
            (adviceReadOrder vk.cs).length + vk.cs.lookups.size + permSets vk +
              (((helperCounts vk).take k).map (· + 1)).sum + j]? =
            some (.lookupHelper 0 k j) := by
          rw [hC, ← hbase]
          simpa [Nat.add_assoc] using
            (rowLin_getElem_append_add A B C _ (List.getElem?_eq_some_iff.mp hAtB).1).trans hAtB
        simpa [Formulas.slotCommitment, rowLin_slotPoint] using
          rowLin_com_at vk F rd pr (.lookupHelper 0 k j) _ hcom hAt
  | lookupAcc proof l =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨n, hn, h⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · obtain ⟨x, hx⟩ := hn
        obtain ⟨k, hk, heq⟩ := List.getElem_of_mem hx
        simp only [List.getElem_zip, List.getElem_range, Prod.mk.injEq] at heq
        obtain ⟨hl, hn'⟩ := heq
        have hh : proof = 0 ∧ l = n := by
          rcases h with hcur | hnext
          · exact hcur.1
          · exact hnext.1
        have hp : proof = 0 := hh.1
        have hl0 : l = n := hh.2
        subst proof
        subst l
        subst n
        have hl' : k < (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length := by
          simpa [helperCounts, Midfall.Gen.ProtocolPlan.ofKey] using hk
        have hAtB := rowLin_lookupAcc_at (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers 0 k hl'
        let A := (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map
            (CommitSlot.advice 0) ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length).map
            (CommitSlot.lookupM 0) ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
            (CommitSlot.permProduct 0)
        let B := Midfall.Gen.ProtocolPlan.lookupComs 0
          (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers
        let C := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (CommitSlot.trash 0)
        have hC : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments = A ++ B ++ C := by
          simp only [A, B, C, Midfall.Gen.ProtocolPlan.commitments, List.append_assoc]
        have hbase : A.length + (((Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.take k).map
            (· + 1)).sum + (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.getD k 0 =
            (adviceReadOrder vk.cs).length + vk.cs.lookups.size + permSets vk +
              (((helperCounts vk).take k).map (· + 1)).sum + (helperCounts vk).getD k 0 := by
          simp only [A, List.length_append, List.length_map, List.length_range, hLenAdvice, hPhelpers]
          rfl
        have hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[
            (adviceReadOrder vk.cs).length + vk.cs.lookups.size + permSets vk +
              (((helperCounts vk).take k).map (· + 1)).sum + (helperCounts vk).getD k 0]? =
            some (.lookupAcc 0 k) := by
          rw [hC, ← hbase]
          simpa [Nat.add_assoc] using
            (rowLin_getElem_append_add A B C _ (List.getElem?_eq_some_iff.mp hAtB).1).trans hAtB
        simpa [Formulas.slotCommitment, rowLin_slotPoint] using
          rowLin_com_at vk F rd pr (.lookupAcc 0 k) _ hcom hAt
  | trash proof i =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨hi, hp, hr⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · subst proof
        let A := (Midfall.Gen.ProtocolPlan.ofKey vk F).advicePhases.flatten.map
            (CommitSlot.advice 0) ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length).map
            (CommitSlot.lookupM 0) ++
          (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
            (CommitSlot.permProduct 0) ++
          Midfall.Gen.ProtocolPlan.lookupComs 0 (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers
        let B := (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map (CommitSlot.trash 0)
        let C : List CommitSlot := []
        have hC : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments = A ++ B ++ C := by
          simp only [A, B, C, Midfall.Gen.ProtocolPlan.commitments, List.append_assoc,
            List.append_nil]
        have hbase : A.length + i = (adviceReadOrder vk.cs).length + vk.cs.lookups.size +
            permSets vk + ((helperCounts vk).map (· + 1)).sum + i := by
          simp only [A, List.length_append, List.length_map, List.length_range, hLenAdvice,
            hPhelpers, Midfall.Proofs.Algebra.Stages.lookupComs_length, rowLin_sum_add_one]
          simp only [hPsets, hHelperLen]
          rfl
        have hAt : (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments[
            (adviceReadOrder vk.cs).length + vk.cs.lookups.size + permSets vk +
              ((helperCounts vk).map (· + 1)).sum + i]? = some (.trash 0 i) := by
          rw [hC, ← hbase]
          have hiP : i < (Midfall.Gen.ProtocolPlan.ofKey vk F).trash := by
            rw [hPtrash]
            exact hi
          have hi' : i < B.length := by
            simp only [B, List.length_map, List.length_range]
            exact hiP
          rw [rowLin_getElem_append_add A B C i hi']
          simp only [B, List.getElem?_map, rowLin_range_getElem _ _ hiP, Option.map_some]
        simpa [Formulas.slotCommitment, rowLin_slotPoint] using
          rowLin_com_at vk F rd pr (.trash 0 i) _ hcom hAt
  | fixed col =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨q, ⟨⟨hq, hsimple⟩, hc⟩⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · rw [← hc]
        have hcol : q.index < vk.fixedCommitments.size := hfix (q, rot) (by simpa using hq)
          (by simpa using hsimple)
        simp [Formulas.slotCommitment, rowLin_slotPoint, Array.getElem?_eq_getElem hcol,
          Array.getD_eq_getD_getElem?]
  | sigma i =>
      simp [queryShape, permShape, lookupShape] at hs
      rcases hs with hs | ⟨hi, hr⟩
      · have hs' := List.mem_of_mem_dropLast hs
        simp at hs'
      · simp [Formulas.slotCommitment, rowLin_slotPoint, Array.getElem?_eq_getElem hi,
          Array.getD_eq_getD_getElem?]
  | anon n =>
      simp [queryShape, permShape, lookupShape] at hs
      have hs' := List.mem_of_mem_dropLast hs
      simp at hs'

/-- **Every query of a successful `linearize` covers its terms with labels** (proposal C10):
    for a trace and an algebra read of the key's shapes and one committed-instance row, a
    successful `linearizeAt` returns only queries satisfying `Opening.LabelsCover`. This is
    `labelsCover_linearizeVia` at Rust's partial products (`linearizeVia_rust`), rewritten through
    the definition of `linearizeAt`. -/
theorem linearize_labelsCover_via (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (cp : ChunkPartials p)
    (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (qs : Array (VerifierQuery (Fr p) G₁))
    (ht : TraceShape vk tr) (ha : AlgebraShape vk (committedColumns F) alg)
    (hc : (if F.committedInstances then (solCommitted : Array (Array G₁))
      else arrayReplicate (solInstances inst).size (#[] : Array G₁)).size = 1)
    (h : linearizeAtVia cp E F vk inst tr alg = .ok qs) :
    ∀ k : Fin qs.size, Midfall.Security.Opening.LabelsCover qs[k].commitment := by
  have h' : Midfall.Reference.linearizeVia cp
      E.delta vk tr.adviceCommitments
      (if F.committedInstances then (solCommitted : Array (Array G₁))
        else arrayReplicate (solInstances inst).size (#[] : Array G₁))
      tr.y tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges alg = .ok qs := by
    simpa [linearizeAtVia] using h
  exact Midfall.Security.Opening.labelsCover_linearizeVia ht ha hc h'

theorem linearize_labelsCover (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (qs : Array (VerifierQuery (Fr p) G₁))
    (ht : TraceShape vk tr) (ha : AlgebraShape vk (committedColumns F) alg)
    (hc : (if F.committedInstances then (solCommitted : Array (Array G₁))
      else arrayReplicate (solInstances inst).size (#[] : Array G₁)).size = 1)
    (h : linearizeAt E F vk inst tr alg = .ok qs) :
    ∀ k : Fin qs.size, Midfall.Security.Opening.LabelsCover qs[k].commitment := by
  exact linearize_labelsCover_via E F vk inst (rustPartials (p := p)) tr alg qs ht ha hc
    (by simpa [Midfall.Proofs.ZeroSafe.linearizeAtVia_rust] using h)


/-- The group value of a query's commitment, as the Reference uses it. -/
def rowLin_queryVal (v : VerifierQuery (Fr p) G₁) : Fr p × Option G₁ :=
  (v.eval, match v.commitment with
    | .onePiece _ c => some c
    | .linear ps ss ls =>
        if ps.size = ss.size ∧ ps.size = ls.size then
          some ((ps.toList.zip ss.toList).map fun (c, s) => gsmul s c).prod
        else none)

/-- The values the key's query shape names, for the entries that carry a slot. -/
def rowLin_nameVal (vk : VerifyingKey (Fr p) G₁) (F : Features) (rd : Reads (Fr p) G₁)
    (s : QueryShape) : Fr p × Option G₁ :=
  match s.1 with
  | none => (0, some 1)
  | some slot =>
      (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) slot s.2.int,
        some (rowLin_slotPoint vk F rd slot))

theorem rowLin_perm_values (vk : VerifyingKey (Fr p) G₁) (F : Features) (rd : Reads (Fr p) G₁)
    {b : Nat} (hb : b ≤ 2147483647)
    (hr : (Midfall.Gen.ProtocolPlan.ofKey vk F).rotationLast = b + 1) (x : Fr p) :
    ∃ qs, Permutation.Evaluated.queries ⟨permComsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd,
        ((List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
          (permEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd)).toArray⟩ vk.domain b x 0
          = .ok qs ∧
      qs.toList.map rowLin_queryVal =
        (permShape (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets b).map
          (rowLin_nameVal vk F rd) := by
  let P := Midfall.Gen.ProtocolPlan.ofKey vk F
  have hc : ∀ i < (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets,
      (permComsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd).permutationProductCommitments[i]? =
        some (rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com (.permProduct 0 i))) := by
    intro i hi
    simp [permComsOf, hi]
  have hs : ∀ i < (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets, ((List.range
      (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
      (permEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd)).toArray[i]? =
        some (permEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd i) := by
    intro i hi
    simp [hi]
  set sets := ((List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets).map
    (permEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd)).toArray with hS
  have hz : sets.size = (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets := by simp [hS]
  unfold Permutation.Evaluated.queries
  refine bind_image (mapM_image (g := List.map rowLin_queryVal) (h := fun e =>
    [rowLin_nameVal vk F rd (some (.permProduct 0 e.1), .cur),
      rowLin_nameVal vk F rd (some (.permProduct 0 e.1), .next)]) fun e he => ?_) fun head h1 => ?_
  · have h := mem_zip_range (l := sets.toList) (by simpa using he)
    have hi : e.1 < (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets := by
      rw [← hz, ← Array.length_toList]; exact (List.getElem?_eq_some_iff.1 h).1
    have h' : e.2 = permEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd e.1 := by
      have := hs e.1 hi
      rw [Array.getElem?_toList, this] at h
      exact (Option.some.inj h).symm
    refine ⟨_, by simp only [atIndex_ok (hc e.1 hi)]; rfl, ?_⟩
    rw [h']
    rfl
  refine bind_image (mapM_image (g := List.map rowLin_queryVal) (h := fun i =>
    [rowLin_nameVal vk F rd (some (.permProduct 0 i),
      .value (Permutation.negI32 (Permutation.asI32 (b + 1))))]) fun i hi => ?_) fun tail h2 => ?_
  · have hi' : i + 1 < (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets := by
      rw [hz] at hi
      cases hn : (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets with
      | zero => simp [hn] at hi
      | succ n =>
        rw [hn, List.range_succ] at hi
        simp at hi
        omega
    have e : (permEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd i).permutationProductLastEval =
        some (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.permProduct 0 i)
          (-((Midfall.Gen.ProtocolPlan.ofKey vk F).rotationLast : Int))) :=
      ite_eq_left hi'
    refine ⟨_, by
      simp only [atIndex_ok (hc i (by omega)), atIndex_ok (hs i (by omega))]
      dsimp only [bind, Except.bind]
      rw [e]
      rfl, ?_⟩
    simp only [List.map_cons, List.map_nil, rowLin_nameVal, P, Rotation.int, lastRow_int hb, hr]
    rfl
  · refine ⟨_, rfl, ?_⟩
    have := zip_range_num sets.toList fun i =>
      [rowLin_nameVal vk F rd (some (.permProduct 0 i), .cur),
        rowLin_nameVal vk F rd (some (.permProduct 0 i), .next)]
    rw [Array.length_toList, hz] at this
    simp only [permShape, Array.toList_append, List.map_append, List.map_flatten, h1, h2, hz,
      List.map_map, List.flatMap_def]
    rw [this, ← List.flatMap_def (f := fun i => [_]), ← List.map_eq_flatMap]
    rfl

theorem rowLin_lookup_values (vk : VerifyingKey (Fr p) G₁) (F : Features) (rd : Reads (Fr p) G₁)
    (x : Fr p) (l n : Nat) :
    ((⟨lookupComsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd l n,
        lookupEvalsOf (Midfall.Gen.ProtocolPlan.ofKey vk F) rd l n⟩ :
        Logup.Evaluated (Fr p) G₁).queries vk.domain x 0 l).toList.map rowLin_queryVal =
      (lookupShape l n).map (rowLin_nameVal vk F rd) := by
  unfold Logup.Evaluated.queries lookupShape
  simp only [List.map_append, List.map_map, List.map_cons, List.map_nil]
  congr 1
  congr 1
  refine List.ext_getElem (by simp [lookupComsOf, lookupEvalsOf]) fun i h1 h2 => ?_
  simp [lookupComsOf, lookupEvalsOf, rowLin_queryVal, rowLin_nameVal, VerifierQuery.new,
    rowLin_slotPoint, Rotation.int]

theorem rowLin_sigma_values (vk : VerifyingKey (Fr p) G₁) (F : Features) (rd : Reads (Fr p) G₁)
    (x : Fr p) (h : (Midfall.Gen.ProtocolPlan.ofKey vk F).permColumns =
      vk.permutation.commitments.size) :
    ((⟨((List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).permColumns).map fun i =>
        rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.sigma i) 0).toArray⟩ :
        Permutation.CommonEvaluated (Fr p)).queries vk.permutation x).toList.map
        rowLin_queryVal =
      (List.range vk.permutation.commitments.size).map
        fun i => rowLin_nameVal vk F rd (some (.sigma i), .cur) := by
  unfold Permutation.CommonEvaluated.queries
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  have hi : i < vk.permutation.commitments.size := by simpa using h2
  simp [rowLin_queryVal, rowLin_nameVal, VerifierQuery.new, rowLin_slotPoint, Rotation.int, hi,
    Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]

def rowLin_proofShape (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (b : Nat) : List QueryShape :=
  vk.cs.adviceQueries.toList.map (fun q => (some (.advice 0 q.1.index), q.2)) ++
    (vk.cs.instanceQueries.toList.filter fun q => decide (q.1.index < 1)).map
      (fun q => (some (.instance_ 0 q.1.index), q.2)) ++
    permShape (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets b ++
    ((List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length).zip
      (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers).flatMap
      (fun e => lookupShape e.1 e.2) ++
    (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).trash).map
      fun i => (some (.trash 0 i), .cur)

theorem rowLin_queryShape_split (vk : VerifyingKey (Fr p) G₁) (F : Features) {b : Nat}
    (hF : Schedule.committedColumns F = 1)
    (hb : vk.cs.blindingFactors = .ok b) :
    Schedule.queryShape vk F = rowLin_proofShape vk F b ++
      (vk.cs.fixedQueries.toList.filter fun q => !vk.cs.hasSimpleSelectorCol q.1.index).map
        (fun q => (some (.fixed q.1.index), q.2)) ++
      (List.range vk.permutation.commitments.size).map (fun i => (some (.sigma i), .cur)) ++
      [(none, .cur)] := by
  have h1 : Schedule.blinding vk = b := by simp [Schedule.blinding, hb]
  have h2 : (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers = Schedule.helperCounts vk := rfl
  have h3 : (Midfall.Gen.ProtocolPlan.ofKey vk F).trash = vk.cs.trashcans.size := rfl
  have h4 : (Midfall.Gen.ProtocolPlan.ofKey vk F).permSets = Schedule.permSets vk := rfl
  have h5 : (Schedule.helperCounts vk).length = vk.cs.lookups.size := by
    simp [Schedule.helperCounts]
  have h6 : (Midfall.Gen.ProtocolPlan.ofKey vk F).helpers.length = vk.cs.lookups.size := by
    rw [h2, h5]
  unfold Schedule.queryShape rowLin_proofShape
  rw [hF, h1, h2, h3, h4, h5]

set_option maxHeartbeats 800000 in
theorem rowLin_collect_values (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (hk : KeyShape vk F)
    (rd : Reads (Fr p) G₁) (lc : VerifierQuery (Fr p) G₁)
    (hadv : ∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns)
    (hfix' : ∀ e ∈ vk.cs.fixedQueries, vk.cs.hasSimpleSelectorCol e.1.index = false →
      e.1.index < vk.fixedCommitments.size) :
    ∃ qs : Array (VerifierQuery (Fr p) G₁), Verifier.collectQueries 1 vk rd.x solCommitted
        (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).adviceCommitments
        (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).instanceEvals
        (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).adviceEvals
        (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).permutationsEvaluated
        (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).lookupsEvaluated
        (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).trashcansEvaluated
        (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).fixedEvals
        (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).permutationsCommon lc
          = .ok qs ∧
      ∃ front, qs = (front ++ [lc]).toArray ∧
        front.map rowLin_queryVal =
          (Schedule.queryShape vk F).dropLast.map (rowLin_nameVal vk F rd) := by
  let Pp := Midfall.Gen.ProtocolPlan.ofKey vk F
  obtain ⟨b, hbf, hbn⟩ := hk.blinding
  have hbl : Schedule.blinding vk = b := by simp [Schedule.blinding, hbf]
  have hr : Pp.rotationLast = b + 1 := by rw [← hbl]; rfl
  have hb' : b ≤ 2147483647 := by
    rw [← hbl]; exact Midfall.Proofs.blinding_le vk
  have hF : Schedule.committedColumns F = 1 := by
    unfold Schedule.committedColumns; rw [hk.trace.committed]; rfl
  have hsig : vk.permutation.commitments.size = vk.cs.permutation.columns.size :=
    hk.trace.counts.2.1
  unfold Verifier.collectQueries
  dsimp only [traceOf, algebraOf]
  refine bind_image (mapM_single (T := fun one : List (VerifierQuery (Fr p) G₁) =>
    one.map rowLin_queryVal = (rowLin_proofShape vk F b).map (rowLin_nameVal vk F rd)) ?_) ?_
  · -- (1) the block of the proof
    dsimp only
    refine bind_image (mapM_image (g := List.map rowLin_queryVal)
      (h := fun e : Nat × Column × Rotation =>
        [rowLin_nameVal vk F rd (some (.advice 0 e.2.1.index), e.2.2)]) fun e he => ?_)
      fun adv h1 => ?_
    · have h := mem_zip_range (l := vk.cs.adviceQueries.toList) (by simpa using he)
      have hc := hadv _ (Array.mem_def.2 (List.mem_of_getElem? h))
      refine ⟨_, by
        rw [atIndex_ok (x := rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com (.advice 0 e.2.1.index))) (by simp [hc]),
          atIndex_ok (getElem?_image h _)]
        rfl, rfl⟩
    refine bind_image (mapM_image (g := List.map rowLin_queryVal)
      (h := fun e : Nat × Column × Rotation =>
      if e.2.1.index < 1 then
        [rowLin_nameVal vk F rd (some (.instance_ 0 e.2.1.index), e.2.2)] else [])
      fun e he => ?_) fun ins h2 => ?_
    · have h := mem_zip_range (l := vk.cs.instanceQueries.toList) (by simpa using he)
      by_cases hc : e.2.1.index < 1
      · refine ⟨_, by
          rw [ite_eq_left hc, atIndex_ok (x := (1 : G₁)) (by
            simp [Nat.lt_one_iff.1 hc]), atIndex_ok (getElem?_image h _)]
          rfl, ?_⟩
        rw [ite_eq_left hc]
        simp only [List.map_cons, List.map_nil, rowLin_queryVal, VerifierQuery.new, hc, ite_true]
        rfl
      · exact ⟨[], by rw [ite_eq_right hc]; rfl, by rw [ite_eq_right hc]; rfl⟩
    rw [hbf]
    refine bind_image (R := fun a => a = b) ⟨b, rfl, rfl⟩ ?_
    rintro _ rfl
    refine bind_image (rowLin_perm_values vk F rd hb' hr rd.x) fun perm h3 => ?_
    refine ⟨_, rfl, ?_⟩
    have e1 := zip_range_map vk.cs.adviceQueries.toList fun e : Column × Rotation =>
      rowLin_nameVal vk F rd (some (.advice 0 e.1.index), e.2)
    have e2 := zip_range_filter vk.cs.instanceQueries.toList
      (fun e : Column × Rotation => decide (e.1.index < 1)) fun e =>
        rowLin_nameVal vk F rd (some (.instance_ 0 e.1.index), e.2)
    rw [Array.length_toList] at e1 e2
    unfold rowLin_proofShape
    simp only [List.map_append, List.map_flatten, h1, h2, h3, List.map_flatMap, List.map_map]
    rw [← List.flatMap_def, ← List.map_eq_flatMap, e1, flatten_ite _
      (fun e : Nat × Column × Rotation => e.2.1.index < 1)
      (fun e => rowLin_nameVal vk F rd (some (.instance_ 0 e.2.1.index), e.2.2)), e2]
    congr 1
    · congr 1
      rw [List.flatMap_def, List.flatMap_def]
      refine congrArg List.flatten (List.ext_getElem (by simp) fun i i1 i2 => ?_)
      simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.getElem_mapIdx]
      exact rowLin_lookup_values vk F rd rd.x i _
    · conv_rhs => rw [List.map_eq_flatMap, List.flatMap_def]
      rw [List.flatMap_def]
      refine congrArg List.flatten (List.ext_getElem (by simp) fun i i1 i2 => ?_)
      simp [Trash.Evaluated.queries, rowLin_queryVal, rowLin_nameVal, VerifierQuery.new,
        rowLin_slotPoint, Rotation.int]
  · -- (2) the fixed queries
    rintro _ ⟨one, rfl, hone⟩
    refine bind_image (mapM_image (g := rowLin_queryVal)
      (h := fun e : Nat × Column × Rotation =>
      rowLin_nameVal vk F rd (some (.fixed e.2.1.index), e.2.2)) fun e he => ?_) fun fixed h1 => ?_
    · obtain ⟨he, hs⟩ := List.mem_filter.1 he
      have h := mem_zip_range (l := vk.cs.fixedQueries.toList) (by simpa using he)
      have hs' : vk.cs.hasSimpleSelectorCol e.2.1.index = false := by simpa using hs
      have hc := hfix' _ (Array.mem_def.2 (List.mem_of_getElem? h)) hs'
      refine ⟨_, by
        rw [atIndex_ok (Array.getElem?_eq_getElem hc), atIndex_ok (getElem?_image h _)]
        rfl, ?_⟩
      simp [rowLin_queryVal, VerifierQuery.new, hs', rowLin_nameVal, rowLin_slotPoint, hc]
    · -- (3) all blocks in the order of the key's list
      refine ⟨_, rfl, _, rfl, ?_⟩
      have e3 := zip_range_filter vk.cs.fixedQueries.toList
        (fun e : Column × Rotation => !vk.cs.hasSimpleSelectorCol e.1.index) fun e =>
          rowLin_nameVal vk F rd (some (.fixed e.1.index), e.2)
      rw [Array.length_toList] at e3
      have e4 : Pp.permColumns = vk.permutation.commitments.size := by
        show vk.cs.permutation.columns.size = vk.permutation.commitments.size
        exact hsig.symm
      have hs := rowLin_queryShape_split vk F hF hbf
      rw [hs, List.dropLast_concat]
      simp only [List.map_append, List.flatten_cons, List.flatten_nil, List.append_nil, hone,
        h1, e3, rowLin_sigma_values vk F rd rd.x e4, List.map_map]
      rfl


/-- A query whose commitment has a slot is a one-piece commitment with that slot, and the group
    value `rowLin_queryVal` reads is the point it carries. -/
theorem rowLin_queryVal_of_slot (q : VerifierQuery (Fr p) G₁) (slot : CommitSlot)
    (hs : slotOf q.commitment = some slot) :
    ∃ c, q.commitment = .onePiece slot c ∧
      rowLin_queryVal q = (q.eval, some c) ∧ Abs.comValue q.commitment = c := by
  cases hc : q.commitment with
  | onePiece s c =>
      simp only [slotOf, hc, Option.some.injEq] at hs
      cases hs
      refine ⟨c, rfl, ?_, ?_⟩
      · simp [rowLin_queryVal, hc]
      · simp [Abs.comValue, hc]
  | linear ps ss ls =>
      simp [slotOf, hc] at hs

set_option maxHeartbeats 1600000 in
/-- **M8, the opening claims are the own formula.** On the records made by name and with the
    values of the collected queries: when the opening claims of `linearize` have the
    last claim `(x, linCom, linEval)`, the own `claimsOf` formula on the parsed proof returns
    exactly the claims of the query vector. -/
theorem rowLin_claimsOf_eq_via (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (cp : ChunkPartials p)
    (hk : KeyShape vk F)
    (rd : Reads (Fr p) G₁) (pr : Abs.Proof (Fr p) G₁)
    (qs : Array (VerifierQuery (Fr p) G₁)) (x : Fr p) (linCom : G₁) (linEval : Fr p) (Gx : G₁)
    (hx : x = rd.x)
    (hcom : pr.coms.take (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.length =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.map (fun s =>
        rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com s)))
    (hlen : rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length)
    (hev : pr.evals = rd.evals)
    (hadv : ∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns)
    (hfix : ∀ e ∈ vk.cs.fixedQueries, vk.cs.hasSimpleSelectorCol e.1.index = false →
      e.1.index < vk.fixedCommitments.size)
    (hlin : linearizeAtVia cp E F vk inst (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) = .ok qs)
    (hlast : (Abs.claimsOf qs).getLast? = some (x, Gx, linEval))
    (hGx : Gx = linCom) :
    Formulas.claimsOf vk F x pr linCom linEval = some (Abs.claimsOf qs) := by
  obtain ⟨b, hbf, hbn⟩ := hk.blinding
  have hF : Schedule.committedColumns F = 1 := by
    unfold Schedule.committedColumns; rw [hk.trace.committed]; rfl
  -- the actual linearization query
  have hlin' := hlin
  unfold linearizeAtVia Midfall.Reference.linearizeVia at hlin'
  obtain ⟨es, hes, hlin'⟩ := bind_ok hlin'
  obtain ⟨lc, hlc, hq⟩ := bind_ok hlin'
  -- the shape split and its front part
  obtain ⟨shape, hshape_eq, hshape_some⟩ : ∃ shape : List QueryShape,
      Schedule.queryShape vk F = shape ++ [(none, Rotation.cur)] ∧
      ∀ s ∈ shape, s.1.isSome := by
    refine ⟨_, rfl, fun s hs => ?_⟩
    simp only [permShape, lookupShape, List.mem_append, List.mem_map, List.mem_flatMap] at hs
    aesop
  have hdrop : (Schedule.queryShape vk F).dropLast = shape := by
    rw [hshape_eq, List.dropLast_concat]
  -- the collected front of the actual list
  obtain ⟨qs', hcollect, front, hqeq, hfront⟩ :=
    rowLin_collect_values E F vk inst hk rd lc hadv hfix
  have hq' : Verifier.collectQueries 1 vk rd.x solCommitted
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).adviceCommitments
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).instanceEvals
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).adviceEvals
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).permutationsEvaluated
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).lookupsEvaluated
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).trashcansEvaluated
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).fixedEvals
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).permutationsCommon lc
        = .ok qs := by
    simpa [algebraOf, hk.trace.committed] using hq
  have hqs' : qs' = qs := Except.ok.inj (hcollect.symm.trans hq')
  rw [hqs'] at hqeq
  have hqslist : qs.toList = front ++ [lc] := by rw [hqeq]
  -- the query shapes are the linearizeVia queries
  have ht := rowLin_traceShape vk F rd
  have ha : AlgebraShape vk (committedColumns F) (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) :=
    rowLin_algebraShape vk F inst rd hk.trace
  have hcc : (if F.committedInstances then (solCommitted : Array (Array G₁))
      else arrayReplicate (solInstances inst).size (#[] : Array G₁)).size = 1 := by
    rw [hk.trace.committed]; rfl
  obtain ⟨hseen_qs, front0, lin0, hqs0, hfront0some⟩ :=
    linearizeVia_queries (chunkPartials := cp) (F := F) ht ha hcc hlin
  have hlast_lc : qs.toList.getLast? = some lc := by
    rw [hqslist, List.getLast?_concat]
  have hlast_lin : qs.toList.getLast? = some lin0 := by
    rw [hqs0, List.getLast?_concat]
  have hlceq : lc = lin0 := Option.some.inj (hlast_lc.symm.trans hlast_lin)
  have hfront_eq : front = front0 := by
    have h1 : front ++ [lc] = front0 ++ [lin0] := by rw [← hqslist, hqs0]
    rw [hlceq] at h1
    have := congrArg List.dropLast h1
    simpa [List.dropLast_concat] using this
  have hfrontsome : ∀ q ∈ front, (slotOf q.commitment).isSome := by
    intro q hq
    rw [hfront_eq] at hq
    exact hfront0some q hq
  rw [hdrop] at hfront
  have hseen_front : front.map seen = shape.map (shapeAt vk rd.x) := by
    have h1 := hseen_qs
    rw [hqslist, hshape_eq, List.map_append, List.map_append] at h1
    exact List.append_inj_left' h1 (by simp)
  -- pointwise, the own formula gives the claims of the front
  let claim : VerifierQuery (Fr p) G₁ → Fr p × G₁ × Fr p :=
    fun q => (q.point, Abs.comValue q.commitment, q.eval)
  let Fform : QueryShape → Option (Fr p × G₁ × Fr p) := fun s =>
    match s.1 with
    | none =>
        if s.2 == Rotation.cur then some (vk.domain.rotateOmega x s.2, linCom, linEval)
        else none
    | some slot => do
        let com ← Formulas.slotCommitment vk F pr slot
        let ev ← Formulas.slotEval vk F pr.evals slot s.2
        pure (vk.domain.rotateOmega x s.2, com, ev)
  have hmapM : ∀ (sh : List QueryShape) (fr : List (VerifierQuery (Fr p) G₁)),
      (∀ s ∈ sh, s.1.isSome) →
      (∀ s ∈ sh, s ∈ Schedule.queryShape vk F) →
      fr.map rowLin_queryVal = sh.map (rowLin_nameVal vk F rd) →
      fr.map seen = sh.map (shapeAt vk rd.x) →
      sh.mapM Fform = some (fr.map claim) := by
    intro sh
    induction sh with
    | nil =>
        intro fr _ _ hfr _
        cases fr with
        | nil => simp [claim]
        | cons q fr => simp at hfr
    | cons s sh ih =>
        intro fr hsome hsub hfr hseen
        cases fr with
        | nil => simp at hfr
        | cons q fr =>
            simp only [List.map_cons, List.cons.injEq] at hfr hseen
            obtain ⟨hfrh, hfrt⟩ := hfr
            obtain ⟨hseenh, hseent⟩ := hseen
            obtain ⟨slot, rot, rfl⟩ : ∃ slot rot, s = (some slot, rot) := by
              cases hs : s.1 with
              | none => have := hsome s List.mem_cons_self; simp [hs] at this
              | some slot =>
                  refine ⟨slot, s.2, ?_⟩
                  cases s with | mk o r =>
                  simp only at hs
                  cases hs
                  rfl
            simp only [seen, shapeAt, Prod.mk.injEq] at hseenh
            obtain ⟨hqslot, hqpt⟩ := hseenh
            obtain ⟨c, hcommit, hqval, hqcomval⟩ := rowLin_queryVal_of_slot q slot hqslot
            rw [hqval] at hfrh
            simp only [rowLin_nameVal, Prod.mk.injEq, Option.some.injEq] at hfrh
            obtain ⟨hqeval, hqcom⟩ := hfrh
            have hc_eq : c = rowLin_slotPoint vk F rd slot := hqcom
            rw [hc_eq] at hcommit hqval hqcomval
            have hmem_qs : (some slot, rot) ∈ Schedule.queryShape vk F :=
              hsub (some slot, rot) List.mem_cons_self
            have hcom_slot := rowLin_slotCommitment_of_mem_prefix vk F hk rd pr hcom hadv hfix
              slot rot hmem_qs
            have hcom_slot' : Formulas.slotCommitment vk F pr slot =
                some (Abs.comValue q.commitment) := by
              rw [hcom_slot, hqcomval]
            have heval_slot : Formulas.slotEval vk F pr.evals slot rot =
                some (rd.evalNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) slot rot.int) := by
              have h := rowLin_slotEval_of_mem vk F hk rd hlen slot rot hmem_qs
              rw [hev]
              exact h
            have hhead : Fform (some slot, rot) = some (claim q) := by
              simp only [Fform, claim]
              rw [hcom_slot', heval_slot]
              simp only [Option.bind_some, Option.pure_def]
              simp [hqeval, hqpt, hx, Abs.comValue]
            have htail := ih fr (fun t ht => hsome t (List.mem_cons_of_mem _ ht))
              (fun t ht => hsub t (List.mem_cons_of_mem _ ht)) hfrt hseent
            simp only [List.mapM_cons, hhead, htail, Option.bind_some, Option.pure_def]
            rfl
  have hmapM_shape := hmapM shape front hshape_some
    (fun s hs => by rw [hshape_eq]; exact List.mem_append_left _ hs)
    hfront hseen_front
  have hlastq := rowLin_collect_last 1 vk rd.x _ _ _ _ _ _ _ _ _ lc qs hq'
  have hlc_tuple : (lc.point, Abs.comValue lc.commitment, lc.eval) =
      (x, linCom, linEval) := by
    have h := Option.some.inj (hlastq.symm.trans hlast)
    rw [hGx] at h
    exact h
  have hAbs : Abs.claimsOf qs = front.map claim ++ [(x, linCom, linEval)] := by
    unfold Abs.claimsOf
    rw [hqslist, List.map_append, List.map_cons, List.map_nil]
    simp only [claim]
    rw [hlc_tuple]
  have hfinal : Formulas.claimsOf vk F x pr linCom linEval =
      some (front.map claim ++ [(x, linCom, linEval)]) := by
    unfold Formulas.claimsOf
    change List.mapM Fform (Schedule.queryShape vk F) =
      some (front.map claim ++ [(x, linCom, linEval)])
    rw [hshape_eq, List.mapM_append, hmapM_shape]
    simp only [Fform, List.mapM_cons, List.mapM_nil]
    simp only [show (Rotation.cur == Rotation.cur) = true from
      (rowLin_rotation_beq_iff _ _).mpr rfl, ite_true, Schedule.rotateOmega_cur]
    simp
  rw [hfinal, hAbs]

theorem rowLin_claimsOf_eq (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (hk : KeyShape vk F)
    (rd : Reads (Fr p) G₁) (pr : Abs.Proof (Fr p) G₁)
    (qs : Array (VerifierQuery (Fr p) G₁)) (x : Fr p) (linCom : G₁) (linEval : Fr p) (Gx : G₁)
    (hx : x = rd.x)
    (hcom : pr.coms.take (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.length =
      (Midfall.Gen.ProtocolPlan.ofKey vk F).commitments.map (fun s =>
        rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F) (.com s)))
    (hlen : rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length)
    (hev : pr.evals = rd.evals)
    (hadv : ∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns)
    (hfix : ∀ e ∈ vk.cs.fixedQueries, vk.cs.hasSimpleSelectorCol e.1.index = false →
      e.1.index < vk.fixedCommitments.size)
    (hlin : linearizeAt E F vk inst (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) = .ok qs)
    (hlast : (Abs.claimsOf qs).getLast? = some (x, Gx, linEval))
    (hGx : Gx = linCom) :
    Formulas.claimsOf vk F x pr linCom linEval = some (Abs.claimsOf qs) := by
  exact rowLin_claimsOf_eq_via E F vk inst (rustPartials (p := p)) hk rd pr qs x linCom
    linEval Gx hx hcom hlen hev hadv hfix (by simpa [Midfall.Proofs.ZeroSafe.linearizeAtVia_rust] using hlin) hlast hGx


set_option maxHeartbeats 1200000 in
/-- **The value of a slotted query is its slot's named point.** On the records made by name and
    a successful `linearize`, every query whose commitment has a slot denotes the named point of
    that slot, independently of the query. -/
theorem rowLin_refVal_of_slot_via (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (cp : ChunkPartials p)
    (hk : KeyShape vk F)
    (rd : Reads (Fr p) G₁) (qs : Array (VerifierQuery (Fr p) G₁))
    (hadv : ∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns)
    (hfix : ∀ e ∈ vk.cs.fixedQueries, vk.cs.hasSimpleSelectorCol e.1.index = false →
      e.1.index < vk.fixedCommitments.size)
    (hlin : linearizeAtVia cp E F vk inst (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) = .ok qs) :
    ∀ q ∈ qs.toList, ∀ slot, slotOf q.commitment = some slot →
      Midfall.Security.Opening.refVal q.commitment = rowLin_slotPoint vk F rd slot := by
  obtain ⟨b, hbf, hbn⟩ := hk.blinding
  have hF : Schedule.committedColumns F = 1 := by
    unfold Schedule.committedColumns; rw [hk.trace.committed]; rfl
  have hlin' := hlin
  unfold linearizeAtVia Midfall.Reference.linearizeVia at hlin'
  obtain ⟨es, hes, hlin'⟩ := bind_ok hlin'
  obtain ⟨lc, hlc, hq⟩ := bind_ok hlin'
  obtain ⟨shape, hshape_eq, hshape_some⟩ : ∃ shape : List QueryShape,
      Schedule.queryShape vk F = shape ++ [(none, Rotation.cur)] ∧
      ∀ s ∈ shape, s.1.isSome := by
    refine ⟨_, rfl, fun s hs => ?_⟩
    simp only [permShape, lookupShape, List.mem_append, List.mem_map, List.mem_flatMap] at hs
    aesop
  have hdrop : (Schedule.queryShape vk F).dropLast = shape := by
    rw [hshape_eq, List.dropLast_concat]
  obtain ⟨qs', hcollect, front, hqeq, hfront⟩ :=
    rowLin_collect_values E F vk inst hk rd lc hadv hfix
  have hq' : Verifier.collectQueries 1 vk rd.x solCommitted
      (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).adviceCommitments
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).instanceEvals
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).adviceEvals
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).permutationsEvaluated
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).lookupsEvaluated
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).trashcansEvaluated
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).fixedEvals
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd).permutationsCommon lc
        = .ok qs := by
    simpa [algebraOf, hk.trace.committed] using hq
  have hqs' : qs' = qs := Except.ok.inj (hcollect.symm.trans hq')
  rw [hqs'] at hqeq
  have hqslist : qs.toList = front ++ [lc] := by rw [hqeq]
  rw [hdrop] at hfront
  -- the seen and point map of `front` follows the shape
  have ht := rowLin_traceShape vk F rd
  have ha : AlgebraShape vk (committedColumns F)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) :=
    rowLin_algebraShape vk F inst rd hk.trace
  have hcc : (if F.committedInstances then (solCommitted : Array (Array G₁))
      else arrayReplicate (solInstances inst).size (#[] : Array G₁)).size = 1 := by
    rw [hk.trace.committed]; rfl
  obtain ⟨hseen_qs, front0, lin0, hqs0, hfront0some⟩ :=
    linearizeVia_queries (chunkPartials := cp) (F := F) ht ha hcc hlin
  have hlast_lc : qs.toList.getLast? = some lc := by
    rw [hqslist, List.getLast?_concat]
  have hlast_lin : qs.toList.getLast? = some lin0 := by
    rw [hqs0, List.getLast?_concat]
  have hlceq : lc = lin0 := Option.some.inj (hlast_lc.symm.trans hlast_lin)
  have hfront_eq : front = front0 := by
    have h1 : front ++ [lc] = front0 ++ [lin0] := by rw [← hqslist, hqs0]
    rw [hlceq] at h1
    have := congrArg List.dropLast h1
    simpa [List.dropLast_concat] using this
  have hseen_front : front.map seen = shape.map (shapeAt vk rd.x) := by
    have h1 := hseen_qs
    rw [hqslist, hshape_eq, List.map_append, List.map_append] at h1
    exact List.append_inj_left' h1 (by simp)
  have hlen_front : front.length = shape.length := by
    simpa using congrArg List.length hfront
  intro q hq slot hslot
  rw [hqslist] at hq
  rcases List.mem_append.mp hq with hq | hq
  · obtain ⟨k, hklt, rfl⟩ := List.getElem_of_mem hq
    have hkshape : k < shape.length := by omega
    have hval_k : rowLin_queryVal (front[k]'hklt) = rowLin_nameVal vk F rd (shape[k]'hkshape) := by
      have h := congrArg (fun l => l[k]?) hfront
      rw [List.getElem?_eq_getElem (by simp [hklt]),
        List.getElem?_eq_getElem (by simp [hkshape])] at h
      simpa only [List.getElem_map, Option.some.injEq] using h
    have hseen_k : seen (front[k]'hklt) = shapeAt vk rd.x (shape[k]'hkshape) := by
      have h := congrArg (fun l => l[k]?) hseen_front
      rw [List.getElem?_eq_getElem (by simp [hklt]),
        List.getElem?_eq_getElem (by simp [hkshape])] at h
      simpa only [List.getElem_map, Option.some.injEq] using h
    simp only [seen, shapeAt, Prod.mk.injEq] at hseen_k
    have hslot_front : slotOf (front[k]'hklt).commitment = some slot := hslot
    have hslot_k : (shape[k]'hkshape).1 = some slot := by
      rw [← hseen_k.1]; exact hslot
    have hval_k' := hval_k
    simp only [rowLin_nameVal, hslot_k] at hval_k'
    obtain ⟨c, hcommit, hqval, -⟩ := rowLin_queryVal_of_slot (front[k]'hklt) slot hslot_front
    rw [hqval] at hval_k'
    have hc : c = rowLin_slotPoint vk F rd slot := by
      have := congrArg Prod.snd hval_k'
      simpa using Option.some.inj this
    rw [← hc]
    rw [hcommit]
    rfl
  · have hq_lc : q = lc := List.mem_singleton.mp hq
    have hseen_lc := congrArg (fun l => l.getLast?) hseen_qs
    have hlc_slot : slotOf lc.commitment = none := by
      have h1 : (qs.toList.map seen).getLast? = some (seen lc) := by
        rw [hqslist, List.map_append, List.map_cons, List.map_nil, List.getLast?_concat]
      have h2 : ((Schedule.queryShape vk F).map (shapeAt vk rd.x)).getLast? =
          some (shapeAt vk rd.x (none, Rotation.cur)) := by
        rw [hshape_eq, List.map_append, List.map_cons, List.map_nil, List.getLast?_concat]
      have := h1.symm.trans (hseen_lc.trans h2)
      have hlast : seen lc = (none, rd.x) := by
        simpa [shapeAt, Schedule.rotateOmega_cur] using Option.some.inj this
      simpa [seen] using congrArg Prod.fst hlast
    rw [hq_lc] at hslot
    rw [hlc_slot] at hslot
    cases hslot

theorem rowLin_refVal_of_slot (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (hk : KeyShape vk F)
    (rd : Reads (Fr p) G₁) (qs : Array (VerifierQuery (Fr p) G₁))
    (hadv : ∀ e ∈ vk.cs.adviceQueries, e.1.index < vk.cs.numAdviceColumns)
    (hfix : ∀ e ∈ vk.cs.fixedQueries, vk.cs.hasSimpleSelectorCol e.1.index = false →
      e.1.index < vk.fixedCommitments.size)
    (hlin : linearizeAt E F vk inst (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) = .ok qs) :
    ∀ q ∈ qs.toList, ∀ slot, slotOf q.commitment = some slot →
      Midfall.Security.Opening.refVal q.commitment = rowLin_slotPoint vk F rd slot := by
  exact rowLin_refVal_of_slot_via E F vk inst (rustPartials (p := p)) hk rd qs hadv hfix
    (by simpa [Midfall.Proofs.ZeroSafe.linearizeAtVia_rust] using hlin)


end Midfall.Security.Abstract
