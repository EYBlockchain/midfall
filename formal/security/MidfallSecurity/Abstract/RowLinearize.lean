import MidfallSecurity.Abstract.Run
import Midfall.Proofs.Algebra.Schedule.Queries
import Midfall.Proofs.Algebra.Stages.QuotientV.Linear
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
theorem queries_row (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (inst : Array (Fr p)) (hE : EnvOk E F) (hk : KeyShape vk F) (rd : Reads (Fr p) G₁)
    (hpts : rd.pts.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).points.length)
    (hev : rd.evals.length = (Midfall.Gen.ProtocolPlan.ofKey vk F).evals.length)
    (qs : Array (VerifierQuery (Fr p) G₁))
    (h : linearizeAt E F vk inst (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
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
  obtain ⟨h1, -⟩ := linearizeVia_queries (chunkPartials := rustPartials) (F := F) ht ha hc h
  have h2 := congrArg (List.map Prod.snd) h1
  simp only [List.map_map] at h2
  unfold Abs.claimsOf
  rw [List.map_map]
  exact h2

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
  -- Strategy: cut `linearize` into its three binds; the first is `hids`, so its values are
  -- `ids`; the last bind (`collectQueries`) ends its list with the query of the second
  -- (`computeLinearizationCommitment`), which `rowLin_linCom` computes; the own formulas are the
  -- same sums written by position (`rowLin_batched`), with `xn = x^n` and `sf = x^(n−1)`.
  unfold linearizeAt Verifier.linearize at h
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


/-- **Every query of a successful `linearize` covers its terms with labels** (proposal C10):
    for a trace and an algebra read of the key's shapes and one committed-instance row, a
    successful `linearizeAt` returns only queries satisfying `Opening.LabelsCover`. This is
    `labelsCover_linearizeVia` at Rust's partial products (`linearizeVia_rust`), rewritten through
    the definition of `linearizeAt`. -/
theorem linearize_labelsCover (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (tr : VerifierTrace (Fr p) G₁)
    (alg : Verifier.AlgebraRead (Fr p) G₁) (qs : Array (VerifierQuery (Fr p) G₁))
    (ht : TraceShape vk tr) (ha : AlgebraShape vk (committedColumns F) alg)
    (hc : (if F.committedInstances then (solCommitted : Array (Array G₁))
      else arrayReplicate (solInstances inst).size (#[] : Array G₁)).size = 1)
    (h : linearizeAt E F vk inst tr alg = .ok qs) :
    ∀ k : Fin qs.size, Midfall.Security.Opening.LabelsCover qs[k].commitment := by
  have h' : Midfall.Reference.linearizeVia (Midfall.Reference.rustPartials (p := p))
      E.delta vk tr.adviceCommitments
      (if F.committedInstances then (solCommitted : Array (Array G₁))
        else arrayReplicate (solInstances inst).size (#[] : Array G₁))
      tr.y tr.beta tr.gamma tr.theta tr.trashChallenge tr.challenges alg = .ok qs := by
    unfold linearizeAt at h
    rw [show Midfall.Reference.linearizeVia Midfall.Reference.rustPartials (p := p) =
      Verifier.linearize from Midfall.Proofs.ZeroSafe.linearizeVia_rust]
    exact h
  exact Midfall.Security.Opening.labelsCover_linearizeVia ht ha hc h'

end Midfall.Security.Abstract
