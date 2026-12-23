import Midfall.Proofs.Algebra.Stages.Opening
import Midfall.Proofs.Quotient.Correct

/-!
# Midfall.Proofs.Algebra.Stages.QuotientV.Linear: the query of the linearized polynomial

## Purpose
From the list of identities the Reference verifier builds one opening query, the linear combination
of the quotient's limbs and of the simple selectors' commitments
(`plonk/linearization/verifier.rs:45-104`). The contract has the same combination with one scalar
for each selector column (`linComT`). This file proves that the Reference's query exists, and what
its evaluation and the group value of its commitment are. Layer: algebra (SPEC §10), part 2, group
V5 of docs/STAGES.md.

## Main definitions
* `groupStep`: one round of the Reference's loop over the groups of identities, word for word.

## Main statements
* `prod_groups`, and `sum_groups` (`Midfall/Proofs/Quotient/Direct/Recognize.lean`): a product
  (sum) over groups with different keys is one over all keys.
* `batched_columns`: the batch of a column is that of its bucket.
* `group_terms`: what the loop over all groups adds to the three lists of the query.
* `linCom_terms`: the query itself, for every prime field.
* `linCom_ok`: **the Reference's linearization is the batches of the identities.**

## Proof strategy
The Reference's grouping is `refGroups`, and `grouped_spec` says that each group is the batch of its
column. So the loop gives one term for each column that some identity has as target. The contract
has a term for every column. The difference is the columns without an identity: their batch is 0
(`batched_none`), and `gsmul 0` is the neutral element. `prod_groups` moves from the one product to
the other. `batched_key` moves from columns to the buckets' numbers; it needs that the columns are
different.

The work is done for a general prime `q` (`linCom_terms`), because at `r` Lean finds the field
structure in two ways and word-for-word copies of the Reference's code are then not equal by `rfl`.

## Assumptions
None.

## Not covered
The order and the labels of the terms, which no later value depends on. That the columns are those
of the key's simple selectors: `shapes_ok` (`QuotientV/Shapes.lean`).

## References
Rust: `proofs/src/plonk/linearization/verifier.rs:45-104`. Reference:
`Midfall/Reference/Exec/Linearization.lean`. `Midfall/Proofs/Quotient/Fold.lean` (`refGroups`).
-/

set_option autoImplicit false

namespace Midfall.Proofs.Algebra.Stages
open Midfall Midfall.Halo2 Midfall.Assumptions Midfall.Spec Midfall.Reference
open Midfall.Gen.Quotient (Target)
open Midfall.Proofs.Quotient

/-! ### Groups and keys -/

/-- **A product over the groups is a product over all keys.**

    In words: let `g` be a list of groups (a key with a value) with different keys, where the value
    of key `k` is `f k` (`hf`). Let `L` be a list of different keys with all keys of `g`. If the
    factor `φ k (f k)` is 1 for every key of `L` without a group (`h1`), then the product of the
    factors over `g` is the product over `L`. The order of the keys does not matter: the monoid is
    commutative. Used by `linCom_terms` with the columns of the selectors as keys. -/
@[to_additive /-- **A sum over the groups is a sum over all keys**: `prod_groups`, written
    additively. A key without a group has the summand 0. Used by `linCom_terms` for the
    evaluation of the query, where only the group without a column counts. -/]
theorem prod_groups {M K V : Type} [CommMonoid M] [DecidableEq K] {g : List (K × V)}
    (hg : (g.map Prod.fst).Nodup) {f : K → V} (hf : ∀ t ∈ g, t.2 = f t.1) {L : List K}
    (hL : L.Nodup) (hs : ∀ t ∈ g, t.1 ∈ L) (φ : K → V → M)
    (h1 : ∀ k ∈ L, (∀ t ∈ g, t.1 ≠ k) → φ k (f k) = 1) :
    (g.map fun t => φ t.1 t.2).prod = (L.map fun k => φ k (f k)).prod := by
  have e : (g.map fun t => φ t.1 t.2) = (g.map Prod.fst).map fun k => φ k (f k) := by
    rw [List.map_map]
    exact List.map_congr_left fun t ht => by simp [hf t ht]
  rw [e, ← List.prod_toFinset _ hg, ← List.prod_toFinset _ hL]
  refine Finset.prod_subset (fun k hk => ?_) fun k hk hn => h1 k (List.mem_toFinset.1 hk) ?_
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hk)
    exact List.mem_toFinset.2 (hs t ht)
  · exact fun t ht h => hn (List.mem_toFinset.2 (List.mem_map.2 ⟨t, ht, h⟩))

section
variable {q : ℕ} [Fact (Nat.Prime q)]

/-- **A key without an identity has the batch 0**: the weighted sum over no identities. This is why
    the Reference may leave out the term of such a selector. Used by `linCom_terms`. -/
theorem batched_none {K : Type} [DecidableEq K] (y : Fr q) (k : K) :
    ∀ {l : List (K × Fr q)}, (∀ t ∈ l, t.1 ≠ k) → batched y k l = 0
  | [], _ => rfl
  | t :: l, h => by
      obtain ⟨h1, h2⟩ := List.forall_mem_cons.1 h
      simp [batched, h1, batched_none y k h2]

omit [Fact (Nat.Prime q)] in
/-- **A column's batch is its bucket's.**

    In words: let the columns `cols` be different (`hn`), and let the target of every identity be
    the main fold or a bucket with a column (`ht`). Give each identity the column of its bucket as
    key (`none` for the main fold), as the Reference does. Then the batch of the key `none` is that
    of the main fold, and the batch of column number `j` is that of bucket `j`. If two buckets had
    one column, the Reference would add them together. Used by `linCom_terms`. -/
theorem batched_columns (y : Fr q) {cols : List Nat} (hn : cols.Nodup)
    {ids : List (Target × Fr q)} (ht : ∀ i ∈ ids, ∀ s, i.1 = .sel s → s < cols.length) :
    batched y none (ids.map fun i => (i.1.key cols, i.2)) = batched y .main ids ∧
      ∀ j (hj : j < cols.length),
        batched y (some cols[j]) (ids.map fun i => (i.1.key cols, i.2)) =
          batched y (.sel j) ids := by
  constructor
  · exact batched_key y (Target.key cols) .main fun i hi h => by
      cases e : i.1 with
      | main => rfl
      | sel k => simp [e, Target.key, ht i hi k e] at h
  · intro j hj
    have := batched_key y (Target.key cols) (.sel j) (l := ids) fun i hi h => by
      cases e : i.1 with
      | main => simp [e, Target.key, hj] at h
      | sel k =>
        have hk := ht i hi k e
        simp only [e, Target.key, List.getElem?_eq_getElem hj, List.getElem?_eq_getElem hk,
          Option.some.injEq] at h
        rw [(List.Nodup.getElem_inj_iff hn).1 h]
    rw [← this]
    simp [Target.key, hj]

/-! ### The Reference's loops -/

/-- **The scalars of the limbs**, as the Reference computes them
    (`linearization/verifier.rs:63-70`): starting with `c`, each scalar is `s` times the one before,
    so limb `j` has the scalar `c · s^j`. In the Reference `c` is `1 - x^n` and `s` the splitting
    factor `x^(n-1)`. `l` is the list so far. Used by `linCom_terms`. -/
theorem limb_scalars (s : Fr q) : ∀ (n : Nat) (l : List (Fr q)) (c : Fr q),
    (List.range n).foldl (fun (acc : List (Fr q) × Fr q) _ => (acc.1 ++ [acc.2], acc.2 * s))
        (l, c) =
      (l ++ (List.range n).map fun j => c * s ^ j, c * s ^ n)
  | 0, l, c => by simp
  | n + 1, l, c => by
      rw [List.range_succ, List.foldl_append, limb_scalars s n]
      simp [pow_succ, mul_assoc]

variable {G : Type} [Group G] [PrimeOrderWith G q] [Module (ZMod q) (Additive G)]

/-- **One group in the Reference** (`linearization/verifier.rs:80-94`), word for word from
    `computeLinearizationCommitment`: a column's group is a term, the group without a column goes to
    the evaluation. -/
def groupStep {G : Type} (vk : VerifyingKey (Fr q) G)
    (st : List G × List (Fr q) × List CommitmentLabel × Fr q) (entry : Option Nat × Fr q) :
    Except Fault (List G × List (Fr q) × List CommitmentLabel × Fr q) := do
  match entry with
  | (some colIdx, eval) =>
      match vk.fixedCommitments[colIdx]? with
      | none => .error (Fault.panic "proofs/src/plonk/linearization/verifier.rs:84")
      | some com =>
        .ok (st.1 ++ [com], st.2.1 ++ [eval], st.2.2.1 ++ [CommitmentLabel.fixed colIdx],
             st.2.2.2)
  | (none, eval) => .ok (st.1, st.2.1, st.2.2.1, st.2.2.2 - eval)

/-- **All groups**: when every column has a commitment, the Reference adds as many points as
    scalars and labels, whose combination is the product over the groups, and subtracts the group
    without a column.

    In words: `st` are the points, scalars, labels and the evaluation so far. The loop succeeds;
    it appends `ps`, `ss`, `ls` of one length, and `Σ ss·ps` is the sum over the groups with a
    column `c` of the group's value times the commitment of `c`.

    The hypothesis: every group's column has a commitment; without it the Reference panics at
    `linearization/verifier.rs:84`. Used by `linCom_terms`. -/
theorem group_terms {vk : VerifyingKey (Fr q) G} :
    ∀ (g : List (Option Nat × Fr q)) (st : List G × List (Fr q) × List CommitmentLabel × Fr q),
      (∀ t ∈ g, ∀ c, t.1 = some c → c < vk.fixedCommitments.size) →
      ∃ ps ss ls, g.foldlM (groupStep vk) st = .ok (st.1 ++ ps, st.2.1 ++ ss, st.2.2.1 ++ ls,
          st.2.2.2 - (g.map fun t => t.1.elim t.2 fun _ => 0).sum) ∧
        ss.length = ps.length ∧ ls.length = ps.length ∧
        ((ps.zip ss).map fun e => gsmul e.2 e.1).prod =
          (g.map fun t => t.1.elim 1 fun c => gsmul t.2 (vk.fixedCommitments.getD c 1)).prod
  | [], st, _ => ⟨[], [], [], by simp; rfl, rfl, rfl, rfl⟩
  | (none, v) :: g, st, h => by
      obtain ⟨ps, ss, ls, e, h2, h3, h4⟩ := group_terms g
        (st.1, st.2.1, st.2.2.1, st.2.2.2 - v) (List.forall_mem_cons.1 h).2
      refine ⟨ps, ss, ls, ?_, h2, h3, by simpa using h4⟩
      rw [List.foldlM_cons, groupStep]
      refine e.trans ?_
      simp [sub_sub]
  | (some c, v) :: g, st, h => by
      obtain ⟨hc, h⟩ := List.forall_mem_cons.1 h
      obtain ⟨ps, ss, ls, e, h2, h3, h4⟩ := group_terms g
        (st.1 ++ [vk.fixedCommitments.getD c 1], st.2.1 ++ [v], st.2.2.1 ++ [.fixed c], st.2.2.2) h
      refine ⟨vk.fixedCommitments.getD c 1 :: ps, v :: ss, .fixed c :: ls, ?_, by simp [h2],
        by simp [h3], by simp [h4]⟩
      have h1 := Array.getElem?_eq_getElem (hc c rfl)
      rw [List.foldlM_cons, groupStep, h1]
      simp only [Array.getD_eq_getD_getElem?, h1, Option.getD_some] at e ⊢
      exact e.trans (by simp)

/-- **The linearization's query, over any prime field**: its evaluation, its three lists and the
    value of the combination.

    `linCom_ok` for a general prime `q`, with the three lists named instead of `refValue`, which is
    defined at `r` only. The hypotheses are explained there. The proof: (1) every key of the grouped
    list is `none` or a column of `cols`; (2) sums and products over the groups become ones over all
    columns; (3) the guard and the scalars of the Reference's code; (4) its loop, by
    `group_terms`. -/
theorem linCom_terms {vk : VerifyingKey (Fr q) G} {cols : List Nat} (hn : cols.Nodup)
    (hs : ∀ c ∈ cols, c < vk.fixedCommitments.size) {ids : List (Target × Fr q)}
    (ht : ∀ i ∈ ids, ∀ s, i.1 = .sel s → s < cols.length) (x y xn s : Fr q)
    (limbs : Array G) :
    ∃ (ps : List G) (ss : List (Fr q)) (ls : List CommitmentLabel),
      computeLinearizationCommitment
        (ids.map fun i => (i.1.key cols, i.2)).toArray vk x y xn s limbs = .ok
          { point := x, commitmentLabel := .custom "linearization_poly"
            commitment := .linear ps.toArray ss.toArray ls.toArray, eval := -batched y .main ids } ∧
      ss.length = ps.length ∧ ls.length = ps.length ∧
      ((ps.zip ss).map fun e => gsmul e.2 e.1).prod =
        ((List.range limbs.size).map fun j => gsmul ((1 - xn) * s ^ j) (limbs.getD j 1)).prod *
          (cols.zipIdx.map fun (c, j) =>
            gsmul (batched y (.sel j) ids) (vk.fixedCommitments.getD c 1)).prod := by
  set l := ids.map fun i => (i.1.key cols, i.2) with hl
  -- the keys of the identities are columns with a commitment
  have hkey : ∀ t ∈ l, t.1 ∈ none :: cols.map some := by
    intro t h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    cases e : i.1 with
    | main => simp [Target.key]
    | sel k =>
      have := ht i hi k e
      simp [Target.key, List.getElem?_eq_getElem this]
  have hsize : ∀ k ∈ none :: cols.map some, ∀ c, k = some c → c < vk.fixedCommitments.size := by
    rintro k hk c rfl
    exact hs c (by simpa using hk)
  obtain ⟨g1, g2, g3⟩ := grouped_spec y l
  have hg : ∀ t ∈ refGroups y l, t.1 ∈ none :: cols.map some := fun t h => by
    obtain ⟨u, hu, e⟩ := (g3 t.1).1 ⟨t, h, rfl⟩
    exact e ▸ hkey u hu
  have hgn : ((refGroups y l).map Prod.fst).Nodup := by
    refine List.Pairwise.map _ (fun a b h => ?_) g1
    have hirr : ∀ k, optionNatLt k k = false := fun k => by cases k <;> simp [optionNatLt]
    intro e
    rw [e, hirr] at h
    cases h
  have hKn : (none :: cols.map some).Nodup := by
    simp [List.nodup_cons, hn.map (Option.some_injective _)]
  have h0 : ∀ k ∈ none :: cols.map some, (∀ t ∈ refGroups y l, t.1 ≠ k) → batched y k l = 0 :=
    fun k _ h => batched_none y k fun t ht e => by
      obtain ⟨u, hu, e'⟩ := (g3 k).2 ⟨t, ht, e⟩
      exact h u hu e'
  -- a column's batch is its bucket's: the columns are different
  obtain ⟨hbm, hbs⟩ := batched_columns y hn ht
  simp only [← hl] at hbm hbs
  have hsum := sum_groups hgn (f := fun k => batched y k l) g2 hKn hg
    (fun k v => k.elim v fun _ => (0 : Fr q)) fun k hk h => by cases k <;> simp [h0 _ hk h]
  have hprod := prod_groups hgn (f := fun k => batched y k l) g2 hKn hg
    (fun k v => k.elim (1 : G) fun c => gsmul v (vk.fixedCommitments.getD c 1)) fun k hk h => by
      cases k <;> simp [h0 _ hk h, gsmul_zero]
  simp only [List.map_cons, List.sum_cons, List.prod_cons, List.map_map, Function.comp_def,
    Option.elim_none, Option.elim_some, List.map_const', List.sum_replicate, smul_zero, add_zero,
    one_mul, hbm] at hsum hprod
  -- the Reference's run
  have hguard : l.toArray.toList.any (fun e =>
      match e.1 with | some ci => ci ≥ vk.fixedCommitments.size | none => false) = false := by
    simp only [List.any_eq_false]
    intro t h
    have := hsize t.1 (hkey t (by simpa using h))
    cases e : t.1 with
    | none => simp
    | some c => simpa using this c e
  have hrun : computeLinearizationCommitment l.toArray vk x y xn s limbs = (do
      let t ← (refGroups y l).foldlM (groupStep vk) (limbs.toList,
        (List.range limbs.size).map fun j => (1 - xn) * s ^ j,
        List.replicate limbs.size CommitmentLabel.noLabel, (0 : Fr q))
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
  obtain ⟨ps, ss, ls, e, e2, e3, e4⟩ := group_terms (refGroups y l) (limbs.toList,
        (List.range limbs.size).map fun j => (1 - xn) * s ^ j,
        List.replicate limbs.size CommitmentLabel.noLabel, (0 : Fr q))
    fun t h => hsize t.1 (hg t h)
  refine ⟨limbs.toList ++ ps, (List.range limbs.size).map (fun j => (1 - xn) * s ^ j) ++ ss,
    List.replicate limbs.size CommitmentLabel.noLabel ++ ls, ?_, by simp [e2], by simp [e3], ?_⟩
  · rw [hrun, e]
    change VerifierQuery.newLinear _ _ _ _ _ _ = _
    unfold VerifierQuery.newLinear
    rw [hsum]
    simp [e2, e3]
    rfl
  · rw [List.zip_append (by simp), List.map_append, List.prod_append, e4, hprod]
    congr 1
    · refine congrArg List.prod (List.ext_getElem (by simp) fun j h1 h2 => ?_)
      simp at h2
      simp [h2]
    · refine congrArg List.prod (List.ext_getElem (by simp) fun j h1 h2 => ?_)
      simp at h2
      simp [hbs j h2]

end

/-! ### At the group order `r` -/

section
variable {G₁ : Type} [Group G₁] [PrimeOrderWith G₁ r] [Module (ZMod r) (Additive G₁)]
  {vk : VerifyingKey (Fr r) G₁}

/-- **The Reference's linearization is the batches of the identities.**

    In words: from a list of identities `ids` with targets in range, the Reference builds one query.
    * It does not fail.
    * Its evaluation is minus the batch of the main identities.
    * The group value of its commitment is the combination of the limbs with the scalars
      `(1 - x^n)·s^j`, plus the commitment of each selector column times the batch of its bucket.

    Hypotheses: the columns `cols` are different (`hn`): else two buckets would share a group; each
    of them has a commitment (`hs`); the bucket numbers of the targets are positions in `cols`
    (`ht`). `shapes_ok` gives all three for a planned key.

    The Reference has no term for a selector without an identity; its batch is 0, so the value is
    the same. Not said: the terms and their labels.

    Used by `linearize_cases` (`QuotientV/Linearize.lean`). -/
theorem linCom_ok {cols : List Nat} (hn : cols.Nodup)
    (hs : ∀ c ∈ cols, c < vk.fixedCommitments.size) {ids : List (Target × Fr r)}
    (ht : ∀ i ∈ ids, ∀ s, i.1 = .sel s → s < cols.length) (x y xn s : Fr r)
    (limbs : Array G₁) :
    ∃ q, computeLinearizationCommitment
        (ids.map fun i => (i.1.key cols, i.2)).toArray vk x y xn s limbs = .ok q ∧
      q.eval = -batched y .main ids ∧
      refValue q.commitment = some
        (((List.range limbs.size).map fun j => gsmul ((1 - xn) * s ^ j) (limbs.getD j 1)).prod *
          (cols.zipIdx.map fun (c, j) =>
            gsmul (batched y (.sel j) ids) (vk.fixedCommitments.getD c 1)).prod) := by
  obtain ⟨ps, ss, ls, h1, h2, h3, h4⟩ := linCom_terms hn hs ht x y xn s limbs
  refine ⟨_, h1, rfl, ?_⟩
  unfold refValue
  dsimp only
  rw [ite_eq_left (by simp [h2, h3])]
  exact congrArg some h4
end
end Midfall.Proofs.Algebra.Stages
