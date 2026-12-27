import MidfallSecurity.Opening.Rounds
import Midfall.Reference.Exec.Kzg.MultiOpen

/-!
# Opening.Guard: from the executable `multiPrepare` to the grouped formulas, and the layer's theorem

* What this file is: the link between the three phases of the Reference's multi-open
  (`phaseA`, `phaseB`, `phaseC`, `Reference/Exec/Kzg/MultiOpen.lean:297-379`) and the
  polynomial formulas of `Opening/Rounds` (R/05 §3.5, code lemmas 1-5), then `opening_sound`:
  for a grouping `Γ` that describes the run (`DescribesRun`), the pairing check under `SrsOf`
  gives true claims for every query, or a bad challenge of `Γ`, or the run's residual is a
  non-zero polynomial of degree at most `N` with `τ` as a root.
* Where it sits: imports `Opening/Rounds` and the Reference's `MultiOpen`; consumed by layer F.
* Status (2026-12-27, wave 1b): proposal C3 applied. `opening_sound` and
  `opening_sound_of_guard` take `Γ` as a parameter with the hypothesis `DescribesRun`, read `u`
  from the run (`runU`), and name the run's residual in the root disjunct; both are proved
  (through `opening_sound_core`) with no `sorry`. `phases_spec` is still `sorry` and keeps its
  statement; it is no longer used by them, because its `∃ Γ u` cannot name the run's grouping.
  What links them is a strengthened `phases_spec` concluding `DescribesRun` for the grouping
  the run builds, which needs the hypothesis of proposal C10 (`LabelsCover`, below and chapter
  E §7.3).
* What it does not do: the dummy-query pass (`dummyQueries = false`, SPEC S12); bytes (layer A).
-/

set_option autoImplicit false

namespace Midfall.Security.Opening

open Polynomial Midfall Midfall.Halo2

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- The group element a commitment reference denotes (a `Linear` one is its MSM). -/
def comValue : CommitmentReference (Fr p) G₁ → G₁
  | .onePiece _ com => com
  | .linear points scalars _ => msmSpecific scalars points

/-- **Explained queries**: one polynomial of degree `< N` per query whose commitment it gives, and
    the same polynomial for queries the verifier groups together (`kzgCommitBeq`). Equal group
    elements in different slots may carry different polynomials (R/05 §5.2). -/
structure ExplainedQueries (τ : Fr p) (N : ℕ) (queries : Array (VerifierQuery (Fr p) G₁))
    (polys : Fin queries.size → (Fr p)[X]) : Prop where
  deg : ∀ k, (polys k).natDegree < N
  eq : ∀ k, comValue queries[k].commitment = commit (P := P) τ (polys k)
  slotwise : ∀ k k', kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ)
      queries[k].commitment queries[k'].commitment = true → polys k = polys k'

/-- `Γ` **covers** the queries: each query is a claim of `Γ`, with its polynomial and value. -/
def Covers (Γ : Grouped p) (queries : Array (VerifierQuery (Fr p) G₁))
    (polys : Fin queries.size → (Fr p)[X]) : Prop :=
  ∀ k, ∃ i j, queries[k].point ∈ Γ.pts i ∧ Γ.poly i j = polys k ∧
    Γ.val i j queries[k].point = queries[k].eval

/-- **What the three phases compute** (R/05 §3.5, code lemmas 1-5). In words: on a run without
    fault, the grouping is a `Grouped` that covers the queries, has one `u_i` per set, `x3` is not
    an evaluation point, the left side is `π`, and the right side is the commitment of
    `Fin + x3·w − v`. Hypotheses: explained queries, `f_com` and `π` explained by `fp`, `wp`.
    Proof: `constructIntermediateSets` correctness (`Stages/OpeningRef/Found.lean:131`), `buildQ_ok`
    (`Stages/OpeningRef/BuildQ.lean:339`), `fEval_eq`/`interp_eval`, `finalCom_ok`/`vCalc_ok`
    (`Stages/OpeningMsm.lean`), `msmSpecific_eq_prod`, `commit_add`, `commit_C_mul`.

    Proposal C10 (for the owner; the statement here is unchanged): the strengthened form, with
    the grouping the run builds (a function of the queries and `polys` only) in place of `∃ Γ`
    and `runU b Γ.m` in place of `∃ u`, needs the hypothesis
    `∀ k, LabelsCover queries[k].commitment`, where
    `LabelsCover : CommitmentReference (Fr p) G₁ → Prop` is `pts.size ≤ labels.size` on
    `.linear pts _ labels` and `True` otherwise: `buildQ` zips the terms of a `Linear` commitment
    with its labels (`MultiOpen.lean:160-166`) and drops the terms beyond the labels, so without
    it `qComs[i]` is not `Σ_j c1_j · comValue`. Chapter E §7.3. -/
theorem phases_spec (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (F : Features)
    (queries : Array (VerifierQuery (Fr p) G₁)) (t t₁ t₂ t₃ : Transcript)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (ha : (phaseA (G₂ := G₂) (Gₜ := Gₜ) g1 fc F false queries).run t = .ok (a, t₁))
    (hb : (phaseB g1 fc F a).run t₁ = .ok (b, t₂))
    (hc : (phaseC (G₂ := G₂) (Gₜ := Gₜ) g1 fc F a b).run t₂ = .ok (c, t₃))
    (τ : Fr p) (N : ℕ) (polys : Fin queries.size → (Fr p)[X])
    (hQ : ExplainedQueries (G₂ := G₂) (Gₜ := Gₜ) τ N queries polys)
    (fp wp : (Fr p)[X]) (hf : b.fCom = commit (P := P) τ fp) (hw : c.pi = commit (P := P) τ wp) :
    ∃ (Γ : Grouped p) (u : Fin Γ.m → Fr p),
      Covers Γ queries polys ∧ (∀ i j, (Γ.poly i j).natDegree < N) ∧
      b.x3 = x3Of F fc b.x3raw ∧ b.x3 ∉ Γ.allPts ∧
      c.dual.left.eval = commit (P := P) τ wp ∧
      c.dual.right.eval = commit (P := P) τ
        (Γ.fin (weight F fc a.x1) (weight F fc c.x4) fp + C b.x3 * wp -
          C (Γ.v (weight F fc a.x1) (weight F fc c.x4) a.x2 b.x3 u)) := by
  sorry

/-- **Degree of the right side**: `Fin + x3·w − v` has degree at most `N` when every polynomial of
    the grouping, `f` and `w` have degree `< N`. -/
theorem natDegree_right_le (Γ : Grouped p) (w1 w4 : ℕ → Fr p) (x3 v : Fr p) (fp wp : (Fr p)[X])
    (N : ℕ) (hP : ∀ i j, (Γ.poly i j).natDegree < N) (hfd : fp.natDegree < N)
    (hwd : wp.natDegree < N) : (Γ.fin w1 w4 fp + C x3 * wp - C v).natDegree ≤ N := by
  -- Each summand is a scalar multiple of a polynomial of degree `< N`; the constant has degree 0.
  have hq : ∀ i, (Γ.q w1 i).natDegree ≤ N := fun i =>
    natDegree_sum_le_of_forall_le _ _ fun j _ => (natDegree_C_mul_le _ _).trans (hP i j).le
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · unfold Grouped.fin
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · exact natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_C_mul_le _ _).trans (hq i)
    · exact (natDegree_C_mul_le _ _).trans hfd.le
  · exact (natDegree_C_mul_le _ _).trans hwd.le
  · rw [natDegree_C]
    exact Nat.zero_le _

/-- The values `u_i = q_i(x3)` the run reads before `x4` (`MultiOpen.lean:461-467`), as a vector of
    length `m`: entry `i` of `b.qEvalsOnX3`, `0` out of range. -/
def runU (b : MultiPrepare.PhaseB (Fr p) G₁) (m : ℕ) : Fin m → Fr p :=
  fun i => b.qEvalsOnX3.getD i 0

/-- **`Γ` describes the run** (proposal C3): `Γ` covers the queries with polynomials of degree
    `< N`, `x3` is the cut of the raw `x3` and is not an evaluation point of `Γ`, and the two sides
    of the run's final pairing input are the commitments of `wp` and of `Fin + x3·wp − v`, where
    `v` is computed from `Γ` and the values `runU b Γ.m` the run read. This is the conclusion of
    `phases_spec` for a given `Γ` and the run's own `u`. For the grouping the run builds (a
    function of the queries and their polynomials only, so fixed before `x1`) it is what
    `phases_spec` must prove once strengthened (chapter E §5, §7; proposal C10 adds the
    hypothesis it needs). -/
def DescribesRun (fc : FieldConsts (Fr p)) (F : Features)
    (queries : Array (VerifierQuery (Fr p) G₁))
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ) (τ : Fr p) (N : ℕ)
    (polys : Fin queries.size → (Fr p)[X]) (fp wp : (Fr p)[X]) (Γ : Grouped p) : Prop :=
  Covers Γ queries polys ∧ (∀ i j, (Γ.poly i j).natDegree < N) ∧
    b.x3 = x3Of F fc b.x3raw ∧ b.x3 ∉ Γ.allPts ∧
    c.dual.left.eval = commit (P := P) τ wp ∧
    c.dual.right.eval = commit (P := P) τ
      (Γ.fin (weight F fc a.x1) (weight F fc c.x4) fp + C b.x3 * wp -
        C (Γ.v (weight F fc a.x1) (weight F fc c.x4) a.x2 b.x3 (runU b Γ.m)))

/-- **The deterministic chain of the layer, from the guard predicate.**

    * In words: if `Γ` describes the run (`DescribesRun`) and the guard holds at `τ`, then every
      queried value is true, or `x1`, `x2`, `x3raw` or `x4` is in the bad set of `Γ` (with the
      run's `u`), or the run's residual `A = Fin − v − (X − x3)·wp` is a non-zero polynomial of
      degree `≤ N` with `A(τ) = 0`. The common proof of `opening_sound` and
      `opening_sound_of_guard`.
    * Hypotheses: `hg` (the guard); `hfd`, `hwd` (degrees of the explaining polynomials of `f_com`
      and `π`); `hΓ`.
    * Does not say: that a `Γ` describing the run exists (that is `phases_spec`, strengthened);
      any probability.
    * Proof: `residual_dichotomy` with `Lp = wp`, `Rp = Fin + x3·wp − v`; `X·wp − Rp = −A`;
      `opening_core`; `Covers` turns `Γ.ClaimsTrue` into the first disjunct. -/
theorem opening_sound_core (fc : FieldConsts (Fr p)) (F : Features)
    (queries : Array (VerifierQuery (Fr p) G₁))
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (τ : Fr p) (hg : GuardHolds τ c.dual)
    (N : ℕ) (polys : Fin queries.size → (Fr p)[X])
    (fp wp : (Fr p)[X]) (hfd : fp.natDegree < N) (hwd : wp.natDegree < N)
    (Γ : Grouped p) (hΓ : DescribesRun (P := P) fc F queries a b c τ N polys fp wp Γ) :
    (∀ k, (polys k).eval queries[k].point = queries[k].eval) ∨
      a.x1 ∈ Γ.bad1 F fc ∨ a.x2 ∈ Γ.bad2 (weight F fc a.x1) ∨
      b.x3raw ∈ Γ.bad3 F fc (weight F fc a.x1) a.x2 fp ∨
      c.x4 ∈ Γ.bad4 F fc (weight F fc a.x1) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m) fp ∨
      (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp ≠ 0 ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).natDegree ≤ N ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).eval τ = 0) := by
  -- Unpack `hΓ`, then the dichotomy at `τ`, then the rounds read backwards.
  obtain ⟨hcov, hdeg, hx3, hT, hL, hR⟩ := hΓ
  rw [hx3] at hT hR
  set u := runU b Γ.m
  set w1 := weight F fc a.x1
  set w4 := weight F fc c.x4
  set x3 := x3Of F fc b.x3raw
  set Rp := Γ.fin w1 w4 fp + C x3 * wp - C (Γ.v w1 w4 a.x2 x3 u)
  have hRd : Rp.natDegree ≤ N := natDegree_right_le Γ w1 w4 x3 _ fp wp N hdeg hfd hwd
  have hdich := residual_dichotomy τ N c.dual wp Rp hL hR hwd hRd hg
  -- `X·wp − Rp` is minus the residual of `Opening/Rounds`.
  have hneg : X * wp - Rp = -(Γ.residual w1 w4 a.x2 x3 u fp wp) := by
    simp only [Rp, Grouped.residual]
    ring
  have hres : Γ.residual w1 w4 a.x2 x3 u fp wp = -(X * wp - Rp) := by
    rw [hneg, neg_neg]
  have hτ : (Γ.residual w1 w4 a.x2 x3 u fp wp).eval τ = 0 := by
    rcases hdich with h0 | ⟨_, h0, _⟩
    · rw [hres, h0, neg_zero, eval_zero]
    · rw [hres, eval_neg, h0, neg_zero]
  rcases opening_core Γ F fc τ a.x1 a.x2 b.x3raw c.x4 u fp wp hT hτ with
    hcl | h1 | h2 | h3 | h4 | hA
  · -- True claims of `Γ` are true queries, through `Covers`.
    left
    intro k
    obtain ⟨i, j, hz, hpoly, hval⟩ := hcov k
    rw [← hpoly, ← hval]
    exact hcl i j _ hz
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr (Or.inl h2))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h4))))
  · -- A non-zero residual: minus the non-zero root `X·wp − Rp` of the dichotomy.
    refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hA, ?_, hτ⟩))))
    rw [hres, natDegree_neg]
    rcases hdich with h0 | ⟨_, _, hEd⟩
    · rw [h0, natDegree_zero]
      exact Nat.zero_le _
    · exact hEd

/-- **Opening soundness, deterministic (layer E's contribution to T3; restated by proposal C3).**

    * In words: let `Γ` describe the run (`DescribesRun`: it covers the queries and the two sides
      of the run's final pairing input are what `Γ`, the run's challenges, the values `u` the run
      read and the explaining polynomials `fp`, `wp` predict). If the final pairing check passes
      with the parameters of `τ`, then every queried value is the evaluation of its polynomial,
      or `x1`, `x2`, `x3raw` or `x4` is in the bad set of `Γ` (built from data fixed before that
      challenge when `Γ` is the run's grouping), or the run's residual
      `A = Fin − v − (X − x3)·wp`, a polynomial built from the explaining polynomials, the
      claimed values and the challenges and not from `τ`, is non-zero, of degree `≤ N`, and
      vanishes at `τ` (layer G's root event; SPEC V13).
    * Hypotheses: `hsrs` (arbitrary `params` make the check meaningless); `hfd`, `hwd` (the
      algebraic model's degree bounds for `f_com` and `π`); `hΓ`. The records `a`, `b`, `c` are
      meant to be those of one run of `phaseA`, `phaseB`, `phaseC`; the theorem holds for any
      records, and `hΓ` is where the run enters.
    * Does not say: that a `Γ` describing the run exists, or that the run's own grouping does
      (that is `phases_spec`, to be strengthened with the hypothesis of proposal C10); any
      probability: the counts are `atMost_bad1` … `atMost_bad4`, the root case is layer G's game.
    * Proof: `check_iff` gives `GuardHolds`; then `opening_sound_core`. -/
theorem opening_sound (fc : FieldConsts (Fr p)) (F : Features)
    (queries : Array (VerifierQuery (Fr p) G₁))
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (params : ParamsVerifierKZG G₁ G₂) (τ : Fr p) (hsrs : SrsOf (P := P) τ params)
    (hcheck : DualMSM.check c.dual params = true)
    (N : ℕ) (polys : Fin queries.size → (Fr p)[X])
    (fp wp : (Fr p)[X]) (hfd : fp.natDegree < N) (hwd : wp.natDegree < N)
    (Γ : Grouped p) (hΓ : DescribesRun (P := P) fc F queries a b c τ N polys fp wp Γ) :
    (∀ k, (polys k).eval queries[k].point = queries[k].eval) ∨
      a.x1 ∈ Γ.bad1 F fc ∨ a.x2 ∈ Γ.bad2 (weight F fc a.x1) ∨
      b.x3raw ∈ Γ.bad3 F fc (weight F fc a.x1) a.x2 fp ∨
      c.x4 ∈ Γ.bad4 F fc (weight F fc a.x1) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m) fp ∨
      (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp ≠ 0 ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).natDegree ≤ N ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).eval τ = 0) := by
  -- Strategy: the pairing check is the guard (`check_iff`); the rest is `opening_sound_core`.
  exact opening_sound_core fc F queries a b c τ ((check_iff τ params hsrs c.dual).1 hcheck) N polys
    fp wp hfd hwd Γ hΓ

/-- The `GuardHolds` form of `opening_sound`, for the accumulator (layer H): the inner guard is
    folded, not paired, so the hypothesis is the predicate, not `DualMSM.check`. Same reading,
    hypotheses and limits as `opening_sound` (restated by proposal C3). Proof:
    `opening_sound_core`. -/
theorem opening_sound_of_guard (fc : FieldConsts (Fr p)) (F : Features)
    (queries : Array (VerifierQuery (Fr p) G₁))
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (τ : Fr p) (hg : GuardHolds τ c.dual)
    (N : ℕ) (polys : Fin queries.size → (Fr p)[X])
    (fp wp : (Fr p)[X]) (hfd : fp.natDegree < N) (hwd : wp.natDegree < N)
    (Γ : Grouped p) (hΓ : DescribesRun (P := P) fc F queries a b c τ N polys fp wp Γ) :
    (∀ k, (polys k).eval queries[k].point = queries[k].eval) ∨
      a.x1 ∈ Γ.bad1 F fc ∨ a.x2 ∈ Γ.bad2 (weight F fc a.x1) ∨
      b.x3raw ∈ Γ.bad3 F fc (weight F fc a.x1) a.x2 fp ∨
      c.x4 ∈ Γ.bad4 F fc (weight F fc a.x1) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m) fp ∨
      (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp ≠ 0 ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).natDegree ≤ N ∧
        (Γ.residual (weight F fc a.x1) (weight F fc c.x4) a.x2 (x3Of F fc b.x3raw) (runU b Γ.m)
          fp wp).eval τ = 0) := by
  -- Strategy: the guard is given; `opening_sound_core`.
  exact opening_sound_core fc F queries a b c τ hg N polys fp wp hfd hwd Γ hΓ

end Midfall.Security.Opening
