import MidfallSecurity.Opening.Rounds
import Midfall.Reference.Exec.Kzg.MultiOpen

/-!
# Opening.Guard: from the executable `multiPrepare` to the grouped formulas, and the layer's theorem

* What this file is: the link between the three phases of the Reference's multi-open
  (`phaseA`, `phaseB`, `phaseC`, `Reference/Exec/Kzg/MultiOpen.lean:297-379`) and the
  polynomial formulas of `Opening/Rounds` (R/05 §3.5, code lemmas 1-5), then `opening_sound`:
  the pairing check under `SrsOf` gives true claims for every query, or a bad challenge, or `τ`
  a root of a non-zero polynomial of degree at most `N`.
* Where it sits: imports `Opening/Rounds` and the Reference's `MultiOpen`; consumed by layer F.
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
    (`Stages/OpeningMsm.lean`), `msmSpecific_eq_prod`, `commit_add`, `commit_C_mul`. -/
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

/-- **Opening soundness, deterministic (layer E's contribution to T3).** In words: if the
    multi-open runs without fault and the final pairing check passes with the parameters of `τ`,
    then every queried value is the evaluation of its polynomial, or `x1`, `x2`, `x3raw` or `x4` is
    in the bad set fixed before it, or `τ` is a root of a non-zero polynomial of degree at most `N`.
    Hypotheses: `hsrs` (arbitrary `params` make the check meaningless); `hQ`, `hf`, `hw` (the
    algebraic model: without degree bounds any value can be explained); `hN` (degrees `< N`).
    Does not say: any probability; the counts are `atMost_bad1` … `atMost_bad4`, the root case is
    layer G's game. Proof: `phases_spec`, `check_iff`, `residual_dichotomy`, `opening_core`,
    `Covers`. -/
theorem opening_sound (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (F : Features)
    (queries : Array (VerifierQuery (Fr p) G₁)) (t t₁ t₂ t₃ : Transcript)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (ha : (phaseA (G₂ := G₂) (Gₜ := Gₜ) g1 fc F false queries).run t = .ok (a, t₁))
    (hb : (phaseB g1 fc F a).run t₁ = .ok (b, t₂))
    (hc : (phaseC (G₂ := G₂) (Gₜ := Gₜ) g1 fc F a b).run t₂ = .ok (c, t₃))
    (params : ParamsVerifierKZG G₁ G₂) (τ : Fr p) (hsrs : SrsOf (P := P) τ params)
    (hcheck : DualMSM.check c.dual params = true)
    (N : ℕ) (hN : 1 ≤ N) (polys : Fin queries.size → (Fr p)[X])
    (hQ : ExplainedQueries (G₂ := G₂) (Gₜ := Gₜ) τ N queries polys)
    (fp wp : (Fr p)[X]) (hfd : fp.natDegree < N) (hwd : wp.natDegree < N)
    (hf : b.fCom = commit (P := P) τ fp) (hw : c.pi = commit (P := P) τ wp) :
    (∀ k, (polys k).eval queries[k].point = queries[k].eval) ∨
      ∃ (Γ : Grouped p) (u : Fin Γ.m → Fr p), Covers Γ queries polys ∧
        (a.x1 ∈ Γ.bad1 F fc ∨ a.x2 ∈ Γ.bad2 (weight F fc a.x1) ∨
          b.x3raw ∈ Γ.bad3 F fc (weight F fc a.x1) a.x2 fp ∨
          c.x4 ∈ Γ.bad4 F fc (weight F fc a.x1) a.x2 (x3Of F fc b.x3raw) u fp ∨
          ∃ E : (Fr p)[X], E ≠ 0 ∧ E.natDegree ≤ N ∧ E.eval τ = 0) := by
  -- Strategy: `phases_spec` gives `Γ, u` and the two sides; `check_iff` gives `GuardHolds`;
  -- `residual_dichotomy` with `Lp = wp`, `Rp = Fin + x3·wp − v` (degree `≤ N`); `X·wp − Rp` is
  -- `−residual`; `opening_core`; `Covers` turns `Γ.ClaimsTrue` into the first disjunct.
  sorry

/-- The `GuardHolds` form of `opening_sound`, for the accumulator (layer H): the inner guard is
    folded, not paired, so the hypothesis is the predicate, not `DualMSM.check`. -/
theorem opening_sound_of_guard (g1 : G1Codec G₁) (fc : FieldConsts (Fr p)) (F : Features)
    (queries : Array (VerifierQuery (Fr p) G₁)) (t t₁ t₂ t₃ : Transcript)
    (a : MultiPrepare.PhaseA (Fr p) G₁) (b : MultiPrepare.PhaseB (Fr p) G₁)
    (c : MultiPrepare.PhaseC (Fr p) G₁ G₂ Gₜ)
    (ha : (phaseA (G₂ := G₂) (Gₜ := Gₜ) g1 fc F false queries).run t = .ok (a, t₁))
    (hb : (phaseB g1 fc F a).run t₁ = .ok (b, t₂))
    (hc : (phaseC (G₂ := G₂) (Gₜ := Gₜ) g1 fc F a b).run t₂ = .ok (c, t₃))
    (τ : Fr p) (hg : GuardHolds τ c.dual)
    (N : ℕ) (hN : 1 ≤ N) (polys : Fin queries.size → (Fr p)[X])
    (hQ : ExplainedQueries (G₂ := G₂) (Gₜ := Gₜ) τ N queries polys)
    (fp wp : (Fr p)[X]) (hfd : fp.natDegree < N) (hwd : wp.natDegree < N)
    (hf : b.fCom = commit (P := P) τ fp) (hw : c.pi = commit (P := P) τ wp) :
    (∀ k, (polys k).eval queries[k].point = queries[k].eval) ∨
      ∃ (Γ : Grouped p) (u : Fin Γ.m → Fr p), Covers Γ queries polys ∧
        (a.x1 ∈ Γ.bad1 F fc ∨ a.x2 ∈ Γ.bad2 (weight F fc a.x1) ∨
          b.x3raw ∈ Γ.bad3 F fc (weight F fc a.x1) a.x2 fp ∨
          c.x4 ∈ Γ.bad4 F fc (weight F fc a.x1) a.x2 (x3Of F fc b.x3raw) u fp ∨
          ∃ E : (Fr p)[X], E ≠ 0 ∧ E.natDegree ≤ N ∧ E.eval τ = 0) := by
  -- Strategy: as `opening_sound`, starting from `hg` instead of `check_iff`.
  sorry

end Midfall.Security.Opening
