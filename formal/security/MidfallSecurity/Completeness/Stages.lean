import MidfallSecurity.Completeness.Defs
import MidfallSecurity.Abstract.Refinement
import Midfall.Proofs.Algebra.Stages.Split

/-!
# Completeness.Stages: T2, one lemma per stage of `prepare`

## What this file is
T2 (`Statements.VerifierComplete`, SECURITY-SPEC §7.2) for the definitions of
`Completeness/Defs.lean`, in the form of proposal C11 (chapter T2 §1): `verifierComplete'`. The
run is cut as the main package cuts it (`prepareMsgs_ok_iff`, `Proofs/Algebra/Stages/Split.lean`):
the first half up to the evaluations (`runUpToAlgebra`), the linearisation (`linearizeAt`), the
multi-open (`openRun`), then the pairing check.

## What it is for
The assembly (`Assembly/Layers.lean`) plugs `Honest`, `honestMsgs`, `IdentitiesHold`,
`NoFailurePoint` into `Layers` once C11 is decided; until then `verifierComplete'` is a
standalone theorem with T2's hypotheses (plus `E F vk inst` for the two predicates and
`inst.size < 2^31`) and T2's conclusion. **It is not `Statements.VerifierComplete`.**

## Main declarations
* S0 `honestMsgs_schedule` [sorry]; S0' `verify_of_verifyMsgs` [proved];
* S1 `verifyMsgs_of_stages` [proved];
* S2 `firstHalf_ok` [sorry]; S3 `linearize_ok` [sorry]; S4a `opening_run` [sorry];
* S4b `opening_algebra` [proved]: honest opening polynomials make `τ·L = R`;
* `verifierComplete'` [proved from the stages].

## How to read it
`QueriesHonest` is the interface between S3 and S4: the queries of the linearisation are the
key's query points at `x`, each with the commitment `[f(τ)]₁` and the true value of the honest
polynomial `f` of its slot.

## What it does not do
Prove the stages left `sorry` (chapter T2 §6 lists them, with their strategy).
-/

set_option autoImplicit false

namespace Midfall.Security.Completeness

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs.Algebra.Stages (openRun prepareMsgs_ok_iff)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

variable {C : Circuit (Fr p)} {N : ℕ}

/-- The challenges of the honest run (layer A's `Abs.challenges` on the honest messages). -/
noncomputable abbrev honestCh (H : Hash) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (h : Honest C N) (τ : Fr p) :
    Challenges (Fr p) :=
  Abstract.Abs.challenges H E F vk inst (honestMsgs (P := P) h τ)

/-- **The interface between S3 and S4**: the queries are at the key's query points around `x`,
    in the key's order, each commitment is `[f(τ)]₁` of the honest polynomial `f` of its slot
    (`slotPoly`, with the linearisation polynomial for the linear commitment), and each value is
    `f` at the query's point. -/
def QueriesHonest (F : Features) (vk : VerifyingKey (Fr p) G₁) (h : Honest C N)
    (inst : Array (Fr p)) (ch : Challenges (Fr p)) (τ : Fr p)
    (qs : Array (VerifierQuery (Fr p) G₁)) : Prop :=
  qs.toList.map (·.point) = (queryShape vk F).map (fun s => vk.domain.rotateOmega ch.x s.2) ∧
  ∀ q ∈ qs.toList,
    Opening.comValue q.commitment =
      commit (P := P) τ (slotPoly C h (linPoly F vk C h inst ch) q.commitment) ∧
    q.eval = (slotPoly C h (linPoly F vk C h inst ch) q.commitment).eval q.point

/-! ### S0: the honest messages have the key's schedule -/

/-- **S0. In words.** Under `KeyOf`, the honest messages have the kinds the key prescribes.
    **Hypotheses.** `KeyOf` (the counts of the key are the circuit's: `cs`, `degree`,
    `CountsAgree`, `PointSetsFixed`), `IdentitiesHold` (limbs: the key's number; evaluations: one
    per read; opening: one `q_i(x3)` per point set). **Does not say** anything about values.
    **Proof sketch.** Part by part: `commitReads` against `comPolys` (`vk.cs = C.cs`,
    `vk.csDegree = circDeg C`, `limbs`); `evalReads` against `evalsAt` (lengths: the committed
    filter, `adviceQueries`, `fixedEvals = openedFixedQueries`, `commitments.size`,
    `Σ_{i<k} (2 + [i+1<k]) = 3k − 1`, `n + 3` per lookup, trash); `openReads` against the
    opening (`honestSets … x` has `pointSetCount` sets: `x ≠ 0` from `x^n ≠ 1` with `n ≥ 1`, and
    the grouping's count does not change when all points are scaled by `x`). -/
theorem honestMsgs_schedule (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (τ : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (h : Honest C N) (ch : Challenges (Fr p))
    (hk : KeyOf (P := P) C F τ N vk) (hI : IdentitiesHold E F vk h ch inst)
    (hN : NoFailurePoint E F vk h ch inst) :
    (honestMsgs (P := P) h τ).map Msg.slot = schedule vk F := by
  -- Strategy: as in the docstring.
  sorry

/-- **S0'. In words.** On messages of the scheduled kinds, acceptance by the message-level
    verifier `verifyMsgs` is acceptance of their wire bytes by `Reference.verify`.
    **Hypotheses.** `EnvOk`, `PointSetsFixed` (from `KeyShape`). **Proof.** The right-to-left
    half of layer A's `verify_iff_scheduled`, with the messages themselves as witness. -/
theorem verify_of_verifyMsgs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (hE : EnvOk E F) (hF : PointSetsFixed vk F)
    (hms : ms.map Msg.slot = schedule vk F)
    (hv : verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok ()) :
    verify (Gₜ := Gₜ) E H F params vk inst (msgsWire E ms) = .ok () :=
  (Abstract.verify_iff_scheduled E H F params vk hE hF inst (msgsWire E ms)).mpr
    ⟨ms, rfl, hms, hv⟩

/-! ### S1: the three steps and the pairing give `verifyMsgs` -/

/-- **S1. In words.** If the first half, the linearisation and the opening succeed on the
    messages, no byte is left, and the two points of the opening satisfy `τ·L = R`, then the
    message-level verifier accepts. **Hypotheses.** `SrsOf` (for the pairing). **Proof.**
    `prepareMsgs_ok_iff` (main package) assembles the run; `pairing_iff` (layer A, M9e) turns
    `τ·L = R` into the pairing check; then `verifyMsgs` unfolds. -/
theorem verifyMsgs_of_stages (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p)
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (hs : SrsOf (G₁ := G₁) τ params)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript)
    (qs : Array (VerifierQuery (Fr p) G₁)) (g : DualMSM (Fr p) G₁ G₂ Gₜ) (t₂ : Transcript)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁))
    (hlin : linearizeAt E F vk inst tr alg = .ok qs)
    (hopen : openRun E F qs t₁ = .ok (g, t₂)) (hempty : t₂.assertEmpty = .ok ())
    (hpair : gsmul τ g.left.eval = g.right.eval) :
    verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () := by
  -- Strategy: (1) the run on messages returns `g`; (2) the check on `g` is `true`; (3) unfold.
  have hp : prepareMsgs (Gₜ := Gₜ) E H F vk inst ms = .ok g :=
    (prepareMsgs_ok_iff E H F vk inst ms g).mpr ⟨tr, alg, t₁, qs, t₂, hrun, hlin, hopen, hempty⟩
  have hc : DualMSM.check g params = true := (Abstract.pairing_iff τ params hs g).mpr hpair
  unfold verifyMsgs
  rw [hp]
  simp only [bind, Except.bind, hc, ↓reduceIte, pure, Except.pure]

/-! ### S2, S3, S4a: the three steps on honest messages -/

/-- **S2. In words.** On scheduled messages the first half of the run (the transcript walk up to
    the evaluations) succeeds. **Hypotheses.** `EnvOk`, `KeyOf` (`KeyShape`: the plan, the
    phases, the chunks), kinds = schedule, `inst.size < 2^31` (D9). **Does not say** what it
    read (`challenge_eq`, layer A, and S3). **Proof sketch.** `parseTrace` and `readAlgebra`
    read one message per scheduled slot; the only failures on proof data are decoding failures,
    excluded by `msgsWire` of decoded values and the codec laws (`schedWire_schedule`,
    `parseTrace_follows'`, `readAlgebra_follows'`); the key-data failures are excluded by
    `TraceKey`. -/
theorem firstHalf_ok (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (τ : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (hE : EnvOk E F) (hk : KeyOf (P := P) C F τ N vk)
    (hms : ms.map Msg.slot = schedule vk F) (hni : inst.size < 2 ^ 31) :
    ∃ tr alg t₁, runUpToAlgebra E H F vk inst (msgsWire E ms) = .ok ((tr, alg), t₁) := by
  -- Strategy: as in the docstring.
  sorry

/-- **S3. In words.** On the honest messages the linearisation succeeds, and its queries are
    the honest claims at the key's points (`QueriesHonest`); the linearisation claim is true by
    the quotient identity at `x`. **Hypotheses.** `EnvOk`, `DeltaOf`, `KeyOf`, `IdentitiesHold`
    (evaluations true at `x`, the quotient identity at `z = x`), `NoFailurePoint` (`x^n ≠ 1`: the
    quotient identity applies at `x`; no zero LogUp denominator: `linearize` does not panic,
    `linearize_panics_iff`), `inst.size < 2^31`. **Proof sketch.** `challenge_eq` (layer A) makes
    the run's challenges `ch`; `linearize_ok`, `linCom_ok` and `linearizeVia_queries` (main
    package) give the queries with the read commitments and evaluations; the commitments read are
    the honest ones (`msgsWire` round-trip), the evaluations are `evalsAt … x`; layer A's
    `identitiesOf` agrees with `partiallyEvaluateIdentities` when no denominator is zero (the
    test of chapter A §8, to be proved); the linearisation value is `Lin(x)` by the quotient
    identity. -/
theorem linearize_ok (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (τ : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (h : Honest C N)
    (hE : EnvOk E F) (hd : DeltaOf E C) (hk : KeyOf (P := P) C F τ N vk)
    (hI : IdentitiesHold E F vk h (honestCh (P := P) H E F vk inst h τ) inst)
    (hN : NoFailurePoint E F vk h (honestCh (P := P) H E F vk inst h τ) inst)
    (hni : inst.size < 2 ^ 31)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E (honestMsgs (P := P) h τ)) =
      .ok ((tr, alg), t₁)) :
    ∃ qs, linearizeAt E F vk inst tr alg = .ok qs ∧
      QueriesHonest (P := P) F vk h inst (honestCh (P := P) H E F vk inst h τ) τ qs := by
  -- Strategy: as in the docstring.
  sorry

/-- **S4a. In words.** On honest queries the multi-open succeeds, reads the rest of the proof
    (`f_com`, the `q_i(x3)`, `π`) and leaves no byte; its two points are `[π(τ)]₁` and
    `[(Fin + x3·π − v)(τ)]₁` for the honest grouping `Γ` (`groupedOf`), the weights of `x1`, `x4`
    and the read `u_i`, and `x3` is no point of `Γ`. **Hypotheses.** As S3, and `QueriesHonest`.
    **Proof sketch.** The grouping succeeds and is `honestSets … x` (the queries have the key's
    slots and points, so `constructIntermediateSets` takes the same path as on the model queries;
    `IdentitiesHold.opening`); `x3Fresh` excludes the panic at `kzg/mod.rs:479`; then layer E's
    `phases_spec` strengthened as in proposal C10 (`DescribesRun` for the run's grouping, with
    `LabelsCover` true here: the only linear commitment is `Lin`, built with one label per term);
    the transcript after `x` holds exactly `openReads` (S0), so `assertEmpty` passes. -/
theorem opening_run (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features) (τ : Fr p)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p)) (h : Honest C N)
    (hE : EnvOk E F) (hk : KeyOf (P := P) C F τ N vk)
    (hI : IdentitiesHold E F vk h (honestCh (P := P) H E F vk inst h τ) inst)
    (hN : NoFailurePoint E F vk h (honestCh (P := P) H E F vk inst h τ) inst)
    (hni : inst.size < 2 ^ 31)
    (tr : VerifierTrace (Fr p) G₁) (alg : Verifier.AlgebraRead (Fr p) G₁) (t₁ : Transcript)
    (hrun : runUpToAlgebra E H F vk inst (msgsWire E (honestMsgs (P := P) h τ)) =
      .ok ((tr, alg), t₁))
    (qs : Array (VerifierQuery (Fr p) G₁))
    (hq : QueriesHonest (P := P) F vk h inst (honestCh (P := P) H E F vk inst h τ) τ qs) :
    let ch := honestCh (P := P) H E F vk inst h τ
    ∃ (S : IntermediateSets (Fr p) Unit) (g : DualMSM (Fr p) G₁ G₂ Gₜ) (t₂ : Transcript),
      honestSets F vk ch.x = some S ∧
      openRun E F qs t₁ = .ok (g, t₂) ∧ t₂.assertEmpty = .ok () ∧
      let Γ := groupedOf (slotPoly (Cm := Unit) C h (linPoly F vk C h inst ch)) S
      let w1 := Opening.weight F E.field ch.x1
      let w4 := Opening.weight F E.field ch.x4
      ch.x3 ∉ Γ.allPts ∧
      g.left.eval = commit (P := P) τ h.piPoly ∧
      g.right.eval = commit (P := P) τ (Γ.fin w1 w4 h.fPoly + Polynomial.C ch.x3 * h.piPoly -
        Polynomial.C (Γ.v w1 w4 ch.x2 ch.x3 (fun i => h.qEvals.getD i 0))) := by
  -- Strategy: as in the docstring.
  sorry

/-! ### S4b: honest opening polynomials make the pairing equation hold -/

/-- A finite set of roots: its vanishing polynomial divides. -/
theorem vanish_dvd_of_roots (s : Finset (Fr p)) (f : Polynomial (Fr p))
    (hf : ∀ z ∈ s, f.eval z = 0) : Opening.Grouped.vanish s ∣ f := by
  -- Strategy: the factors `X − z` are pairwise coprime and each divides `f` (a root).
  unfold Opening.Grouped.vanish
  refine Finset.prod_dvd_of_coprime ?_ fun z hz => Polynomial.dvd_iff_isRoot.mpr (hf z hz)
  exact fun a _ b _ hab => Polynomial.pairwise_coprime_X_sub_C (fun _ _ h => h) hab

/-- Exact division by a vanishing polynomial, evaluated off the set:
    `(f /ₘ Z_s)(z) = f(z) / Z_s(z)` when `Z_s ∣ f` and `z ∉ s`. -/
theorem eval_divByMonic_vanish (s : Finset (Fr p)) (f : Polynomial (Fr p))
    (hd : Opening.Grouped.vanish s ∣ f) {z : Fr p} (hz : z ∉ s) :
    (Polynomial.divByMonic f (Opening.Grouped.vanish s)).eval z =
      f.eval z / (Opening.Grouped.vanish s).eval z := by
  -- Strategy: `f = Z·(f /ₘ Z)` (the remainder is zero), evaluate, divide by `Z(z) ≠ 0`.
  have hm := Opening.Grouped.vanish_monic s
  have hmod : f %ₘ Opening.Grouped.vanish s = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hm).mpr hd
  have hsplit := Polynomial.modByMonic_add_div f (Opening.Grouped.vanish s)
  rw [hmod, zero_add] at hsplit
  have hne := Opening.Grouped.eval_vanish_ne_zero (p := p) hz
  conv_rhs => rw [← hsplit]
  rw [Polynomial.eval_mul, mul_div_cancel_left₀ _ hne]

/-- **S4b. In words.** For any grouping `Γ` whose claims are true, if `x3` is no point of `Γ`
    and the opening data is honest (`u_i = q_i(x3)`, `f = Σ_i x2^i·(q_i − r_i)/Z_{S_i}`,
    `π = (Fin − v)/(X − x3)`), then the two points `L = [π(τ)]₁` and
    `R = [(Fin + x3·π − v)(τ)]₁` satisfy `τ·L = R`.
    **Hypotheses.** True claims (`hval`), `x3 ∉ T` (`hx3`), the three honest equalities.
    **Does not say** that the run's two points are these (S4a).
    **Proof.** (1) `Z_{S_i}` divides `q_i − r_i` (every point of `S_i` is a root: `eval_q`,
    `eval_r_of_mem`); (2) so `f(x3) = fEval(u)` (`eval_divByMonic_vanish`); (3) so
    `Fin(x3) = v`, hence `X − x3` divides `Fin − v` and `Fin − v = (X − x3)·π`; (4) evaluate at
    `τ`: `(Fin + x3·π − v)(τ) = τ·π(τ)`, and `commit_C_mul`, `commit_eq_iff` conclude. -/
theorem opening_algebra (Γ : Opening.Grouped p) (w1 w4 : ℕ → Fr p) (x2 x3 τ : Fr p)
    (u : Fin Γ.m → Fr p) (fp wp : Polynomial (Fr p))
    (hval : ∀ i j z, Γ.val i j z = (Γ.poly i j).eval z) (hx3 : x3 ∉ Γ.allPts)
    (hu : ∀ i, u i = (Γ.q w1 i).eval x3)
    (hf : fp = ∑ i : Fin Γ.m, Polynomial.C (x2 ^ (i : ℕ)) *
      Polynomial.divByMonic (Γ.q w1 i - Γ.r w1 i) (Opening.Grouped.vanish (Γ.pts i)))
    (hw : wp = Polynomial.divByMonic (Γ.fin w1 w4 fp - Polynomial.C (Γ.v w1 w4 x2 x3 u))
      (Polynomial.X - Polynomial.C x3)) :
    gsmul τ (commit (P := P) τ wp) =
      commit (P := P) τ (Γ.fin w1 w4 fp + Polynomial.C x3 * wp -
        Polynomial.C (Γ.v w1 w4 x2 x3 u)) := by
  -- Step 1: every `q_i − r_i` vanishes on `S_i`.
  have hdvd : ∀ i, Opening.Grouped.vanish (Γ.pts i) ∣ Γ.q w1 i - Γ.r w1 i := fun i =>
    vanish_dvd_of_roots _ _ fun z hz => by
      rw [Polynomial.eval_sub, Γ.eval_q, Γ.eval_r_of_mem w1 i hz, sub_eq_zero]
      exact Finset.sum_congr rfl fun j _ => by rw [hval]
  have hxi : ∀ i, x3 ∉ Γ.pts i := fun i hm => hx3 (Γ.pts_subset i hm)
  -- Step 2: `f(x3) = fEval(u)`.
  have hfe : fp.eval x3 = Γ.fEval w1 x2 x3 u := by
    rw [hf, Polynomial.eval_finsetSum]
    unfold Opening.Grouped.fEval
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, eval_divByMonic_vanish _ _ (hdvd i) (hxi i),
      Polynomial.eval_sub, hu i, mul_div_assoc]
  -- Step 3: `Fin(x3) = v`, so `Fin − v = (X − x3)·π`.
  have hroot : (Γ.fin w1 w4 fp - Polynomial.C (Γ.v w1 w4 x2 x3 u)).IsRoot x3 := by
    simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C, sub_eq_zero]
    unfold Opening.Grouped.fin Opening.Grouped.v
    rw [Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      hfe]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Polynomial.eval_mul, Polynomial.eval_C, hu i]
  have hmul := (Polynomial.mul_divByMonic_eq_iff_isRoot).mpr hroot
  rw [← hw] at hmul
  -- Step 4: evaluate at `τ`.
  have hτ := congrArg (Polynomial.eval τ) hmul
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    at hτ
  rw [← Opening.commit_C_mul, Opening.commit_eq_iff]
  simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_C]
  linear_combination hτ

/-! ### T2 -/

/-- **T2, verifier-side completeness, in the form of proposal C11.**
    * In words: take honest polynomials for a circuit whose identities hold at the challenges the
      hash chain derives from their messages, and challenges off the verifier's failure points;
      then the Reference verifier accepts the wire bytes of their messages.
    * Hypotheses: those of `Statements.VerifierComplete` (`EnvOk`, `DeltaOf`, `SrsOf`, `KeyOf`,
      the identities, no failure point), with the two predicates also reading `E`, `F`, `vk`
      (and `inst` for the failure points), and `inst.size < 2^31` (D9), as C11 proposes.
    * Does not say: that a satisfying assignment gives such polynomials (the prover); anything
      about the frozen `Statements.VerifierComplete`, which no definition can make true
      (chapter T2 §1).
    * Proof: S0 (schedule), then S2, S3, S4a, S4b give the run and `τ·L = R`, S1 gives
      `verifyMsgs`, S0' gives `verify`. -/
theorem verifierComplete' (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ)
    (C : Circuit (Fr p)) (inst : Array (Fr p)) (h : Honest C N) :
    EnvOk E F → DeltaOf E C → SrsOf (P := P) τ params → KeyOf (P := P) C F τ N vk →
    inst.size < 2 ^ 31 →
    IdentitiesHold E F vk h (Abstract.Abs.challenges H E F vk inst (honestMsgs (P := P) h τ))
      inst →
    NoFailurePoint E F vk h (Abstract.Abs.challenges H E F vk inst (honestMsgs (P := P) h τ))
      inst →
      verify (Gₜ := Gₜ) E H F params vk inst (msgsWire E (honestMsgs (P := P) h τ)) = .ok () := by
  -- Strategy: as in the docstring; the stages are composed in run order.
  intro hE hd hs hk hni hI hN
  have hsched := honestMsgs_schedule E F τ vk inst h _ hk hI hN
  obtain ⟨tr, alg, t₁, hrun⟩ := firstHalf_ok (P := P) E H F τ vk inst _ hE hk hsched hni
  obtain ⟨qs, hlin, hq⟩ := linearize_ok E H F τ vk inst h hE hd hk hI hN hni tr alg t₁ hrun
  obtain ⟨S, g, t₂, hS, hopen, hempty, hx3, hL, hR⟩ :=
    opening_run (G₂ := G₂) (Gₜ := Gₜ) E H F τ vk inst h hE hk hI hN hni tr alg t₁ hrun qs hq
  refine verify_of_verifyMsgs E H F params vk inst _ hE hk.shape.pointSets hsched ?_
  refine verifyMsgs_of_stages E H F params vk τ inst _ hs tr alg t₁ qs g t₂ hrun hlin hopen
    hempty ?_
  -- The pairing step: S4b on the honest grouping, with the honest opening data.
  obtain ⟨S', hS', hqE, hfP, hpP⟩ := hI.opening
  rw [hS] at hS'
  cases hS'
  rw [hL, hR]
  refine opening_algebra _ _ _ _ _ τ _ h.fPoly h.piPoly (fun _ _ _ => rfl) hx3 ?_ hfP ?_
  · intro i
    simp only [hqE, List.getD_eq_getElem?_getD, List.getElem?_ofFn]
    simp
  · exact hpP

end Midfall.Security.Completeness
