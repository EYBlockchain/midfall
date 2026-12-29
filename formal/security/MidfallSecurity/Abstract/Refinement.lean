import MidfallSecurity.Abstract.Accepts
import MidfallSecurity.Abstract.RunChain
import MidfallSecurity.Abstract.RowIdentities
import MidfallSecurity.Abstract.RowNamed
import MidfallSecurity.Abstract.RowLinearize
import MidfallSecurity.Abstract.RowOpening
import MidfallSecurity.Abstract.RowPairing
import Midfall.Proofs.Algebra.Schedule.Facts

/-!
# T1: the Reference verifier refines the abstract verifier (layer A) — crude skeleton

* What this file is: M0 (bytes to scheduled messages) **[proved]**, M9e (pairing to `G₁`
  equation) **[proved]**, and T1 in its refinement direction.
* What it is for: SECURITY-SPEC §7.1; T3 (layer F) starts from `verify_refines_abs`.
* Where it sits: imports `Abstract/Accepts` and the schedule facts of the main package.
* Main declarations: `verify_iff_scheduled` [proved], `pairing_iff` [proved] (with its helpers
  `finrank_G₁_eq_one`, `ofMul_g₁_ne_zero`, `pairing_left_eq_zero`), `verify_refines_abs`.
* How to read it: M0 is the exact equivalence; T1 is stated as the implication only, because
  the `identities` field of `Abs.Accepts` is still a stand-in not tied to the parsed evaluations
  (chapter A §3, open item 1).
* What it does not do: the converse of T1 (completeness direction; to come with own M3–M6).
-/

set_option autoImplicit false

namespace Midfall.Security.Abstract

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Proofs.Algebra.Stages (traceOf algebraOf Reads)

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)]
  [P : AdmissiblePairing G₁ G₂ Gₜ]

/-- **M0. In words.** The Reference verifier accepts the bytes `π` exactly when `π` is the wire
    form of a message list of the scheduled kinds that the message-level verifier accepts.
    **Hypotheses.** `EnvOk` (codec laws, `p ≤ 2^256`, no dummy queries) and `PointSetsFixed`.
    **Does not say** what `verifyMsgs` checks (rows M1 to M9e). **Proof.** `verify_iff_msgs`,
    `msgsWire_eq_of_readMsgs`, `schedRead_schedule` one way; `prepareMsgs_of_verifyMsgs_ok`,
    `schedWire_schedule` the other. -/
theorem verify_iff_scheduled (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁)
    (hE : EnvOk E F) (hF : PointSetsFixed vk F) (inst : Array (Fr p)) (π : Bytes) :
    verify (Gₜ := Gₜ) E H F params vk inst π = .ok () ↔
      ∃ ms : List (Msg (Fr p) G₁), π = msgsWire E ms ∧ ms.map Msg.slot = schedule vk F ∧
        verifyMsgs (Gₜ := Gₜ) E H F params vk inst ms = .ok () := by
  -- Strategy: as in the docstring.
  have hc := hE.codec.compressedRoundtrip
  rw [verify_iff_msgs E H F params vk inst π hc]
  constructor
  · rintro ⟨ms, hr, hv⟩
    exact ⟨ms, (msgsWire_eq_of_readMsgs E H F vk inst π ms hc hr).symm,
      schedRead_schedule hE.dummy H hF inst π ms hr, hv⟩
  · rintro ⟨ms, rfl, hk, hv⟩
    obtain ⟨g, hg, -⟩ := prepareMsgs_of_verifyMsgs_ok E H F params vk inst ms hv
    exact ⟨ms, schedWire_schedule hE.dummy hE.small hE.codec H F vk inst ms g hk hg, hv⟩

/-- `Additive G₁` is a line over `ZMod p`: a group of order `p` has dimension one, since
    `p = p ^ finrank` (`Module.natCard_eq_pow_finrank`). Used by `pairing_left_eq_zero`. -/
theorem finrank_G₁_eq_one : Module.finrank (ZMod p) (Additive G₁) = 1 := by
  -- Strategy: count elements: `Nat.card (Additive G₁) = p` (prime order) and
  -- `= p ^ finrank` (a finite vector space over `ZMod p`), so `finrank = 1`.
  have hc : Nat.card (Additive G₁) = p := PrimeOrderWith.hCard (G := G₁)
  have : Finite (Additive G₁) := Nat.finite_of_card_ne_zero (by
    rw [hc]; exact (Fact.out : p.Prime).ne_zero)
  have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := Additive G₁)
  rw [hc, Nat.card_zmod] at h
  exact (Nat.pow_right_injective (Fact.out : p.Prime).two_le ((pow_one p).trans h)).symm

/-- The generator `g₁` is not the zero of `Additive G₁` (`AdmissiblePairing.hG₁`). -/
theorem ofMul_g₁_ne_zero : (Additive.ofMul P.g₁ : Additive G₁) ≠ 0 :=
  fun h0 => P.hG₁ (ofMul_eq_zero.mp h0)

/-- **In words.** Pairing with the generator `g₂` is injective on `G₁`: `e(X, g₂) = 0` forces
    `X = 0`. **Hypotheses.** None beyond the class: prime order of `G₁`, `g₁ ≠ 1` and
    `e(g₁, g₂) ≠ 0` (`hNonDeg`). **Proof.** `X = c • g₁` (dimension one), so
    `0 = e(X, g₂) = c • e(g₁, g₂)`, and `c = 0` since `ZMod p` is a field. Used by
    `pairing_iff`. -/
theorem pairing_left_eq_zero (X : Additive G₁) (h : P.e X (Additive.ofMul P.g₂) = 0) :
    X = 0 := by
  -- Strategy: (1) write `X = c • g₁` (`finrank_eq_one_iff_of_ne_zero'`); (2) pull `c` out of
  -- the pairing by linearity; (3) `smul_eq_zero`: `c = 0` or `e(g₁, g₂) = 0`, the latter
  -- excluded by `hNonDeg`.
  -- Step 1. (The field is given explicitly: it cannot be read off `X`.)
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (K := ZMod p) (Additive.ofMul P.g₁)
    (ofMul_g₁_ne_zero (P := P))).1 (finrank_G₁_eq_one (G₁ := G₁)) X
  subst hc
  -- Step 2.
  have h' : c • P.e (Additive.ofMul P.g₁) (Additive.ofMul P.g₂) = 0 := by
    rw [← LinearMap.smul_apply, ← map_smul]; exact h
  -- Step 3.
  rcases smul_eq_zero.1 h' with hc | hc
  · rw [hc, zero_smul]
  · exact absurd hc P.hNonDeg

/-- **M9e. In words.** Under the setup `SrsOf τ params`, the final pairing check of a dual MSM
    holds exactly when `τ·L = R` in `G₁`. **Hypotheses.** `SrsOf` (D5). **Does not say**
    anything about how `L`, `R` were built. **Proof.** `dualMSM_check_iff`, bilinearity of
    `P.e`, `hNonDeg` and prime order (`rustEq_iff`). -/
theorem pairing_iff (τ : Fr p) (params : ParamsVerifierKZG G₁ G₂) (hs : SrsOf (G₁ := G₁) τ params)
    (g : DualMSM (Fr p) G₁ G₂ Gₜ) :
    DualMSM.check g params = true ↔ gsmul τ g.left.eval = g.right.eval := by
  -- Strategy: (1) `dualMSM_check_iff` and `rustPairingCheck_iff_spec` (with `n_g2 = g₂⁻¹`, from
  -- `ofParams`) turn the check into `e(L, τ·g₂) = e(R, g₂)`; (2) bilinearity moves `τ` to the
  -- left: `e(τ·L, g₂) = e(R, g₂)`; (3) that is `e(τ·L − R, g₂) = 0`, which is `τ·L = R` by
  -- `pairing_left_eq_zero`.
  subst hs
  -- Step 1.
  rw [dualMSM_check_iff, rustPairingCheck_iff_spec _ P.g₂ rfl]
  generalize g.left.eval = L
  generalize g.right.eval = R
  show P.e (Additive.ofMul L) (Additive.ofMul (gsmul τ P.g₂)) =
      P.e (Additive.ofMul R) (Additive.ofMul P.g₂) ↔ _
  -- Step 2. `gsmul` is `•` read through `Additive`.
  have h1 : Additive.ofMul (gsmul τ P.g₂) = τ • Additive.ofMul P.g₂ := rfl
  rw [h1, map_smul, ← LinearMap.smul_apply, ← map_smul]
  -- Step 3.
  constructor
  · intro h
    have h0 : P.e (τ • Additive.ofMul L - Additive.ofMul R) (Additive.ofMul P.g₂) = 0 := by
      rw [map_sub, LinearMap.sub_apply, h, sub_self]
    exact congrArg Additive.toMul (sub_eq_zero.1 (pairing_left_eq_zero _ h0))
  · intro h
    rw [← h]
    rfl

/-- **T1 (refinement direction). In words.** If the Reference verifier accepts `π`, then `π` is
    the wire form of scheduled messages `ms`, and the abstract verifier accepts their parse with
    the challenges of the hash chain, for some values `V` of the run.
    **Hypotheses.** `EnvOk`, `KeyShape` (schedule fixed, key-only failure sites excluded),
    `SrsOf` (for M9e), `inst.size < 2^31` (the `i32` window, D9).
    **Does not say** the converse (open item 1), nor that `Abs.Accepts` is sound (T3).
    **Proof.** `verify_iff_scheduled`; then `prepareMsgs_ok_iff` splits the run;
    `challenge_eq` (M1); `lagrangeTriple` (M2); `linearize_ok`, `linCom_ok` (M3–M7);
    `collect_ok`, `linearizeVia_queries` (M8); `groups_ok`, `buildQ_ok`, `fEval_sem`,
    `vCalc_ok`, `finalCom_ok`, `dual_eval` (M9a–d); `pairing_iff` (M9e). -/
theorem verify_refines_abs (E : VerifierEnv p G₁ G₂ Gₜ) (H : Hash) (F : Features)
    (params : ParamsVerifierKZG G₁ G₂) (vk : VerifyingKey (Fr p) G₁) (τ : Fr p)
    (hE : EnvOk E F) (hk : KeyShape vk F) (hs : SrsOf (G₁ := G₁) τ params)
    (inst : Array (Fr p)) (π : Bytes) (hni : inst.size < 2 ^ 31) :
    verify (Gₜ := Gₜ) E H F params vk inst π = .ok () →
      ∃ ms : List (Msg (Fr p) G₁), π = msgsWire E ms ∧ ms.map Msg.slot = schedule vk F ∧
        ∃ V : Abs.Values (Fr p) G₁,
          Abs.Accepts E F vk τ (Abs.challenges H E F vk inst ms) inst (Abs.parse vk F ms) V := by
  -- Strategy: (1) M0 gives the scheduled messages `ms` and `verifyMsgs = ok`; (2) the run is
  -- cut into its records (`runOk_of_verifyMsgs`); (3) the first half's challenges are the
  -- chain's (`challenge_eq`), its records are made by name from typed reads `rd` whose
  -- evaluations and limbs are the parse's (`run_reads`), and the opening's challenges and reads
  -- are the chain's and the parse's (`challenge_eq_open`); (4) the values `V` are built from the
  -- records; (5) each field is its row lemma, rewritten with the equalities of step 3.
  intro hv
  -- Step 1.
  obtain ⟨ms, hπ, hms, hvm⟩ := (verify_iff_scheduled E H F params vk hE hk.pointSets inst π).1 hv
  refine ⟨ms, hπ, hms, ?_⟩
  -- Step 2.
  obtain ⟨tr, alg, qs, a, b, c, hR⟩ := runOk_of_verifyMsgs E H F params vk inst ms hvm
  obtain ⟨t₁, hrun, t₂, t₃, t₄, hA, hB, hC, -⟩ := hR.runs
  -- Step 3.
  obtain ⟨hu, hθ, hβ, hγ, htr, hy, hx⟩ :=
    challenge_eq E H F vk inst ms hE hk hms hni tr alg t₁ hrun
  obtain ⟨hx1, hx2, hx3, hx4, hf, hq, hpi⟩ :=
    challenge_eq_open E H F params vk inst ms hE hk hms hni tr alg qs a b c hR
  obtain ⟨ids, hids⟩ := ids_of_linearize E F vk inst tr alg qs hR.lin
  have hlast := fun hxn hsf => linLast_row E F vk inst tr alg qs ids hxn hsf hids hR.lin
  obtain ⟨rd, rfl, rfl, hpts, hev, hevp, hlimbs, hcomPre⟩ :=
    run_reads_strong E H F vk inst ms hE hk hms hni tr alg t₁ hrun
  have hlast := hlast rfl rfl
  have hqs := queries_row E F vk inst hE hk rd hpts hev qs hR.lin
  obtain ⟨hfx, ⟨ie, hie1, hie2⟩, hae, hpc, hpe, hle, hte⟩ := algebraOf_named vk F inst hk rd hev
  obtain ⟨bf, hbf, -⟩ := hk.blinding
  have hx' : rd.x = (Abs.challenges H E F vk inst ms).x := hx
  have huser : (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd).challenges =
      (Abs.challenges H E F vk inst ms).user := Array.toList_inj.1 hu
  have ht := rowLin_traceShape vk F rd
  have ha := rowLin_algebraShape vk F inst rd hk.trace
  have hc : (if F.committedInstances then (solCommitted : Array (Array G₁))
      else arrayReplicate (solInstances inst).size (#[] : Array G₁)).size = 1 := by
    rw [hk.trace.committed]; rfl
  obtain ⟨hadvq, hfixq⟩ := rowLin_queryBounds E F vk inst hk rd qs hR.lin
  have hlast' : (Abs.claimsOf qs).getLast? = some ((Abs.challenges H E F vk inst ms).x,
      Abs.linComOf vk (Abs.challenges H E F vk inst ms).x
        (Abs.challenges H E F vk inst ms).y (Abs.parse vk F ms).limbs ids,
      Abs.linEvalOf (Abs.challenges H E F vk inst ms).y ids) := by
    have hY : rd.y = (Abs.challenges H E F vk inst ms).y := by
      simpa [traceOf] using hy
    have hlimbsList : (List.map (fun i => rd.ptNamed (Midfall.Gen.ProtocolPlan.ofKey vk F)
        (.limb i)) (List.range (Midfall.Gen.ProtocolPlan.ofKey vk F).limbs)) =
        (Abs.parse vk F ms).limbs := by
      simpa [algebraOf] using hlimbs
    simpa [traceOf, algebraOf, hx', hY, hlimbsList] using hlast
  have hclaims : Formulas.claimsOf vk F (Abs.challenges H E F vk inst ms).x
      (Abs.parse vk F ms)
      (Abs.linComOf vk (Abs.challenges H E F vk inst ms).x
        (Abs.challenges H E F vk inst ms).y (Abs.parse vk F ms).limbs ids)
      (Abs.linEvalOf (Abs.challenges H E F vk inst ms).y ids) = some (Abs.claimsOf qs) := by
    exact rowLin_claimsOf_eq E F vk inst hk rd (Abs.parse vk F ms) qs
      (Abs.challenges H E F vk inst ms).x
      (Abs.linComOf vk (Abs.challenges H E F vk inst ms).x
        (Abs.challenges H E F vk inst ms).y (Abs.parse vk F ms).limbs ids)
      (Abs.linEvalOf (Abs.challenges H E F vk inst ms).y ids)
      (Abs.linComOf vk (Abs.challenges H E F vk inst ms).x
        (Abs.challenges H E F vk inst ms).y (Abs.parse vk F ms).limbs ids)
      hx'.symm hcomPre hev hevp.symm hadvq hfixq hR.lin hlast' rfl
  have hslots : qs.toList.map (fun q => slotOf q.commitment) =
      (queryShape vk F).map (·.1) := by
    have hseen := (linearizeVia_queries (chunkPartials := rustPartials (p := p)) (F := F)
      (tr := traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (rowLin_traceShape vk F rd)
      (rowLin_algebraShape vk F inst rd hk.trace) hc hR.lin).1
    have h := congrArg (List.map Prod.fst) hseen
    simpa [List.map_map, Function.comp_def, seen, shapeAt] using h
  obtain ⟨hseen_qs, frontLin, linLin, hqsLin, hfrontLin⟩ :=
    linearizeVia_queries (chunkPartials := rustPartials (p := p)) (F := F) ht ha hc hR.lin
  have hlin_unique : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      slotOf q1.commitment = none → slotOf q2.commitment = none → q1 = q2 := by
    intro q1 hq1 q2 hq2 h1 h2
    have hlast_of : ∀ q ∈ qs.toList, slotOf q.commitment = none → q = linLin := by
      intro q hq hnone
      rw [hqsLin] at hq
      rcases List.mem_append.mp hq with hq | hq
      · have hs := hfrontLin q hq
        rw [hnone] at hs
        simp at hs
      · exact List.mem_singleton.mp hq
    rw [hlast_of q1 hq1 h1, hlast_of q2 hq2 h2]
  have hbeq : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      kzgCommitBeq (G₂ := G₂) (Gₜ := Gₜ) q1.commitment q2.commitment =
        decide (slotOf q1.commitment = slotOf q2.commitment) := by
    intro q1 hq1 q2 hq2
    apply kzgCommitBeq_slot
    intro h1 h2
    rw [hlin_unique q1 hq1 q2 hq2 h1 h2]
  have hcom : ∀ q1 ∈ qs.toList, ∀ q2 ∈ qs.toList,
      slotOf q1.commitment = slotOf q2.commitment →
      Opening.refVal q1.commitment = Opening.refVal q2.commitment := by
    intro q1 hq1 q2 hq2 hsame
    cases hs : slotOf q1.commitment with
    | none =>
        have h1none : slotOf q1.commitment = none := hs
        have h2none : slotOf q2.commitment = none := by rw [← hsame]; exact hs
        rw [hlin_unique q1 hq1 q2 hq2 h1none h2none]
    | some slot =>
        have h1s : slotOf q1.commitment = some slot := hs
        have h2s : slotOf q2.commitment = some slot := by rw [← hsame]; exact hs
        rw [rowLin_refVal_of_slot E F vk inst hk rd qs hadvq hfixq hR.lin q1 hq1 slot h1s,
          rowLin_refVal_of_slot E F vk inst hk rd qs hadvq hfixq hR.lin q2 hq2 slot h2s]
  have hlab' : ∀ q ∈ qs.toList, Opening.LabelsCover q.commitment := by
    intro q hq
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq
    have hk' : k < qs.size := by simpa using hk
    exact linearize_labelsCover E F vk inst (traceOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk rd)
      (algebraOf (Midfall.Gen.ProtocolPlan.ofKey vk F) vk inst rd) qs ht ha hc hR.lin ⟨k, hk'⟩
  obtain ⟨sets, hsets, hlen, hfresh, hfe, hfc, hvv, hwf⟩ :=
    opening_rows E F hE vk (Abs.challenges H E F vk inst ms).x (Abs.parse vk F ms)
      (Abs.linComOf vk (Abs.challenges H E F vk inst ms).x
        (Abs.challenges H E F vk inst ms).y (Abs.parse vk F ms).limbs ids)
      (Abs.linEvalOf (Abs.challenges H E F vk inst ms).y ids)
      qs a b c t₁ t₂ t₃ t₄ hA hB hC hclaims hslots hbeq hcom hlab'
  have hpair := pairing_row E F τ a b c t₃ t₄ hC hwf
    ((pairing_iff τ params hs c.dual).1 hR.check)
  -- The identity values, in the form of `identities_eq`.
  have hids' := hids
  rw [hie1, hae, hpe, hle, hte, huser] at hids'
  rw [hevp] at hfx hie2 hpc
  rw [hx'] at hie2
  have hI := identities_eq (δ := E.delta) (vk := vk) (F := F) (inst := inst)
    (ch := Abs.challenges H E F vk inst ms) (evals := (Abs.parse vk F ms).evals) (hk := hk)
    (fx := _) (ie := ie) (pc := _)
    (ae := (Formulas.splitEvals vk F (Abs.parse vk F ms).evals).advice.toArray)
    (pe := (permSetsOf (Formulas.splitEvals vk F (Abs.parse vk F ms).evals).perm
      (permSets vk)).toArray)
    (le := ((Formulas.splitEvals vk F (Abs.parse vk F ms).evals).lookups.map fun ev =>
      (⟨ev.1, ev.2.1.toArray, ev.2.2.1, ev.2.2.2⟩ : Logup.Evals (Fr p))).toArray)
    (te := ((Formulas.splitEvals vk F (Abs.parse vk F ms).evals).trash.map fun t =>
      (⟨t⟩ : Trash.Eval (Fr p))).toArray)
    (hfx := hfx) (hie := hie2) (hae := by simp) (hpc := hpc) (hpe := by simp) (hle := by simp)
    (hte := by simp) (ids := ids)
    (h := by rw [← hevp, ← hx', ← hβ, ← hγ, ← hθ, ← htr]; exact hids')
  -- Step 4 and 5.
  refine ⟨{ tri := Formulas.lagrangeOf vk.domain bf (Abs.challenges H E F vk inst ms).x
            ids := ids
            linCom := Abs.linComOf vk (Abs.challenges H E F vk inst ms).x
              (Abs.challenges H E F vk inst ms).y (Abs.parse vk F ms).limbs ids
            linEval := Abs.linEvalOf (Abs.challenges H E F vk inst ms).y ids
            queries := Abs.claimsOf qs
            sets := sets
            fEval := b.fEval
            finalCom := c.finalCom.eval
            v := c.v }, ?_⟩
  exact
    { lagrange := ⟨bf, hbf, rfl⟩
      identities := hI.1
      linEval := rfl
      linCom := rfl
      queries := by simpa using hclaims
      grouped := by simpa using hsets
      x3Fresh := by rw [← hx3]; exact hfresh
      fEval := by rw [← hx1, ← hx2, ← hx3, ← hq]; exact hfe
      finalCom := by rw [← hx4, ← hx1, ← hf]; exact hfc
      v := by rw [← hx4, ← hq]; exact hvv
      pairing := by rw [← hpi, ← hx3]; exact hpair
      denominators := hI.2 }

end Midfall.Security.Abstract
