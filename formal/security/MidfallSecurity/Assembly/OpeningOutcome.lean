import MidfallSecurity.Assembly.AbsSound
import MidfallSecurity.Assembly.OpeningCongr
import MidfallSecurity.Assembly.X3Idem
import MidfallSecurity.Assembly.OpeningExplain

/-!
# Assembly.OpeningOutcome: from the opening dichotomy to `Statements.Outcome`

This file wires `Opening.Abs.opening_abs` into the concrete pending record
`Assembly.soundPending`: an accepted zero-safe abstract state whose opening claims are explained
gives `Outcome` for `Layers.ofLayers (soundPending base)`.

The four opening bad-set branches are lifted to `Layers.BadChallenge` using
`groupedOfAbs_eq_openingGrouped`, the named-round membership bridges of `Assembly.AbsSound`, and
the relation between the prefix used by `BadChallenge` (`challengeList vk ch` truncated at the
round, and `squeezeMsgPrefix vk F` of the messages) and the data passed to `opening_abs`.  The
residual branch is matched with `openingErrPoly`; this needs the identification of `fp`/`wp` with
the polynomials `polys (idxFCom vk F)` and `pointPolyOf ms polys pr.pi` used by `openingErrPoly`
(explicit hypotheses `hfp`, `hwp` below: `commit_eq_iff` only determines `wp` from `hpi` up to
equality of evaluations at `τ`, not equality of polynomials).

No `sorry` and no new axioms.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Vanishing
open Midfall.Security.Opening Midfall.Security.Permutation Midfall.Security.Logup

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

attribute [local instance] Classical.propDecidable

/-! ## Prefix lengths of the hash chain at the opening challenges -/

private theorem uLenOf_eq_sum_phaseChallenges {F : Type} (cs : ConstraintSystem F)
    (hs : cs.challengePhase.size = cs.numChallenges) :
    uLenOf cs = (cs.phases.map (fun ph => phaseChallenges cs ph)).sum := by
  simp only [uLenOf, userIdxOf, List.length_flatMap]
  refine congrArg List.sum (List.map_congr_left ?_)
  intro ph _
  exact (phaseChallenges_eq_gen_length cs hs ph).symm

private theorem commitReads_length_prefixCount (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    (commitReads vk F).length = prefixCount vk F := by
  simp only [commitReads, prefixCount, advicePhaseCounts, List.length_append, List.length_flatMap,
    List.length_replicate, List.length_cons, List.length_nil, List.map_map, Function.comp_def]

private def sqGo : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | (k, s) :: rest, j, acc => if j < s then acc + k else sqGo rest (j - s) (acc + k)

private theorem squeezeMsgPrefixLen_eq_sqGo (vk : VerifyingKey (Fr p) G₁) (F : Features) (j : ℕ) :
    squeezeMsgPrefixLen vk F j = sqGo (Abstract.rounds vk F) j 0 := by
  unfold squeezeMsgPrefixLen
  have h : ∀ (l : List (ℕ × ℕ)) (j acc : ℕ),
      squeezeMsgPrefixLen.go l j acc = sqGo l j acc := by
    intro l
    induction l with
    | nil => intro j acc; rfl
    | cons r rest ih =>
      intro j acc
      obtain ⟨k, s⟩ := r
      simp only [squeezeMsgPrefixLen.go, sqGo]
      split_ifs
      · rfl
      · exact ih _ _
  exact h _ _ _

private def fixedRounds (vk : VerifyingKey (Fr p) G₁) (F : Features) : List (ℕ × ℕ) :=
  [(0, 1), (vk.cs.lookups.size, 2),
   (permSets vk + ((helperCounts vk).map (· + 1)).sum, 1),
   (vk.cs.trashcans.size, 1), (quotientLimbs vk F, 1),
   ((evalReads vk F).length, 2), (1, 1), (pointSetCount vk F, 1), (1, 0)]

private theorem rounds_eq_phases_fixed (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    Abstract.rounds vk F =
      (vk.cs.phases.map fun ph => ((phaseColumns vk.cs ph).length, phaseChallenges vk.cs ph)) ++
        fixedRounds vk F := rfl

private theorem sqGo_phase (pr tail : List (ℕ × ℕ)) (nU j acc : ℕ)
    (hs : (pr.map Prod.snd).sum = nU) :
    sqGo (pr ++ tail) (nU + j) acc = sqGo tail j (acc + (pr.map Prod.fst).sum) := by
  induction pr generalizing nU j acc with
  | nil =>
    simp only [List.nil_append, List.map_nil, List.sum_nil] at hs ⊢
    subst hs
    simp
  | cons r rest ih =>
    obtain ⟨k, s⟩ := r
    simp only [List.cons_append, List.map_cons, List.sum_cons] at hs ⊢
    have hle : s ≤ nU := by omega
    have hnot : ¬ (nU + j < s) := by omega
    simp only [sqGo, hnot, ite_false]
    have hsub : nU + j - s = (rest.map Prod.snd).sum + j := by omega
    rw [hsub, ih ((rest.map Prod.snd).sum) j (acc + k) (by omega)]
    congr 1
    omega

private theorem sqGo_fixed_6 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    sqGo (fixedRounds vk F) 6 acc = acc + (vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F) + (evalReads vk F).length := by
  simp only [fixedRounds, sqGo]
  norm_num
  omega

private theorem sqGo_fixed_7 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    sqGo (fixedRounds vk F) 7 acc = acc + (vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F) + (evalReads vk F).length := by
  simp only [fixedRounds, sqGo]
  norm_num
  omega

private theorem sqGo_fixed_8 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    sqGo (fixedRounds vk F) 8 acc = acc + (vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F) + (evalReads vk F).length + 1 := by
  simp only [fixedRounds, sqGo]
  norm_num
  omega

private theorem sqGo_fixed_9 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    sqGo (fixedRounds vk F) 9 acc = acc + (vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F) + (evalReads vk F).length + 1 + pointSetCount vk F := by
  simp only [fixedRounds, sqGo]
  norm_num
  omega

private theorem squeezeMsgPrefixLen_opening_6
    (vk : VerifyingKey (Fr p) G₁) (F : Features) {C : Circuit (Fr p)}
    (hcs : vk.cs = C.cs) (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + 6) =
      (commitReads vk F).length + (evalReads vk F).length := by
  have hU := uLenOf_eq_sum_phaseChallenges (vk.cs) hs
  let pr : List (ℕ × ℕ) := List.map (fun ph => ((phaseColumns vk.cs ph).length,
    phaseChallenges vk.cs ph)) vk.cs.phases
  have hpr : (pr.map Prod.snd).sum = (List.map (fun ph => phaseChallenges vk.cs ph)
      vk.cs.phases).sum := by
    simp [pr, List.map_map, Function.comp_def]
  have hprfst : (pr.map Prod.fst).sum =
      (List.map (fun ph => (phaseColumns vk.cs ph).length) vk.cs.phases).sum := by
    simp [pr, List.map_map, Function.comp_def]
  rw [← hcs, hU, ← hpr, squeezeMsgPrefixLen_eq_sqGo, rounds_eq_phases_fixed]
  change sqGo (pr ++ fixedRounds vk F) ((pr.map Prod.snd).sum + 6) 0 = _
  rw [sqGo_phase _ _ _ _ _ rfl]
  rw [sqGo_fixed_6, commitReads_length_prefixCount, hprfst]
  simp only [prefixCount, advicePhaseCounts]
  omega

private theorem squeezeMsgPrefixLen_opening_7
    (vk : VerifyingKey (Fr p) G₁) (F : Features) {C : Circuit (Fr p)}
    (hcs : vk.cs = C.cs) (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + 7) =
      (commitReads vk F).length + (evalReads vk F).length := by
  have hU := uLenOf_eq_sum_phaseChallenges (vk.cs) hs
  let pr : List (ℕ × ℕ) := List.map (fun ph => ((phaseColumns vk.cs ph).length,
    phaseChallenges vk.cs ph)) vk.cs.phases
  have hpr : (pr.map Prod.snd).sum = (List.map (fun ph => phaseChallenges vk.cs ph)
      vk.cs.phases).sum := by
    simp [pr, List.map_map, Function.comp_def]
  have hprfst : (pr.map Prod.fst).sum =
      (List.map (fun ph => (phaseColumns vk.cs ph).length) vk.cs.phases).sum := by
    simp [pr, List.map_map, Function.comp_def]
  rw [← hcs, hU, ← hpr, squeezeMsgPrefixLen_eq_sqGo, rounds_eq_phases_fixed]
  change sqGo (pr ++ fixedRounds vk F) ((pr.map Prod.snd).sum + 7) 0 = _
  rw [sqGo_phase _ _ _ _ _ rfl]
  rw [sqGo_fixed_7, commitReads_length_prefixCount, hprfst]
  simp only [prefixCount, advicePhaseCounts]
  omega

private theorem squeezeMsgPrefixLen_opening_8
    (vk : VerifyingKey (Fr p) G₁) (F : Features) {C : Circuit (Fr p)}
    (hcs : vk.cs = C.cs) (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + 8) =
      (commitReads vk F).length + (evalReads vk F).length + 1 := by
  have hU := uLenOf_eq_sum_phaseChallenges (vk.cs) hs
  let pr : List (ℕ × ℕ) := List.map (fun ph => ((phaseColumns vk.cs ph).length,
    phaseChallenges vk.cs ph)) vk.cs.phases
  have hpr : (pr.map Prod.snd).sum = (List.map (fun ph => phaseChallenges vk.cs ph)
      vk.cs.phases).sum := by
    simp [pr, List.map_map, Function.comp_def]
  have hprfst : (pr.map Prod.fst).sum =
      (List.map (fun ph => (phaseColumns vk.cs ph).length) vk.cs.phases).sum := by
    simp [pr, List.map_map, Function.comp_def]
  rw [← hcs, hU, ← hpr, squeezeMsgPrefixLen_eq_sqGo, rounds_eq_phases_fixed]
  change sqGo (pr ++ fixedRounds vk F) ((pr.map Prod.snd).sum + 8) 0 = _
  rw [sqGo_phase _ _ _ _ _ rfl]
  rw [sqGo_fixed_8, commitReads_length_prefixCount, hprfst]
  simp only [prefixCount, advicePhaseCounts]
  omega

private theorem squeezeMsgPrefixLen_opening_9
    (vk : VerifyingKey (Fr p) G₁) (F : Features) {C : Circuit (Fr p)}
    (hcs : vk.cs = C.cs) (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + 9) =
      (commitReads vk F).length + (evalReads vk F).length + 1 +
        pointSetCount vk F := by
  have hU := uLenOf_eq_sum_phaseChallenges (vk.cs) hs
  let pr : List (ℕ × ℕ) := List.map (fun ph => ((phaseColumns vk.cs ph).length,
    phaseChallenges vk.cs ph)) vk.cs.phases
  have hpr : (pr.map Prod.snd).sum = (List.map (fun ph => phaseChallenges vk.cs ph)
      vk.cs.phases).sum := by
    simp [pr, List.map_map, Function.comp_def]
  have hprfst : (pr.map Prod.fst).sum =
      (List.map (fun ph => (phaseColumns vk.cs ph).length) vk.cs.phases).sum := by
    simp [pr, List.map_map, Function.comp_def]
  rw [← hcs, hU, ← hpr, squeezeMsgPrefixLen_eq_sqGo, rounds_eq_phases_fixed]
  change sqGo (pr ++ fixedRounds vk F) ((pr.map Prod.snd).sum + 9) 0 = _
  rw [sqGo_phase _ _ _ _ _ rfl]
  rw [sqGo_fixed_9, commitReads_length_prefixCount, hprfst]
  simp only [prefixCount, advicePhaseCounts]
  omega

/-! ## Prefix invariance of `openingGrouped` and of the concrete opening bad sets -/

private theorem getD_take_of_lt {α : Type} (l : List α) (d : α) {n i : ℕ} (hi : i < n) :
    (l.take n).getD i d = l.getD i d := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_take_uLen_add (cs : ConstraintSystem (Fr p)) (chPrefix : List (Fr p))
    {k m : ℕ} (hm : m < k) :
    (chPrefix.take (uLenOf cs + k)).getD (uLenOf cs + m) 0 =
      chPrefix.getD (uLenOf cs + m) 0 :=
  getD_take_of_lt _ _ (by omega)

private theorem userArrOf_take (cs : ConstraintSystem (Fr p)) (chPrefix : List (Fr p)) (k : ℕ) :
    userArrOf cs (chPrefix.take (uLenOf cs + k)) = userArrOf cs chPrefix := by
  unfold userArrOf
  congr 1
  rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]

private theorem chOfPrefix_take_six (cs : ConstraintSystem (Fr p)) (chPrefix : List (Fr p))
    (k : ℕ) (hk : 6 ≤ k) :
    let a := chOfPrefix cs (chPrefix.take (uLenOf cs + k))
    let b := chOfPrefix cs chPrefix
    a.user = b.user ∧ a.θ = b.θ ∧ a.β = b.β ∧ a.γ = b.γ ∧
      a.trash = b.trash ∧ a.y = b.y ∧ a.x = b.x := by
  refine ⟨userArrOf_take cs chPrefix k, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact getD_take_uLen_add cs chPrefix (m := 0) (by omega)
  · exact getD_take_uLen_add cs chPrefix (m := 1) (by omega)
  · exact getD_take_uLen_add cs chPrefix (m := 2) (by omega)
  · exact getD_take_uLen_add cs chPrefix (m := 3) (by omega)
  · exact getD_take_uLen_add cs chPrefix (m := 4) (by omega)
  · exact getD_take_uLen_add cs chPrefix (m := 5) (by omega)

private theorem chOfPrefix_take_x1 (cs : ConstraintSystem (Fr p)) (chPrefix : List (Fr p))
    (k : ℕ) (hk : 7 ≤ k) :
    (chOfPrefix cs (chPrefix.take (uLenOf cs + k))).x1 =
      (chOfPrefix cs chPrefix).x1 :=
  getD_take_uLen_add cs chPrefix (m := 6) (by omega)

private theorem chOfPrefix_take_x2 (cs : ConstraintSystem (Fr p)) (chPrefix : List (Fr p))
    (k : ℕ) (hk : 8 ≤ k) :
    (chOfPrefix cs (chPrefix.take (uLenOf cs + k))).x2 =
      (chOfPrefix cs chPrefix).x2 :=
  getD_take_uLen_add cs chPrefix (m := 7) (by omega)

private theorem chOfPrefix_take_x3 (cs : ConstraintSystem (Fr p)) (chPrefix : List (Fr p))
    (k : ℕ) (hk : 9 ≤ k) :
    (chOfPrefix cs (chPrefix.take (uLenOf cs + k))).x3 =
      (chOfPrefix cs chPrefix).x3 :=
  getD_take_uLen_add cs chPrefix (m := 8) (by omega)

private theorem parse_coms_evals_limbs_take (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (ms : List (Msg (Fr p) G₁)) (L : ℕ)
    (hL : (commitReads vk F).length + (evalReads vk F).length ≤ L) :
    (Abstract.Abs.parse vk F (ms.take L)).coms = (Abstract.Abs.parse vk F ms).coms ∧
    (Abstract.Abs.parse vk F (ms.take L)).evals = (Abstract.Abs.parse vk F ms).evals ∧
    (Abstract.Abs.parse vk F (ms.take L)).limbs = (Abstract.Abs.parse vk F ms).limbs := by
  have htake : (ms.take L).take (commitReads vk F).length =
      ms.take (commitReads vk F).length := by
    rw [List.take_take, Nat.min_eq_left (by omega)]
  have hev : ((ms.take L).drop (commitReads vk F).length).take (evalReads vk F).length =
      (ms.drop (commitReads vk F).length).take (evalReads vk F).length := by
    rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  refine ⟨?_, ?_, ?_⟩
  · show Abstract.points ((ms.take L).take (commitReads vk F).length) =
      Abstract.points (ms.take (commitReads vk F).length)
    rw [htake]
  · show Abstract.scalarsOf (((ms.take L).drop (commitReads vk F).length).take
        (evalReads vk F).length) =
      Abstract.scalarsOf ((ms.drop (commitReads vk F).length).take (evalReads vk F).length)
    rw [hev]
  · show (Abstract.points ((ms.take L).take (commitReads vk F).length)).drop
        ((Abstract.points ((ms.take L).take (commitReads vk F).length)).length -
          quotientLimbs vk F) =
      (Abstract.points (ms.take (commitReads vk F).length)).drop
        ((Abstract.points (ms.take (commitReads vk F).length)).length - quotientLimbs vk F)
    rw [htake]

private theorem parse_qEvals_take (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (ms : List (Msg (Fr p) G₁)) (L : ℕ)
    (hL : (commitReads vk F).length + (evalReads vk F).length + 1 + pointSetCount vk F ≤ L) :
    (Abstract.Abs.parse vk F (ms.take L)).qEvals = (Abstract.Abs.parse vk F ms).qEvals := by
  have hrest : (ms.take L).drop ((commitReads vk F).length + (evalReads vk F).length) =
      (ms.drop ((commitReads vk F).length + (evalReads vk F).length)).take
        (L - ((commitReads vk F).length + (evalReads vk F).length)) := by
    rw [List.drop_take]
  show Abstract.scalarsOf ((((ms.take L).drop ((commitReads vk F).length +
      (evalReads vk F).length)).drop 1).take (pointSetCount vk F)) =
    Abstract.scalarsOf ((((ms.drop ((commitReads vk F).length +
      (evalReads vk F).length)).drop 1).take (pointSetCount vk F)))
  rw [hrest, List.drop_take, List.take_take, Nat.min_eq_left (by omega)]

private theorem claimsOf_eq_of_parse {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {x : Fr p} {pr1 pr2 : Abstract.Abs.Proof (Fr p) G₁}
    (hcoms : pr1.coms = pr2.coms) (hevals : pr1.evals = pr2.evals)
    (linC : G₁) (linE : Fr p) :
    Formulas.claimsOf vk F x pr1 linC linE = Formulas.claimsOf vk F x pr2 linC linE := by
  unfold Formulas.claimsOf
  simp only [Formulas.slotCommitment, Formulas.slotEval, hcoms, hevals]

private theorem linComOf_eq_of_limbs {vk : VerifyingKey (Fr p) G₁} {ch : Challenges (Fr p)}
    {pr1 pr2 : Abstract.Abs.Proof (Fr p) G₁} (hlimbs : pr1.limbs = pr2.limbs)
    (ids : List (Option ℕ × Fr p)) :
    linComOf vk ch pr1 ids = linComOf vk ch pr2 ids := by
  simp only [linComOf, hlimbs]

private theorem openingGrouped_eq_of_parse_fields
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms1 ms2 : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p))
    (hcoms : (Abstract.Abs.parse vk F ms1).coms = (Abstract.Abs.parse vk F ms2).coms)
    (hevals : (Abstract.Abs.parse vk F ms1).evals = (Abstract.Abs.parse vk F ms2).evals)
    (hlimbs : (Abstract.Abs.parse vk F ms1).limbs = (Abstract.Abs.parse vk F ms2).limbs) :
    openingGrouped E C F vk inst ms1 polys chPrefix =
      openingGrouped E C F vk inst ms2 polys chPrefix := by
  unfold openingGrouped
  simp only [hevals, linComOf_eq_of_limbs hlimbs, claimsOf_eq_of_parse hcoms hevals]

private theorem openingGrouped_ms_take_eq
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) (L : ℕ)
    (hL : (commitReads vk F).length + (evalReads vk F).length ≤ L) :
    openingGrouped E C F vk inst (ms.take L) polys chPrefix =
      openingGrouped E C F vk inst ms polys chPrefix := by
  obtain ⟨hcoms, hevals, hlimbs⟩ := parse_coms_evals_limbs_take vk F ms L hL
  exact openingGrouped_eq_of_parse_fields E C F vk inst (ms.take L) ms polys chPrefix
    hcoms hevals hlimbs

private theorem identitiesOf_eq_of_ch_fields
    (E : VerifierEnv p G₁ G₂ Gₜ) (vk : VerifyingKey (Fr p) G₁) (F : Features)
    (inst : Array (Fr p)) (evals : List (Fr p))
    {ch1 ch2 : Challenges (Fr p)}
    (huser : ch1.user = ch2.user) (hx : ch1.x = ch2.x) (hβ : ch1.β = ch2.β)
    (hγ : ch1.γ = ch2.γ) (hθ : ch1.θ = ch2.θ) (htrash : ch1.trash = ch2.trash) :
    Formulas.identitiesOf E.delta vk F inst ch1 evals =
      Formulas.identitiesOf E.delta vk F inst ch2 evals := by
  unfold Formulas.identitiesOf
  simp only [huser, hx, hβ, hγ, hθ, htrash]

private theorem linComOf_eq_of_ch {vk : VerifyingKey (Fr p) G₁}
    {pr : Abstract.Abs.Proof (Fr p) G₁} {ids : List (Option ℕ × Fr p)}
    {ch1 ch2 : Challenges (Fr p)} (hx : ch1.x = ch2.x) (hy : ch1.y = ch2.y) :
    linComOf vk ch1 pr ids = linComOf vk ch2 pr ids := by
  simp only [linComOf, hx, hy]

private theorem linEvalOf_eq_of_ch {ch1 ch2 : Challenges (Fr p)}
    {ids : List (Option ℕ × Fr p)} (hy : ch1.y = ch2.y) :
    linEvalOf ch1 ids = linEvalOf ch2 ids := by
  simp only [linEvalOf, hy]

private theorem queryPoly_eq_of_ch {C : Circuit (Fr p)} {F : Features}
    {vk : VerifyingKey (Fr p) G₁} {polys : ℕ → Polynomial (Fr p)}
    {ids : List (Option ℕ × Fr p)} {ch1 ch2 : Challenges (Fr p)}
    (hx : ch1.x = ch2.x) (hy : ch1.y = ch2.y) (k : ℕ) :
    queryPoly C F vk ch1 polys ids k = queryPoly C F vk ch2 polys ids k := by
  simp only [queryPoly, linPolyOf, hx, hy]

private theorem openingGrouped_eq_of_ch_six
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) (k : ℕ) (hk : 6 ≤ k)
    (huser : (chOfPrefix C.cs (chPrefix.take (uLenOf C.cs + k))).user =
      (chOfPrefix C.cs chPrefix).user)
    (hθ : (chOfPrefix C.cs (chPrefix.take (uLenOf C.cs + k))).θ =
      (chOfPrefix C.cs chPrefix).θ)
    (hβ : (chOfPrefix C.cs (chPrefix.take (uLenOf C.cs + k))).β =
      (chOfPrefix C.cs chPrefix).β)
    (hγ : (chOfPrefix C.cs (chPrefix.take (uLenOf C.cs + k))).γ =
      (chOfPrefix C.cs chPrefix).γ)
    (htrash : (chOfPrefix C.cs (chPrefix.take (uLenOf C.cs + k))).trash =
      (chOfPrefix C.cs chPrefix).trash)
    (hy : (chOfPrefix C.cs (chPrefix.take (uLenOf C.cs + k))).y =
      (chOfPrefix C.cs chPrefix).y)
    (hx : (chOfPrefix C.cs (chPrefix.take (uLenOf C.cs + k))).x =
      (chOfPrefix C.cs chPrefix).x) :
    openingGrouped E C F vk inst ms polys (chPrefix.take (uLenOf C.cs + k)) =
      openingGrouped E C F vk inst ms polys chPrefix := by
  unfold openingGrouped
  simp only [identitiesOf_eq_of_ch_fields E vk F inst _ huser hx hβ hγ hθ htrash,
    linComOf_eq_of_ch hx hy, linEvalOf_eq_of_ch hy, queryPoly_eq_of_ch hx hy,
    huser, hθ, hβ, hγ, htrash, hy, hx]

private theorem openingGrouped_chPrefix_take_six_eq
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) (k : ℕ) (hk : 6 ≤ k) :
    openingGrouped E C F vk inst ms polys (chPrefix.take (uLenOf C.cs + k)) =
      openingGrouped E C F vk inst ms polys chPrefix := by
  obtain ⟨huser, hθ, hβ, hγ, htrash, hy, hx⟩ :=
    chOfPrefix_take_six C.cs chPrefix k hk
  exact openingGrouped_eq_of_ch_six E C F vk inst ms polys chPrefix k hk
    huser hθ hβ hγ htrash hy hx

private theorem openingGrouped_squeeze_prefix_eq
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys polys2 : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) (k L : ℕ)
    (hpolys : polys = polys2)
    (hLen : squeezeMsgPrefixLen vk F (uLenOf C.cs + k) = L)
    (hL : (commitReads vk F).length + (evalReads vk F).length ≤ L)
    (hk : 6 ≤ k) :
    openingGrouped E C F vk inst (squeezeMsgPrefix vk F (uLenOf C.cs + k) ms) polys2
        (chPrefix.take (uLenOf C.cs + k)) =
      openingGrouped E C F vk inst ms polys chPrefix := by
  have hms := openingGrouped_ms_take_eq E C F vk inst ms polys chPrefix L hL
  have hch := openingGrouped_chPrefix_take_six_eq E C F vk inst (ms.take L) polys chPrefix
    k hk
  calc
    openingGrouped E C F vk inst (squeezeMsgPrefix vk F (uLenOf C.cs + k) ms) polys2
        (chPrefix.take (uLenOf C.cs + k))
        = openingGrouped E C F vk inst (ms.take L) polys
            (chPrefix.take (uLenOf C.cs + k)) := by
          rw [squeezeMsgPrefix, hLen, ← hpolys]
    _ = openingGrouped E C F vk inst (ms.take L) polys chPrefix := hch
    _ = openingGrouped E C F vk inst ms polys chPrefix := hms

private theorem x1Bad_squeeze_prefix_eq
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys polys2 : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) (k L : ℕ)
    (hK : KeyOf (P := P) C F τ N vk)
    (hpolys : polys = polys2)
    (hLen : squeezeMsgPrefixLen vk F (uLenOf C.cs + k) = L)
    (hL : (commitReads vk F).length + (evalReads vk F).length ≤ L)
    (hk : 6 ≤ k) :
    x1Bad E C F vk inst (squeezeMsgPrefix vk F (uLenOf C.cs + k) ms) polys2
        (chPrefix.take (uLenOf C.cs + k)) =
      x1Bad E C F vk inst ms polys chPrefix := by
  have hΓ := openingGrouped_squeeze_prefix_eq E C F vk inst ms polys polys2 chPrefix k L
    hpolys hLen hL hk
  have hg1 := openingGuard1_openingGrouped E C F vk τ N inst
    (squeezeMsgPrefix vk F (uLenOf C.cs + k) ms) polys2
    (chPrefix.take (uLenOf C.cs + k)) hK
  have hg2 := openingGuard1_openingGrouped E C F vk τ N inst ms polys chPrefix hK
  unfold x1Bad
  dsimp only
  rw [dif_pos hg1, dif_pos hg2, hΓ]

private theorem x2Bad_squeeze_prefix_eq
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys polys2 : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) (k L : ℕ)
    (hK : KeyOf (P := P) C F τ N vk)
    (hpolys : polys = polys2)
    (hLen : squeezeMsgPrefixLen vk F (uLenOf C.cs + k) = L)
    (hL : (commitReads vk F).length + (evalReads vk F).length ≤ L)
    (hk : 7 ≤ k) :
    x2Bad E C F vk inst (squeezeMsgPrefix vk F (uLenOf C.cs + k) ms) polys2
        (chPrefix.take (uLenOf C.cs + k)) =
      x2Bad E C F vk inst ms polys chPrefix := by
  have hΓ := openingGrouped_squeeze_prefix_eq E C F vk inst ms polys polys2 chPrefix k L
    hpolys hLen hL (by omega)
  have hg1 := openingGrouped_m_le_qBound E C F vk τ N inst
    (squeezeMsgPrefix vk F (uLenOf C.cs + k) ms) polys2
    (chPrefix.take (uLenOf C.cs + k)) hK
  have hg2 := openingGrouped_m_le_qBound E C F vk τ N inst ms polys chPrefix hK
  have hx1 := chOfPrefix_take_x1 C.cs chPrefix k hk
  unfold x2Bad
  dsimp only
  rw [dif_pos hg1, dif_pos hg2, hΓ, hx1]

private theorem x3Bad_squeeze_prefix_eq
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys polys2 : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) (k L : ℕ)
    (hK : KeyOf (P := P) C F τ N vk)
    (hpolys : polys = polys2)
    (hdeg : ∀ i, (polys i).natDegree < N)
    (hLen : squeezeMsgPrefixLen vk F (uLenOf C.cs + k) = L)
    (hL : (commitReads vk F).length + (evalReads vk F).length ≤ L)
    (hk : 8 ≤ k) :
    x3Bad E C F vk N inst (squeezeMsgPrefix vk F (uLenOf C.cs + k) ms) polys2
        (chPrefix.take (uLenOf C.cs + k)) =
      x3Bad E C F vk N inst ms polys chPrefix := by
  have hΓ := openingGrouped_squeeze_prefix_eq E C F vk inst ms polys polys2 chPrefix k L
    hpolys hLen hL (by omega)
  have hdeg2 : ∀ i, (polys2 i).natDegree < N := fun i => by
    rw [← hpolys]; exact hdeg i
  have hg1 := openingGrouped_x3Guard E C F vk τ N inst
    (squeezeMsgPrefix vk F (uLenOf C.cs + k) ms) polys2
    (chPrefix.take (uLenOf C.cs + k)) hK hdeg2
  have hg2 := openingGrouped_x3Guard E C F vk τ N inst ms polys chPrefix hK hdeg
  have hx1 := chOfPrefix_take_x1 C.cs chPrefix k (by omega)
  have hx2 := chOfPrefix_take_x2 C.cs chPrefix k hk
  unfold x3Bad
  dsimp only
  rw [dif_pos hg1, dif_pos hg2, hΓ, hx1, hx2, ← hpolys]

private theorem x4Bad_squeeze_prefix_eq
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys polys2 : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) (k L : ℕ)
    (hK : KeyOf (P := P) C F τ N vk)
    (hpolys : polys = polys2)
    (hLen : squeezeMsgPrefixLen vk F (uLenOf C.cs + k) = L)
    (hL : (commitReads vk F).length + (evalReads vk F).length ≤ L)
    (hLq : (commitReads vk F).length + (evalReads vk F).length + 1 +
      pointSetCount vk F ≤ L)
    (hk : 9 ≤ k) :
    x4Bad E C F vk inst (squeezeMsgPrefix vk F (uLenOf C.cs + k) ms) polys2
        (chPrefix.take (uLenOf C.cs + k)) =
      x4Bad E C F vk inst ms polys chPrefix := by
  have hΓ := openingGrouped_squeeze_prefix_eq E C F vk inst ms polys polys2 chPrefix k L
    hpolys hLen hL (by omega)
  have hg1 := openingGrouped_m_le_qBound E C F vk τ N inst
    (squeezeMsgPrefix vk F (uLenOf C.cs + k) ms) polys2
    (chPrefix.take (uLenOf C.cs + k)) hK
  have hg2 := openingGrouped_m_le_qBound E C F vk τ N inst ms polys chPrefix hK
  have hx1 := chOfPrefix_take_x1 C.cs chPrefix k (by omega)
  have hx2 := chOfPrefix_take_x2 C.cs chPrefix k (by omega)
  have hx3 := chOfPrefix_take_x3 C.cs chPrefix k hk
  have hq := parse_qEvals_take vk F ms L hLq
  unfold x4Bad
  dsimp only
  rw [dif_pos hg1, dif_pos hg2, hΓ, hx1, hx2, hx3, squeezeMsgPrefix, hLen, hq, ← hpolys]
/-! ## The named challenges in `challengeList` -/

private theorem challengeList_eq_user_append (vk : VerifyingKey (Fr p) G₁)
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (hcs : vk.cs = C.cs) :
    challengeList vk ch =
      (userIdxOf C.cs).map (fun i => ch.user.getD i 0) ++
        [ch.θ, ch.β, ch.γ, ch.trash, ch.y, ch.x, ch.x1, ch.x2, ch.x3, ch.x4] := by
  simp [challengeList, userIdxOf, hcs]

private theorem challengeList_getElem_x1 (vk : VerifyingKey (Fr p) G₁)
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (hcs : vk.cs = C.cs) :
    (challengeList vk ch)[uLenOf C.cs + 6]? = some ch.x1 := by
  rw [challengeList_eq_user_append vk C ch hcs]
  rw [List.getElem?_append_right (by simp [uLenOf])]
  simp [uLenOf]

private theorem challengeList_getElem_x2 (vk : VerifyingKey (Fr p) G₁)
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (hcs : vk.cs = C.cs) :
    (challengeList vk ch)[uLenOf C.cs + 7]? = some ch.x2 := by
  rw [challengeList_eq_user_append vk C ch hcs]
  rw [List.getElem?_append_right (by simp [uLenOf])]
  simp [uLenOf]

private theorem challengeList_getElem_x3 (vk : VerifyingKey (Fr p) G₁)
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (hcs : vk.cs = C.cs) :
    (challengeList vk ch)[uLenOf C.cs + 8]? = some ch.x3 := by
  rw [challengeList_eq_user_append vk C ch hcs]
  rw [List.getElem?_append_right (by simp [uLenOf])]
  simp [uLenOf]

private theorem challengeList_getElem_x4 (vk : VerifyingKey (Fr p) G₁)
    (C : Circuit (Fr p)) (ch : Challenges (Fr p)) (hcs : vk.cs = C.cs) :
    (challengeList vk ch)[uLenOf C.cs + 9]? = some ch.x4 := by
  rw [challengeList_eq_user_append vk C ch hcs]
  rw [List.getElem?_append_right (by simp [uLenOf])]
  simp [uLenOf]

/-! ## Matching `openingErrPoly` with the residual of `opening_abs` -/

private theorem openingErrPoly_eq_residualOrCollision
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (pr : Abstract.Abs.Proof (Fr p) G₁)
    (V : Abs.Values (Fr p) G₁) (ch : Challenges (Fr p)) (chPrefix : List (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (polyOf : G₁ → Polynomial (Fr p))
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hpr : pr = Abstract.Abs.parse vk F ms)
    (hch : ch = chOfPrefix C.cs chPrefix)
    (hprefix : chPrefix = challengeList vk ch)
    (hPolyOf : polyOf = claimPoly V.queries
      (fun k => queryPoly C F vk ch polys V.ids.toList k)) :
    openingErrPoly E C F vk inst N ms polys ch =
      if h : ClaimInconsistent V.queries
          (fun k => queryPoly C F vk ch polys V.ids.toList k) then
        claimCollisionDiff V.queries
          (fun k => queryPoly C F vk ch polys V.ids.toList k) h
      else
        (Grouped.ofAbs V polyOf).residual
          (weight F E.field ch.x1) (weight F E.field ch.x4) ch.x2 ch.x3
          (fun i => pr.qEvals.getD i.1 0) (polys (idxFCom vk F))
          (pointPolyOf ms polys pr.pi) := by
  have hΓeq : Grouped.ofAbs V polyOf =
      openingGrouped E C F vk inst ms polys chPrefix := by
    rw [hPolyOf]
    exact groupedOfAbs_eq_openingGrouped E C F vk τ inst ms pr V ch chPrefix polys hA hpr hch
  rw [hch, hpr] at hA
  rw [hch] at hprefix
  let chC := chOfPrefix C.cs chPrefix
  have hA' : Abs.AcceptsZS E F vk τ chC inst (Abstract.Abs.parse vk F ms) V := hA
  have hlinCom : linComOf vk chC (Abstract.Abs.parse vk F ms) V.ids.toList = V.linCom := by
    rw [linComOf_eq_absLinComOf vk chC (Abstract.Abs.parse vk F ms) V.ids]
    exact hA'.linCom.symm
  have hlinEval : linEvalOf chC V.ids.toList = V.linEval := by
    rw [linEvalOf_toList]
    unfold Abs.linEvalOf
    exact hA'.linEval.symm
  have hclaims : Formulas.claimsOf vk F chC.x (Abstract.Abs.parse vk F ms) V.linCom V.linEval =
      some V.queries := hA'.queries
  have hclaims' : Formulas.claimsOf vk F chC.x (Abstract.Abs.parse vk F ms)
      (linComOf vk chC (Abstract.Abs.parse vk F ms) V.ids.toList)
      (linEvalOf chC V.ids.toList) = some V.queries := by
    rw [hlinCom, hlinEval]
    exact hclaims
  rw [hch, hpr]
  unfold openingErrPoly openingResidual
  dsimp only
  rw [← hprefix]
  have hids : Formulas.identitiesOf E.delta vk F inst (chOfPrefix C.cs chPrefix)
      (Abstract.Abs.parse vk F ms).evals = some V.ids.toList := by
    simpa [chC] using hA'.identities
  have hclaims'' : Formulas.claimsOf vk F (chOfPrefix C.cs chPrefix).x (Abstract.Abs.parse vk F ms)
      (linComOf vk (chOfPrefix C.cs chPrefix) (Abstract.Abs.parse vk F ms) V.ids.toList)
      (linEvalOf (chOfPrefix C.cs chPrefix) V.ids.toList) = some V.queries := by
    simpa [chC] using hclaims'
  simp only [hids, hclaims'']
  rw [← hΓeq]

private theorem openingErrPoly_eq_residual
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (pr : Abstract.Abs.Proof (Fr p) G₁)
    (V : Abs.Values (Fr p) G₁) (ch : Challenges (Fr p)) (chPrefix : List (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (polyOf : G₁ → Polynomial (Fr p))
    (fp wp : Polynomial (Fr p)) (x3raw : Fr p)
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hpr : pr = Abstract.Abs.parse vk F ms)
    (hch : ch = chOfPrefix C.cs chPrefix)
    (hprefix : chPrefix = challengeList vk ch)
    (hPolyOf : polyOf = claimPoly V.queries
      (fun k => queryPoly C F vk ch polys V.ids.toList k))
    (hNoCollision : ¬ ClaimInconsistent V.queries
      (fun k => queryPoly C F vk ch polys V.ids.toList k))
    (hfp : fp = polys (idxFCom vk F))
    (hwp : wp = pointPolyOf ms polys pr.pi)
    (hx3 : ch.x3 = x3Of F E.field x3raw) :
    openingErrPoly E C F vk inst N ms polys ch =
      (Grouped.ofAbs V polyOf).residual
        (weight F E.field ch.x1) (weight F E.field ch.x4) ch.x2
        (x3Of F E.field x3raw) (fun i => pr.qEvals.getD i.1 0) fp wp := by
  rw [openingErrPoly_eq_residualOrCollision E C F vk τ N inst ms pr V ch chPrefix polys polyOf
    hA hpr hch hprefix hPolyOf, dif_neg hNoCollision, hfp, hwp, hx3]

/-! ## Isolating the `pi` polynomial identification -/

/-- With the coefficient function `ρ.poly`, `pointPolyOf` is `msgPoly` (both pick the first
    point message carrying the point). -/
theorem pointPolyOf_eq_msgPoly {τ : Fr p} {N : ℕ} (ms : List (Msg (Fr p) G₁))
    (ρ : Reps (P := P) τ N ms) (Q : G₁) :
    pointPolyOf ms ρ.poly Q = msgPoly (P := P) ms ρ Q := rfl

/-- If `wp` and `pointPolyOf ms polys pr.pi` both commit to `pr.pi`, then they agree at `τ`;
    `commit_eq_iff` gives no more than this equality of evaluations.  The residual branch of
    `outcome_of_opening` therefore needs the stronger polynomial identification `hwp` explicitly. -/
theorem eval_eq_of_commit_eq_pointPolyOf {τ : Fr p} (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (pr : Abstract.Abs.Proof (Fr p) G₁)
    (wp : Polynomial (Fr p))
    (hpi : pr.pi = commit (P := P) τ wp)
    (hpoly : pr.pi = commit (P := P) τ (pointPolyOf ms polys pr.pi)) :
    wp.eval τ = (pointPolyOf ms polys pr.pi).eval τ := by
  apply (commit_eq_iff (P := P) τ wp (pointPolyOf ms polys pr.pi)).1
  rw [← hpi]
  exact hpoly

/-! ## The main wiring theorem -/

/-- **Opening dichotomy to `Outcome` for the concrete pending record.** Given an accepted
    zero-safe abstract verifier (`Abs.AcceptsZS`) at challenges `ch = chOfPrefix C.cs chPrefix`
    with `chPrefix = challengeList vk ch`, polynomials explaining the opening claims (`hExp`),
    explanations `fp`, `wp` of `pr.fCom`, `pr.pi` matching the polynomials read by
    `openingErrPoly` (`hfp`, `hwp`), the length `hqlen` of `pr.qEvals`, the squeezed `x3`
    relation `hx3`, and the transfer of true claims to `Circuit.Satisfied` (`hClaimsForms`),
    the three-way `Outcome` for `Layers.ofLayers (soundPending base)` follows.

    The four bad-set branches are lifted to `BadChallenge` at rounds `uLenOf C.cs + 6..9`.  The
    polynomial identities `hfp` and `hwp` are needed because `openingErrPoly` uses
    `polys (idxFCom vk F)` and `pointPolyOf ms polys pr.pi`, while `opening_abs` is stated with
    arbitrary `fp`, `wp`; in particular `commit_eq_iff` only compares `wp` and `pointPolyOf`
    at `τ`, not as polynomials. -/
theorem outcome_of_opening
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (ch : Challenges (Fr p))
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (pr : Abstract.Abs.Proof (Fr p) G₁)
    (ρ : Reps (P := P) τ N ms) (V : Abs.Values (Fr p) G₁) (chPrefix : List (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (polyOf : G₁ → Polynomial (Fr p))
    (fp wp : Polynomial (Fr p)) (x3raw : Fr p)
    (hK : KeyOf (P := P) C F τ N vk)
    (hcs : vk.cs = C.cs)
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hpr : pr = Abstract.Abs.parse vk F ms)
    (hch : ch = chOfPrefix C.cs chPrefix)
    (hprefix : chPrefix = challengeList vk ch)
    (hpolys : polys = ρ.poly)
    (hPolyOf : polyOf = claimPoly V.queries
      (fun k => queryPoly C F vk ch polys V.ids.toList k))
    (hNoCollision : ¬ ClaimInconsistent V.queries
      (fun k => queryPoly C F vk ch polys V.ids.toList k))
    (hExp : ExplainedAbs (P := P) τ N V.queries polyOf)
    (hf : pr.fCom = commit (P := P) τ fp)
    (hpi : pr.pi = commit (P := P) τ wp)
    (hfp : fp = polys (idxFCom vk F))
    (hwp : wp = pointPolyOf ms polys pr.pi)
    (hqlen : pr.qEvals.length = V.sets.length)
    (hx3 : ch.x3 = x3Of F E.field x3raw)
    (hClaimsForms : Grouped.ClaimsTrue (Grouped.ofAbs V polyOf) →
      C.Satisfied ch.user inst (extract (P := P) C τ N ms ρ)) :
    Outcome (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
        (P := P) base)) E C F vk τ N inst ms ρ ch := by
  classical
  have hΓeq : Grouped.ofAbs V polyOf =
      openingGrouped E C F vk inst ms polys chPrefix := by
    rw [hPolyOf]
    exact groupedOfAbs_eq_openingGrouped E C F vk τ inst ms pr V ch chPrefix polys hA hpr hch
  have hdeg : ∀ i, (polys i).natDegree < N := by
    intro i
    rw [hpolys]
    exact repsPoly_natDegree_lt (P := P) hK ρ i
  have hopen := Midfall.Security.Opening.opening_abs E F vk τ ch inst pr V hA x3raw hx3 N
    polyOf hExp fp wp hf hpi hqlen
  rcases hopen with hcl | h1 | h2 | h3 | h4 | hres
  · exact outcome_of_satisfied (Layers.ofLayers (soundPending base)) E C F vk τ N inst ms ρ ch
      (hClaimsForms hcl)
  · -- x1
    rw [hΓeq] at h1
    have hg1 := openingGuard1_openingGrouped E C F vk τ N inst ms polys chPrefix hK
    have hx1Bad : ch.x1 ∈ x1Bad E C F vk inst ms polys chPrefix := by
      unfold x1Bad
      dsimp only
      rw [dif_pos hg1]
      exact h1
    have hL6 := squeezeMsgPrefixLen_opening_6 vk F hcs hK.shape.trace.challengeSize
    have hbad1pre : ch.x1 ∈ x1Bad E C F vk inst
        (squeezeMsgPrefix vk F (uLenOf C.cs + 6) ms) ρ.poly
        ((challengeList vk ch).take (uLenOf C.cs + 6)) := by
      rw [← hprefix]
      rw [x1Bad_squeeze_prefix_eq E C F vk τ N inst ms polys ρ.poly chPrefix
        6 ((commitReads vk F).length + (evalReads vk F).length)
        hK hpolys hL6 le_rfl (by omega)]
      exact hx1Bad
    have hval := (mem_badSet_x1_iff E C F vk N inst
      (squeezeMsgPrefix vk F (uLenOf C.cs + 6) ms) ρ.poly
      ((challengeList vk ch).take (uLenOf C.cs + 6)) ch.x1 hcs).2 hbad1pre
    have hv := challengeList_getElem_x1 vk C ch hcs
    have hj : uLenOf C.cs + 6 < roundsC C := by unfold roundsC; omega
    exact outcome_of_badChallenge (Layers.ofLayers (soundPending base)) E C F vk τ N inst ms ρ
      ch (badChallenge_of_mem_badSet_sound base E C F vk τ N inst ms ρ ch
        (uLenOf C.cs + 6) ch.x1 hj hv hval)
  · -- x2
    rw [hΓeq] at h2
    have hM := openingGrouped_m_le_qBound E C F vk τ N inst ms polys chPrefix hK
    have hch1 : ch.x1 = (chOfPrefix C.cs chPrefix).x1 := by rw [hch]
    have hx2Bad : ch.x2 ∈ x2Bad E C F vk inst ms polys chPrefix := by
      unfold x2Bad
      dsimp only
      rw [dif_pos hM, ← hch1]
      exact h2
    have hL7 := squeezeMsgPrefixLen_opening_7 vk F hcs hK.shape.trace.challengeSize
    have hbad2pre : ch.x2 ∈ x2Bad E C F vk inst
        (squeezeMsgPrefix vk F (uLenOf C.cs + 7) ms) ρ.poly
        ((challengeList vk ch).take (uLenOf C.cs + 7)) := by
      rw [← hprefix]
      rw [x2Bad_squeeze_prefix_eq E C F vk τ N inst ms polys ρ.poly chPrefix
        7 ((commitReads vk F).length + (evalReads vk F).length)
        hK hpolys hL7 le_rfl (by omega)]
      exact hx2Bad
    have hval := (mem_badSet_x2_iff E C F vk N inst
      (squeezeMsgPrefix vk F (uLenOf C.cs + 7) ms) ρ.poly
      ((challengeList vk ch).take (uLenOf C.cs + 7)) ch.x2 hcs).2 hbad2pre
    have hv := challengeList_getElem_x2 vk C ch hcs
    have hj : uLenOf C.cs + 7 < roundsC C := by unfold roundsC; omega
    exact outcome_of_badChallenge (Layers.ofLayers (soundPending base)) E C F vk τ N inst ms ρ
      ch (badChallenge_of_mem_badSet_sound base E C F vk τ N inst ms ρ ch
        (uLenOf C.cs + 7) ch.x2 hj hv hval)
  · -- x3
    rw [hΓeq] at h3
    have hx3rawBad : x3raw ∈ (openingGrouped E C F vk inst ms polys chPrefix).bad3
        F E.field (weight F E.field ch.x1) ch.x2 (polys (idxFCom vk F)) := by
      simpa only [hfp] using h3
    have hx3cutBad : x3Of F E.field x3raw ∈ (openingGrouped E C F vk inst ms polys chPrefix).bad3
        F E.field (weight F E.field ch.x1) ch.x2 (polys (idxFCom vk F)) :=
      mem_bad3_x3Of (openingGrouped E C F vk inst ms polys chPrefix) F E.field
        (weight F E.field ch.x1) ch.x2 x3raw (polys (idxFCom vk F)) hx3rawBad
    rw [← hx3] at hx3cutBad
    have hg3 := openingGrouped_x3Guard E C F vk τ N inst ms polys chPrefix hK hdeg
    have hx3Bad : ch.x3 ∈ x3Bad E C F vk N inst ms polys chPrefix := by
      unfold x3Bad
      dsimp only
      rw [dif_pos hg3]
      have hch1 : ch.x1 = (chOfPrefix C.cs chPrefix).x1 := by rw [hch]
      have hch2 : ch.x2 = (chOfPrefix C.cs chPrefix).x2 := by rw [hch]
      rw [← hch1, ← hch2]
      exact hx3cutBad
    have hL8 := squeezeMsgPrefixLen_opening_8 vk F hcs hK.shape.trace.challengeSize
    have hbad3pre : ch.x3 ∈ x3Bad E C F vk N inst
        (squeezeMsgPrefix vk F (uLenOf C.cs + 8) ms) ρ.poly
        ((challengeList vk ch).take (uLenOf C.cs + 8)) := by
      rw [← hprefix]
      rw [x3Bad_squeeze_prefix_eq E C F vk τ N inst ms polys ρ.poly chPrefix
        8 ((commitReads vk F).length + (evalReads vk F).length + 1)
        hK hpolys hdeg hL8 (by omega) (by omega)]
      exact hx3Bad
    have hval := (mem_badSet_x3_iff E C F vk N inst
      (squeezeMsgPrefix vk F (uLenOf C.cs + 8) ms) ρ.poly
      ((challengeList vk ch).take (uLenOf C.cs + 8)) ch.x3 hcs).2 hbad3pre
    have hv := challengeList_getElem_x3 vk C ch hcs
    have hj : uLenOf C.cs + 8 < roundsC C := by unfold roundsC; omega
    exact outcome_of_badChallenge (Layers.ofLayers (soundPending base)) E C F vk τ N inst ms ρ
      ch (badChallenge_of_mem_badSet_sound base E C F vk τ N inst ms ρ ch
        (uLenOf C.cs + 8) ch.x3 hj hv hval)
  · -- x4
    rw [hΓeq] at h4
    have hM := openingGrouped_m_le_qBound E C F vk τ N inst ms polys chPrefix hK
    have hx4Bad : ch.x4 ∈ x4Bad E C F vk inst ms polys chPrefix := by
      unfold x4Bad
      dsimp only
      rw [dif_pos hM, ← hch, hx3, ← hpr, ← hfp]
      exact h4
    have hL9 := squeezeMsgPrefixLen_opening_9 vk F hcs hK.shape.trace.challengeSize
    have hbad4pre : ch.x4 ∈ x4Bad E C F vk inst
        (squeezeMsgPrefix vk F (uLenOf C.cs + 9) ms) ρ.poly
        ((challengeList vk ch).take (uLenOf C.cs + 9)) := by
      rw [← hprefix]
      rw [x4Bad_squeeze_prefix_eq E C F vk τ N inst ms polys ρ.poly chPrefix
        9
        ((commitReads vk F).length + (evalReads vk F).length + 1 + pointSetCount vk F)
        hK hpolys hL9 (by omega) le_rfl (by omega)]
      exact hx4Bad
    have hval := (mem_badSet_x4_iff E C F vk N inst
      (squeezeMsgPrefix vk F (uLenOf C.cs + 9) ms) ρ.poly
      ((challengeList vk ch).take (uLenOf C.cs + 9)) ch.x4 hcs).2 hbad4pre
    have hv := challengeList_getElem_x4 vk C ch hcs
    have hj : uLenOf C.cs + 9 < roundsC C := by unfold roundsC; omega
    exact outcome_of_badChallenge (Layers.ofLayers (soundPending base)) E C F vk τ N inst ms ρ
      ch (badChallenge_of_mem_badSet_sound base E C F vk τ N inst ms ρ ch
        (uLenOf C.cs + 9) ch.x4 hj hv hval)
  · -- residual
    dsimp only at hres
    have hErrEq := openingErrPoly_eq_residual E C F vk τ N inst ms pr V ch chPrefix
      polys polyOf fp wp x3raw hA hpr hch hprefix hPolyOf hNoCollision hfp hwp hx3
    have hErrPoly : openingErrPoly E C F vk inst N ms ρ.poly ch =
        (Grouped.ofAbs V polyOf).residual
          (weight F E.field ch.x1) (weight F E.field ch.x4) ch.x2
          (x3Of F E.field x3raw) (fun i => pr.qEvals.getD i.1 0) fp wp := by
      rw [← hpolys]
      exact hErrEq
    refine outcome_of_root (Layers.ofLayers (soundPending base)) E C F vk τ N inst ms ρ ch ?_
    refine ⟨?_, ?_⟩
    · intro h0
      apply hres.1
      rw [← hErrPoly]
      exact h0
    · simp only [Layers.ofLayers, soundPending]
      rw [hErrPoly]
      exact hres.2

/-- **The C32 collision branch.**  If two claims with one commitment have different assigned
    polynomials, their difference is a nonzero polynomial, independent of `τ`, with root `τ`.
    Hence the existing third disjunct of `Outcome` needs no polynomial-consistency hypothesis. -/
theorem outcome_of_claimCollision
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (ch : Challenges (Fr p))
    (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁)) (pr : Abstract.Abs.Proof (Fr p) G₁)
    (ρ : Reps (P := P) τ N ms) (V : Abs.Values (Fr p) G₁) (chPrefix : List (Fr p))
    (polys : ℕ → Polynomial (Fr p)) (polyOf : G₁ → Polynomial (Fr p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns)
    (hqLimbs : quotientLimbsC C F = quotientLimbs vk F)
    (hA : Abs.AcceptsZS E F vk τ ch inst pr V)
    (hpr : pr = Abstract.Abs.parse vk F ms)
    (hch : ch = chOfPrefix C.cs chPrefix)
    (hprefix : chPrefix = challengeList vk ch)
    (hpolys : polys = ρ.poly)
    (hPolyOf : polyOf = claimPoly V.queries
      (fun k => queryPoly C F vk ch polys V.ids.toList k))
    (hms : ms.map Msg.slot = schedule vk F)
    (hCollision : ClaimInconsistent V.queries
      (fun k => queryPoly C F vk ch polys V.ids.toList k)) :
    Outcome (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
        (P := P) base)) E C F vk τ N inst ms ρ ch := by
  classical
  subst polys
  let c := Classical.choice hCollision
  have hk := (queryPoly_spec (P := P) hK hfixSize hqLimbs hA ρ hms hpr c.k c.hk).2
  have hk' := (queryPoly_spec (P := P) hK hfixSize hqLimbs hA ρ hms hpr c.k' c.hk').2
  have hcom : commit (P := P) τ
      (queryPoly C F vk ch ρ.poly V.ids.toList c.k) =
      commit (P := P) τ (queryPoly C F vk ch ρ.poly V.ids.toList c.k') := by
    rw [← hk, ← hk']
    exact c.com
  have heval := (Opening.commit_eq_iff (P := P) τ _ _).1 hcom
  have hErrEq := openingErrPoly_eq_residualOrCollision E C F vk τ N inst ms pr V ch chPrefix
    ρ.poly polyOf hA hpr hch hprefix hPolyOf
  refine outcome_of_root (Layers.ofLayers (soundPending base)) E C F vk τ N inst ms ρ ch ?_
  constructor
  · simp only [Layers.ofLayers, soundPending]
    rw [hErrEq, dif_pos hCollision]
    simpa only [claimCollisionDiff, c] using sub_ne_zero.mpr c.polyNe
  · simp only [Layers.ofLayers, soundPending]
    rw [hErrEq, dif_pos hCollision]
    simpa only [claimCollisionDiff, c, Polynomial.eval_sub] using sub_eq_zero.mpr heval

end Midfall.Security.Assembly
