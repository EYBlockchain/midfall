import MidfallSecurity.Assembly.GameLaws
import MidfallSecurity.Assembly.Bad
import MidfallSecurity.Assembly.ChallengesRoundtrip
import MidfallSecurity.Assembly.X3Idem
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.ENNReal.BigOperators

/-!
# Assembly.KnowledgeSound: T4 and T4′ for the Reference protocol

This file supplies the concrete Reference game fields for T4 (`Statements.KnowledgeSound`)
and its plain corollary T4′ (`Statements.KnowledgeSoundPlain`).  The game is the counting
experiment of `Game/Experiment.lean`, instantiated at each setup secret `τ` with the
Reference protocol `refGameProtocolAt` of this file:

* the statement is the public inputs; the rounds are the `squeezeCount vk F` squeezes of the
  Reference chain, and each round bundle holds the messages absorbed before its squeeze (the
  final bundle holds the final message `π`);
* acceptance is layer A's zero-safe abstract verifier `Abs.AcceptsZS` at the abstract challenge
  record reconstructed from the raw chain challenges, together with the input-size, schedule,
  slot-shape and prefix-alignment facts the T3 assembly needs (`RefGameAccepts`);
* the algebraic explanations use the same `ValidCoeffs`/`coeffDiff` as `refProtocol`; the
  extractor is `refExtract`, the relation `Circuit.Satisfied` at the user challenges, the bad
  sets `Assembly.badSet`, and the error polynomial `openingErrPoly`.

The setup secret is part of the game (proposal C34): each secret's protocol accepts only at
its own secret, so the `Laws` record can be proved per key `vkOf τ` under `KeyOf ... τ`.
The game fields of the pending record (`ksExperiment`, `rootAdvantage`, `roundError`) are
concrete; no field is inherited from a parameter record.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000

noncomputable section

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Opening
open Midfall.Security.Vanishing Midfall.Security.Permutation Midfall.Security.Logup
open Midfall.Security.Game Polynomial Classical

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

/-! ## 1. Bundles per squeeze and the game acceptance -/

/-- The slots of protocol round `j` (a squeeze index): the chunk of the key's read schedule
    between the messages absorbed before squeeze `j - 1` and before squeeze `j`.  For `j` equal
    to the number of squeezes this is the final message `π`. -/
def refGameShape (vk : VerifyingKey (Fr p) G₁) (F : Features) (j : ℕ) : List WireSlot :=
  let hi := squeezeMsgPrefixLen vk F j
  let lo := if j = 0 then 0 else squeezeMsgPrefixLen vk F (j - 1)
  ((schedule vk F).take hi).drop lo

/-- The bounded string list of slices of a scheduled message list before squeeze `j`. -/
private def squeezePrefixLenGo : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | (k, s) :: rest, j, acc => if j < s then acc + k else squeezePrefixLenGo rest (j - s) (acc + k)

/-- **Acceptance of a Reference game run at setup secret `τ`.**  The raw challenges `ch` are
    the chain's digest reductions; `challengesOfList` converts them to the abstract record
    (including the `x3` cut).  The schedule, bundle-shape and prefix-alignment fields say that
    the protocol bundles are the slices of the scheduled message list absorbed before each
    squeeze.  The algebraic acceptance condition is layer A's zero-safe abstract verifier. -/
structure RefGameAccepts (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ) (τ : Fr p)
    (s : Array (Fr p)) (mss : List (RefBundle p G₁)) (ch : List (Fr p)) : Prop where
  /-- The public inputs fit the circuit. -/
  inputs_le : s.size ≤ C.n
  /-- Fewer than `2 ^ 31` public inputs (the Rust window). -/
  inputs_lt : s.size < 2 ^ 31
  /-- The flattened messages follow the key's read schedule. -/
  scheduled : (flatBundles mss).map Msg.slot = schedule vk F
  /-- Each protocol bundle has its prescribed slot shape. -/
  bundleShape : ∀ (j : ℕ) (hj : j < mss.length), mss[j].map Msg.slot = refGameShape vk F j
  /-- Each prefix of bundles is the scheduled message prefix before its squeeze. -/
  prefixAligned : ∀ j < squeezeCount vk F,
    flatBundles (mss.take (j + 1)) = squeezeMsgPrefix vk F j (flatBundles mss)
  /-- The raw challenge list is the chain's digest reduction for some hash function. -/
  chainHash : ∃ H : Hash, ch = chainFields (p := p) H ByteArray.empty
    (blocks E vk F s (flatBundles mss))
  /-- Layer A's zero-safe abstract verifier accepts at the indexed challenges. -/
  abstract : ∃ V : Abs.Values (Fr p) G₁,
    Abs.AcceptsZS E F vk τ (challengesOfList E F vk ch) s
      (Abs.parse vk F (flatBundles mss)) V

/-- The zero-safe abstract verifier acceptance at the key and secret `τ`. -/
def refAbsAccepts (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ) (shape : ℕ → List WireSlot)
    (τ : Fr p) (s : Array (Fr p)) (mss : List (RefBundle p G₁)) (ch : List (Fr p)) : Prop :=
  RefGameAccepts E F vk C N τ s mss ch

/-- **The Reference game protocol at a fixed key `vk` and round shape**, with acceptance
    predicate `accepts`.  This is `refProtocol` with the bad sets and error polynomial of
    `Assembly.badSet`/`openingErrPoly` written directly (no layer record parameter), and the
    shape `refGameShape vk F`. -/
def refGameProtocol (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ)
    (τ0 : Fr p) : Game.ChainProtocol (Fr p) where
  S := Array (Fr p)
  M := RefBundle p G₁
  Shape := List WireSlot
  slots := fun m => m.map Msg.slot
  shape := refGameShape vk F
  X := RefCoeffs p
  W := Assignment (Fr p)
  k := squeezeCount vk F
  block := refBlock E vk
  init := frToInputBE vk.transcriptRepr
  accepts := fun τ s mss ch => τ = τ0 ∧ RefGameAccepts E F vk C N τ0 s mss ch
  extract := refExtract C
  rel := fun s ch w => C.Satisfied (challengesOfList E F vk ch).user s w
  bad := fun j s mss ess ch =>
    badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N s j (flatBundles mss) (polyEnv ess)
      ((Midfall.Security.challengeList vk
        (challengesOfList E F vk ch)).take j)
  errPoly := fun s mss ess ch =>
    openingErrPoly (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk s N (flatBundles mss) (polyEnv ess) (challengesOfList E F vk ch)
  valid := fun τ m e => ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e
  diff := fun _ e e' => coeffDiff e e'

@[simp] theorem refGameProtocol_accepts_self (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ) (τ0 : Fr p)
    (s : Array (Fr p)) (mss : List (RefBundle p G₁)) (ch : List (Fr p)) :
    (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ0).accepts τ0 s mss ch ↔
      RefGameAccepts E F vk C N τ0 s mss ch := by
  simp [refGameProtocol]

@[simp] theorem refGameProtocol_accepts_of_ne (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ) (τ0 τ : Fr p)
    (s : Array (Fr p)) (mss : List (RefBundle p G₁)) (ch : List (Fr p)) (hne : τ ≠ τ0) :
    ¬ (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ0).accepts τ s mss ch := by
  simp [refGameProtocol, hne]

@[simp] theorem refGameProtocol_bad (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ) (τ0 : Fr p)
    (j : ℕ) (s : Array (Fr p)) (mss : List (RefBundle p G₁)) (ess : List (RefCoeffs p))
    (ch : List (Fr p)) :
    (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ0).bad j s mss ess ch =
      badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E C F vk N s j (flatBundles mss) (polyEnv ess)
        ((Midfall.Security.challengeList vk
          (challengesOfList E F vk ch)).take j) := rfl

@[simp] theorem refGameProtocol_block (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ) (τ0 : Fr p)
    (j : ℕ) (s : Array (Fr p)) (m : RefBundle p G₁) :
    (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ0).block j s m = refBlock E vk j s m := rfl

@[simp] theorem refGameProtocol_init (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ) (τ0 : Fr p) :
    (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ0).init = frToInputBE vk.transcriptRepr := rfl

/-! ## 2. Prefix lengths of the chain at the named challenges -/

/-- The recursive walk of `squeezeMsgPrefixLen`, named for the arithmetic lemmas. -/
private def ksSqGo : List (ℕ × ℕ) → ℕ → ℕ → ℕ
  | [], _, acc => acc
  | (k, s) :: rest, j, acc => if j < s then acc + k else ksSqGo rest (j - s) (acc + k)

private theorem squeezeMsgPrefixLen_eq_ksSqGo (vk : VerifyingKey (Fr p) G₁) (F : Features) (j : ℕ) :
    squeezeMsgPrefixLen vk F j = ksSqGo (Abstract.rounds vk F) j 0 := by
  unfold squeezeMsgPrefixLen
  have h : ∀ (l : List (ℕ × ℕ)) (j acc : ℕ),
      squeezeMsgPrefixLen.go l j acc = ksSqGo l j acc := by
    intro l
    induction l with
    | nil => intro j acc; rfl
    | cons r rest ih =>
      intro j acc
      obtain ⟨k, s⟩ := r
      simp only [squeezeMsgPrefixLen.go, ksSqGo]
      split_ifs
      · rfl
      · exact ih _ _
  exact h _ _ _

/-- The nine fixed rounds of `Abstract.rounds` after the phases. -/
private def ksFixedRounds (vk : VerifyingKey (Fr p) G₁) (F : Features) : List (ℕ × ℕ) :=
  [(0, 1), (vk.cs.lookups.size, 2),
   (permSets vk + ((helperCounts vk).map (· + 1)).sum, 1),
   (vk.cs.trashcans.size, 1), (quotientLimbs vk F, 1),
   ((evalReads vk F).length, 2), (1, 1), (pointSetCount vk F, 1), (1, 0)]

private theorem ks_rounds_eq_phases_fixed (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    Abstract.rounds vk F =
      (vk.cs.phases.map fun ph => ((phaseColumns vk.cs ph).length, phaseChallenges vk.cs ph)) ++
        ksFixedRounds vk F := rfl

private theorem ksSqGo_phase (pr tail : List (ℕ × ℕ)) (nU j acc : ℕ)
    (hs : (pr.map Prod.snd).sum = nU) :
    ksSqGo (pr ++ tail) (nU + j) acc = ksSqGo tail j (acc + (pr.map Prod.fst).sum) := by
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
    simp only [ksSqGo, hnot, ite_false]
    have hsub : nU + j - s = (rest.map Prod.snd).sum + j := by omega
    rw [hsub, ih ((rest.map Prod.snd).sum) j (acc + k) (by omega)]
    congr 1
    omega

private theorem ksSqGo_fixed_0 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    ksSqGo (ksFixedRounds vk F) 0 acc = acc := by
  simp [ksFixedRounds, ksSqGo]

private theorem ksSqGo_fixed_1 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    ksSqGo (ksFixedRounds vk F) 1 acc = acc + vk.cs.lookups.size := by
  simp [ksFixedRounds, ksSqGo]

private theorem ksSqGo_fixed_2 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    ksSqGo (ksFixedRounds vk F) 2 acc = acc + vk.cs.lookups.size := by
  simp [ksFixedRounds, ksSqGo]

private theorem ksSqGo_fixed_3 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    ksSqGo (ksFixedRounds vk F) 3 acc = acc + (vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum)) := by
  simp only [ksFixedRounds, ksSqGo]
  norm_num
  omega

private theorem ksSqGo_fixed_4 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    ksSqGo (ksFixedRounds vk F) 4 acc = acc + (vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum)) + vk.cs.trashcans.size := by
  simp only [ksFixedRounds, ksSqGo]
  norm_num
  omega

private theorem ksSqGo_fixed_5 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    ksSqGo (ksFixedRounds vk F) 5 acc = acc + (vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F) := by
  simp only [ksFixedRounds, ksSqGo]
  norm_num
  omega

private theorem ksSqGo_fixed_6 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    ksSqGo (ksFixedRounds vk F) 6 acc = acc + (vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F) + (evalReads vk F).length := by
  simp only [ksFixedRounds, ksSqGo]
  norm_num
  omega

private theorem ksSqGo_fixed_7 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    ksSqGo (ksFixedRounds vk F) 7 acc = acc + (vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F) + (evalReads vk F).length := by
  simp only [ksFixedRounds, ksSqGo]
  norm_num
  omega

private theorem ksSqGo_fixed_8 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    ksSqGo (ksFixedRounds vk F) 8 acc = acc + (vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F) + (evalReads vk F).length + 1 := by
  simp only [ksFixedRounds, ksSqGo]
  norm_num
  omega

private theorem ksSqGo_fixed_9 (vk : VerifyingKey (Fr p) G₁) (F : Features) (acc : ℕ) :
    ksSqGo (ksFixedRounds vk F) 9 acc = acc + (vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F) + (evalReads vk F).length + 1 + pointSetCount vk F := by
  simp only [ksFixedRounds, ksSqGo]
  norm_num
  omega

/-- `(commitReads vk F).length = prefixCount vk F`. -/
private theorem ks_commitReads_length_prefixCount (vk : VerifyingKey (Fr p) G₁) (F : Features) :
    (commitReads vk F).length = prefixCount vk F := by
  simp only [commitReads, prefixCount, advicePhaseCounts, List.length_append, List.length_flatMap,
    List.length_replicate, List.length_cons, List.length_nil, List.map_map, Function.comp_def]

/-- The arithmetic backbone of the prefix-length lemmas at the nine named rounds: the message
    prefix before the challenge with offset `k` from the user-challenge count. -/
private theorem ks_squeezeMsgPrefixLen_offset
    (vk : VerifyingKey (Fr p) G₁) (F : Features) {C : Circuit (Fr p)}
    (hcs : vk.cs = C.cs) (hs : vk.cs.challengePhase.size = vk.cs.numChallenges)
    {k : ℕ} (hk9 : k ≤ 9) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + k) =
      (advicePhaseCounts vk.cs).sum +
        (if k ≤ 0 then 0 else
          if k ≤ 2 then vk.cs.lookups.size else
            if k = 3 then vk.cs.lookups.size +
              (permSets vk + ((helperCounts vk).map (· + 1)).sum)
            else if k = 4 then vk.cs.lookups.size +
              (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size
            else if k ≤ 5 then vk.cs.lookups.size +
              (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
              quotientLimbs vk F
            else (vk.cs.lookups.size +
              (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
              quotientLimbs vk F) + (evalReads vk F).length +
              (if k ≤ 7 then 0 else if k = 8 then 1 else 1 + pointSetCount vk F)) := by
  have hU := uLenOf_eq_sum_phaseChallenges' vk.cs hs
  let pr : List (ℕ × ℕ) := List.map (fun ph => ((phaseColumns vk.cs ph).length,
    phaseChallenges vk.cs ph)) vk.cs.phases
  have hpr : (pr.map Prod.snd).sum = (List.map (fun ph => phaseChallenges vk.cs ph)
      vk.cs.phases).sum := by
    simp [pr, List.map_map, Function.comp_def]
  have hprfst : (pr.map Prod.fst).sum =
      (List.map (fun ph => (phaseColumns vk.cs ph).length) vk.cs.phases).sum := by
    simp [pr, List.map_map, Function.comp_def]
  have hadv : (List.map (fun ph => (phaseColumns vk.cs ph).length) vk.cs.phases).sum =
      (advicePhaseCounts vk.cs).sum := by
    simp [advicePhaseCounts, List.map_map, Function.comp_def]
  rw [squeezeMsgPrefixLen_eq_ksSqGo, ks_rounds_eq_phases_fixed]
  have h := ksSqGo_phase pr (ksFixedRounds vk F)
    ((List.map (fun ph => phaseChallenges vk.cs ph) vk.cs.phases).sum) k 0 hpr
  have hu : uLenOf C.cs = (List.map (fun ph => phaseChallenges vk.cs ph) vk.cs.phases).sum := by
    rw [← hcs]
    exact hU
  rw [hu, h, hprfst, zero_add, ← hadv]
  -- evaluate the fixed-round walk at `k ≤ 9`
  have hcalc : ∀ k : ℕ, k ≤ 9 →
      ksSqGo (ksFixedRounds vk F) k
          ((List.map (fun ph => (phaseColumns vk.cs ph).length) vk.cs.phases).sum) =
        ((List.map (fun ph => (phaseColumns vk.cs ph).length) vk.cs.phases).sum) +
          (if k ≤ 0 then 0 else
            if k ≤ 2 then vk.cs.lookups.size else
              if k = 3 then vk.cs.lookups.size +
                (permSets vk + ((helperCounts vk).map (· + 1)).sum)
              else if k = 4 then vk.cs.lookups.size +
                (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size
              else if k ≤ 5 then vk.cs.lookups.size +
                (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
                quotientLimbs vk F
              else (vk.cs.lookups.size +
                (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
                quotientLimbs vk F) + (evalReads vk F).length +
                (if k ≤ 7 then 0 else if k = 8 then 1 else 1 + pointSetCount vk F)) := by
    intro k hk
    interval_cases k <;>
      simp [ksSqGo_fixed_0, ksSqGo_fixed_1, ksSqGo_fixed_2, ksSqGo_fixed_3,
        ksSqGo_fixed_4, ksSqGo_fixed_5, ksSqGo_fixed_6, ksSqGo_fixed_7,
        ksSqGo_fixed_8, ksSqGo_fixed_9] <;> omega
  exact hcalc k hk9

/-- Named-round prefix lengths in the form used by the bad-set congruence proofs. -/
private theorem ks_squeezeMsgPrefixLen_0 (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {C : Circuit (Fr p)} (hcs : vk.cs = C.cs)
    (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs) = (advicePhaseCounts vk.cs).sum := by
  simpa using ks_squeezeMsgPrefixLen_offset vk F hcs hs (k := 0) (by decide)

private theorem ks_squeezeMsgPrefixLen_1 (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {C : Circuit (Fr p)} (hcs : vk.cs = C.cs)
    (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + 1) =
      (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size := by
  simpa using ks_squeezeMsgPrefixLen_offset vk F hcs hs (k := 1) (by decide)

private theorem ks_squeezeMsgPrefixLen_2 (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {C : Circuit (Fr p)} (hcs : vk.cs = C.cs)
    (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + 2) =
      (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size := by
  simpa using ks_squeezeMsgPrefixLen_offset vk F hcs hs (k := 2) (by decide)

private theorem ks_squeezeMsgPrefixLen_3 (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {C : Circuit (Fr p)} (hcs : vk.cs = C.cs)
    (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + 3) =
      (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size +
        (permSets vk + ((helperCounts vk).map (· + 1)).sum) := by
  have h := ks_squeezeMsgPrefixLen_offset vk F hcs hs (k := 3) (by decide)
  rw [h]
  norm_num
  omega

private theorem ks_squeezeMsgPrefixLen_4 (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {C : Circuit (Fr p)} (hcs : vk.cs = C.cs)
    (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + 4) =
      (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size +
        (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size := by
  have h := ks_squeezeMsgPrefixLen_offset vk F hcs hs (k := 4) (by decide)
  rw [h]
  norm_num
  omega

private theorem ks_squeezeMsgPrefixLen_5 (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {C : Circuit (Fr p)} (hcs : vk.cs = C.cs)
    (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + 5) =
      (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size +
        (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
        quotientLimbs vk F := by
  have h := ks_squeezeMsgPrefixLen_offset vk F hcs hs (k := 5) (by decide)
  rw [h]
  norm_num
  omega

private theorem ks_sum_map_succ (l : List ℕ) :
    (l.map (fun x => x + 1)).sum = l.sum + l.length := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]; omega

private theorem ks_squeezeMsgPrefixLen_6 (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {C : Circuit (Fr p)} (hcs : vk.cs = C.cs)
    (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + 6) =
      (commitReads vk F).length + (evalReads vk F).length := by
  have := ks_squeezeMsgPrefixLen_offset vk F hcs hs (k := 6) (by decide)
  have hc : (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F = (commitReads vk F).length := by
    rw [ks_commitReads_length_prefixCount]
    unfold prefixCount
    omega
  rw [this]
  norm_num
  simp only [← ks_sum_map_succ (helperCounts vk)]
  omega

private theorem ks_squeezeMsgPrefixLen_7 (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {C : Circuit (Fr p)} (hcs : vk.cs = C.cs)
    (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + 7) =
      (commitReads vk F).length + (evalReads vk F).length := by
  have := ks_squeezeMsgPrefixLen_offset vk F hcs hs (k := 7) (by decide)
  have hc : (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F = (commitReads vk F).length := by
    rw [ks_commitReads_length_prefixCount]
    unfold prefixCount
    omega
  rw [this]
  norm_num
  simp only [← ks_sum_map_succ (helperCounts vk)]
  omega

private theorem ks_squeezeMsgPrefixLen_8 (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {C : Circuit (Fr p)} (hcs : vk.cs = C.cs)
    (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + 8) =
      (commitReads vk F).length + (evalReads vk F).length + 1 := by
  have := ks_squeezeMsgPrefixLen_offset vk F hcs hs (k := 8) (by decide)
  have hc : (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F = (commitReads vk F).length := by
    rw [ks_commitReads_length_prefixCount]
    unfold prefixCount
    omega
  rw [this]
  norm_num
  simp only [← ks_sum_map_succ (helperCounts vk)]
  omega

private theorem ks_squeezeMsgPrefixLen_9 (vk : VerifyingKey (Fr p) G₁) (F : Features)
    {C : Circuit (Fr p)} (hcs : vk.cs = C.cs)
    (hs : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    squeezeMsgPrefixLen vk F (uLenOf C.cs + 9) =
      (commitReads vk F).length + (evalReads vk F).length + 1 + pointSetCount vk F := by
  have := ks_squeezeMsgPrefixLen_offset vk F hcs hs (k := 9) (by decide)
  have hc : (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F = (commitReads vk F).length := by
    rw [ks_commitReads_length_prefixCount]
    unfold prefixCount
    omega
  rw [this]
  norm_num
  simp only [← ks_sum_map_succ (helperCounts vk)]
  omega

/-! ## 3. Bad-set congruence under agreement on a message prefix -/

/-- The bound on message indices read by the identity list (all commitments except the limbs). -/
private def flatBound (C : Circuit (Fr p)) : ℕ :=
  nAdvC C + C.cs.lookups.size + permSetsC C +
    ((helperCountsC C).map (· + 1)).sum + C.cs.trashcans.size

private lemma flatBound_le_nCommitC (C : Circuit (Fr p)) (F : Features) :
    flatBound C ≤ nCommitC C F := by
  unfold flatBound nCommitC
  omega

private lemma nAdvC_le_flatBound (C : Circuit (Fr p)) : nAdvC C ≤ flatBound C := by
  unfold flatBound
  omega

private lemma circDeg_eq_csDegree {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    circDeg C = vk.csDegree := by
  unfold circDeg
  rw [← hK.cs, hK.degree]

private lemma permSetsC_eq_permSets {C : Circuit (Fr p)} {F : Features} {τ : Fr p} {N : ℕ}
    {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    permSetsC C = permSets vk := by
  unfold permSetsC permSets
  rw [hK.cs, circDeg_eq_csDegree hK]

private lemma helperCountsC_eq_helperCounts {C : Circuit (Fr p)} {F : Features} {τ : Fr p}
    {N : ℕ} {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    helperCountsC C = helperCounts vk := by
  unfold helperCountsC helperCounts
  rw [hK.cs, circDeg_eq_csDegree hK]

private lemma nAdvC_eq_adviceCommitOrder_length (C : Circuit (Fr p)) :
    nAdvC C = (adviceCommitOrder C.cs).length := rfl

private lemma advicePhaseCounts_sum_eq_adviceCommitOrder_length (cs : ConstraintSystem (Fr p)) :
    (advicePhaseCounts cs).sum = (adviceCommitOrder cs).length := by
  simp only [advicePhaseCounts, adviceCommitOrder, phaseColumns, List.length_flatMap]

private lemma nCommitC_eq_commitReads_length {C : Circuit (Fr p)} {F : Features} {τ : Fr p}
    {N : ℕ} {vk : VerifyingKey (Fr p) G₁} (hK : KeyOf (P := P) C F τ N vk) :
    nCommitC C F = (commitReads vk F).length := by
  rw [commitReads_length_prefixCount]
  unfold nCommitC prefixCount
  rw [nAdvC_eq_adviceCommitOrder_length C, ← hK.cs,
    advicePhaseCounts_sum_eq_adviceCommitOrder_length vk.cs,
    permSetsC_eq_permSets hK, helperCountsC_eq_helperCounts hK,
    quotientLimbsC_eq_of_keyOf hK]

private lemma advicePos_lt_nAdvC_of_cs {C : Circuit (Fr p)} {c j : ℕ}
    (h : advicePos C.cs c = some j) : j < nAdvC C := by
  rw [advicePos] at h
  have := List.idxOf?_eq_some_iff.mp h
  change j < (adviceCommitOrder C.cs).length
  exact this.1

private lemma sum_take_map_succ_lt_getD (l : List ℕ) {i j : ℕ} (hi : i < l.length)
    (hj : j < l.getD i 0) :
    ((l.take i).map (· + 1)).sum + j < (l.map (· + 1)).sum := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.map_cons,
        List.sum_cons, List.getD_cons_zero] at hj ⊢
      omega
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ] at hj ⊢
      have hi' : i < t.length := by simpa using hi
      have := ih hi' hj
      omega

private lemma sum_take_map_succ_add_getD_lt (l : List ℕ) {i : ℕ} (hi : i < l.length) :
    ((l.take i).map (· + 1)).sum + l.getD i 0 < (l.map (· + 1)).sum := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a t ih =>
    cases i with
    | zero =>
      simp only [List.take_zero, List.map_nil, List.sum_nil, zero_add, List.map_cons,
        List.sum_cons, List.getD_cons_zero]
      omega
    | succ i =>
      simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getD_cons_succ] at hi ⊢
      have hi' : i < t.length := by simpa using hi
      have := ih hi'
      omega

private lemma idxLookupMC_lt_flatBound (C : Circuit (Fr p)) {l : ℕ}
    (hl : l < C.cs.lookups.size) : idxLookupMC C l < flatBound C := by
  unfold idxLookupMC flatBound
  omega

private lemma idxPermProdC_lt_flatBound (C : Circuit (Fr p)) {i : ℕ}
    (hi : i < permSetsC C) : idxPermProdC C i < flatBound C := by
  unfold idxPermProdC flatBound
  omega

private lemma idxLookupHelperC_lt_flatBound (C : Circuit (Fr p)) {l j : ℕ}
    (hl : l < C.cs.lookups.size) (hj : j < (helperCountsC C).getD l 0) :
    idxLookupHelperC C l j < flatBound C := by
  unfold idxLookupHelperC idxLookupBaseC flatBound
  have hlen : l < (helperCountsC C).length := by
    unfold helperCountsC
    simpa using hl
  have hsum := sum_take_map_succ_lt_getD (helperCountsC C) hlen hj
  omega

private lemma idxLookupAccC_lt_flatBound (C : Circuit (Fr p)) {l : ℕ}
    (hl : l < C.cs.lookups.size) : idxLookupAccC C l < flatBound C := by
  unfold idxLookupAccC idxLookupBaseC flatBound
  have hlen : l < (helperCountsC C).length := by
    unfold helperCountsC
    simpa using hl
  have hsum := sum_take_map_succ_add_getD_lt (helperCountsC C) hlen
  omega

private lemma idxTrashC_lt_flatBound (C : Circuit (Fr p)) {i : ℕ}
    (hi : i < C.cs.trashcans.size) : idxTrashC C i < flatBound C := by
  unfold idxTrashC flatBound
  omega

private lemma idxLimbC_lt_nCommitC (C : Circuit (Fr p)) (F : Features) {i : ℕ}
    (hi : i < quotientLimbsC C F) : idxLimbC C F i < nCommitC C F := by
  unfold idxLimbC nCommitC
  omega

private lemma idxFCom_eq (C : Circuit (Fr p)) (F : Features)
    {vk : VerifyingKey (Fr p) G₁} {τ : Fr p} {N : ℕ}
    (hK : KeyOf (P := P) C F τ N vk) :
    idxFCom vk F = nCommitC C F + (evalReads vk F).length := by
  unfold idxFCom
  rw [nCommitC_eq_commitReads_length hK]

private lemma advicePolyOf_congr {C : Circuit (Fr p)} {polys polys' : ℕ → Polynomial (Fr p)}
    (h : ∀ i < nAdvC C, polys i = polys' i) :
    advicePolyOf C.cs polys = advicePolyOf C.cs polys' := by
  funext c
  unfold advicePolyOf
  cases hpos : advicePos C.cs c with
  | none => rfl
  | some j =>
    simp only [hpos]
    exact h j (advicePos_lt_nAdvC_of_cs hpos)

private lemma envOf_congr {C : Circuit (Fr p)} {inst : Array (Fr p)}
    {polys polys' : ℕ → Polynomial (Fr p)} {chPrefix : List (Fr p)}
    (h : ∀ i < nAdvC C, polys i = polys' i) :
    envOf C inst polys chPrefix = envOf C inst polys' chPrefix := by
  unfold envOf
  rw [advicePolyOf_congr h]

private lemma thetaBad_congr (env : PolyEnv (Fr p)) (C : Circuit (Fr p)) :
    thetaBad env C = thetaBad env C := rfl

private lemma permBetaBad_congr (env env' : PolyEnv (Fr p)) (C : Circuit (Fr p))
    (henv : env = env') : permBetaBad env C = permBetaBad env' C := by
  rw [henv]

private lemma permGammaBad_congr (env env' : PolyEnv (Fr p)) (C : Circuit (Fr p)) (β : Fr p)
    (henv : env = env') : permGammaBad env C β = permGammaBad env' C β := by
  rw [henv]

private lemma badTrashAll_congr (env env' : PolyEnv (Fr p)) (cs : ConstraintSystem (Fr p))
    (n : ℕ) (henv : env = env') : badTrashAll env cs n = badTrashAll env' cs n := by
  rw [henv]

private def lookupBound (C : Circuit (Fr p)) : ℕ := nAdvC C + C.cs.lookups.size

private lemma lookupBound_le_flatBound (C : Circuit (Fr p)) : lookupBound C ≤ flatBound C := by
  unfold lookupBound flatBound
  omega

private lemma idxLookupMC_lt_lookupBound (C : Circuit (Fr p)) {l : ℕ}
    (hl : l < C.cs.lookups.size) : idxLookupMC C l < lookupBound C := by
  unfold idxLookupMC lookupBound
  omega

private lemma logupBetaBad_congr {C : Circuit (Fr p)} {θ : Fr p}
    {env env' : PolyEnv (Fr p)} {polys polys' : ℕ → Polynomial (Fr p)}
    (henv : env = env')
    (h : ∀ i < lookupBound C, polys i = polys' i) :
    logupBetaBad env C θ polys = logupBetaBad env' C θ polys' := by
  subst henv
  unfold logupBetaBad
  apply Set.iUnion_congr
  intro l
  dsimp only
  have hm : polys (idxLookupMC C l.1) = polys' (idxLookupMC C l.1) :=
    h _ (idxLookupMC_lt_lookupBound C l.2)
  simp only [hm]

private lemma betaBad_congr (env env' : PolyEnv (Fr p)) (C : Circuit (Fr p)) (θ : Fr p)
    (polys polys' : ℕ → Polynomial (Fr p)) (henv : env = env')
    (h : ∀ i < lookupBound C, polys i = polys' i) :
    betaBad env C θ polys = betaBad env' C θ polys' := by
  unfold betaBad
  rw [permBetaBad_congr env env' C henv, logupBetaBad_congr henv h]

private lemma permIdentitiesC_congr {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    {env : PolyEnv (Fr p)} {polys polys' : ℕ → Polynomial (Fr p)} {ch : Challenges (Fr p)}
    (h : ∀ i < flatBound C, polys i = polys' i) :
    permIdentitiesC env C polys ch = permIdentitiesC env C polys' ch := by
  unfold permIdentitiesC
  by_cases hK0 : permSetsC C = 0
  · simp [Permutation.permIdentities, hK0, permPolysC]
  · have hpos : 0 < permSetsC C := Nat.pos_of_ne_zero hK0
    have hz : ∀ a < permSetsC C,
        polys (idxPermProdC C a) = polys' (idxPermProdC C a) :=
      fun a ha => h _ (idxPermProdC_lt_flatBound C ha)
    simp only [Permutation.permIdentities, if_neg hK0]
    have h1 : [Permutation.idStart C.ω C.n (permPolysC env C polys),
        Permutation.idLast C.ω C.n C.blinding (permSetsC C) (permPolysC env C polys)] =
        [Permutation.idStart C.ω C.n (permPolysC env C polys'),
         Permutation.idLast C.ω C.n C.blinding (permSetsC C) (permPolysC env C polys')] := by
      unfold Permutation.idStart Permutation.idLast
      simp only [permPolysC]
      rw [hz 0 hpos, hz (permSetsC C - 1) (by omega)]
    have h2 : (List.range (permSetsC C - 1)).map
          (fun i => Permutation.idLink C.ω C.n C.blinding (permPolysC env C polys) (i + 1)) =
        (List.range (permSetsC C - 1)).map
          (fun i => Permutation.idLink C.ω C.n C.blinding (permPolysC env C polys') (i + 1)) := by
      apply List.map_congr_left
      intro i hi
      rw [List.mem_range] at hi
      unfold Permutation.idLink
      simp only [permPolysC]
      rw [hz (i + 1) (by omega), hz (i + 1 - 1) (by omega)]
    have h3 : (List.range (permSetsC C)).map
          (fun a => Permutation.idProduct C.ω C.δ C.n C.blinding (circDeg C - 2) ch.β ch.γ
            (permPolysC env C polys) a) =
        (List.range (permSetsC C)).map
          (fun a => Permutation.idProduct C.ω C.δ C.n C.blinding (circDeg C - 2) ch.β ch.γ
            (permPolysC env C polys') a) := by
      apply List.map_congr_left
      intro a ha
      rw [List.mem_range] at ha
      unfold Permutation.idProduct
      simp only [permPolysC]
      rw [hz a ha]
    rw [h1, h2, h3]

private lemma lookupIdentitiesC_congr {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    {env : PolyEnv (Fr p)} {polys polys' : ℕ → Polynomial (Fr p)} {ch : Challenges (Fr p)}
    (h : ∀ i < flatBound C, polys i = polys' i) :
    lookupIdentitiesC env C polys ch = lookupIdentitiesC env C polys' ch := by
  unfold lookupIdentitiesC
  apply List.flatMap_congr
  intro l _
  dsimp only
  cases hch : (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) with
  | error _ => rfl
  | ok cl =>
    simp only [hch]
    have hL : l.1 < C.cs.lookups.size := l.2
    have hM := h (idxLookupMC C l.1) (idxLookupMC_lt_flatBound C hL)
    have hA := h (idxLookupAccC C l.1) (idxLookupAccC_lt_flatBound C hL)
    have hH : (List.ofFn fun j : Fin cl.numChunks =>
          polys (idxLookupHelperC C l.1 j.1)) =
        (List.ofFn fun j : Fin cl.numChunks =>
          polys' (idxLookupHelperC C l.1 j.1)) := by
      rw [List.ofFn_inj]
      funext j
      apply h
      apply idxLookupHelperC_lt_flatBound C hL
      have hj := j.2
      have hcount : cl.numChunks = (helperCountsC C).getD l.1 0 := by
        have hget : (helperCountsC C).getD l.1 0 =
            helperCount (circDeg C) (C.cs.lookups[l.1]'l.2) := by
          unfold helperCountsC
          simp [List.getD_eq_getElem?_getD, l.2]
        rw [hget]
        unfold helperCount
        rw [hch]
      exact lt_of_lt_of_eq j.2 hcount
    simp only [hA, hM, hH]

private lemma trashIdentitiesC_congr {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    {env : PolyEnv (Fr p)} {polys polys' : ℕ → Polynomial (Fr p)} {r : Fr p}
    (h : ∀ i < flatBound C, polys i = polys' i) :
    trashIdentitiesC env C polys r = trashIdentitiesC env C polys' r := by
  unfold trashIdentitiesC
  congr 1
  funext i
  apply h
  apply idxTrashC_lt_flatBound C
  exact i.2

private lemma flatIdentities_congr {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    {env env' : PolyEnv (Fr p)} {polys polys' : ℕ → Polynomial (Fr p)} {ch : Challenges (Fr p)}
    (henv : env = env') (h : ∀ i < flatBound C, polys i = polys' i) :
    flatIdentities env C polys ch = flatIdentities env' C polys' ch := by
  subst henv
  unfold flatIdentities
  rw [permIdentitiesC_congr hK h, lookupIdentitiesC_congr hK h,
    trashIdentitiesC_congr hK h]

private lemma yBad_congr {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    {env env' : PolyEnv (Fr p)} {polys polys' : ℕ → Polynomial (Fr p)} {ch : Challenges (Fr p)}
    (henv : env = env') (h : ∀ i < flatBound C, polys i = polys' i) :
    yBad env C polys ch = yBad env' C polys' ch := by
  unfold yBad
  rw [flatIdentities_congr hK henv h, henv]

private lemma limbPolys_congr {C : Circuit (Fr p)} {F : Features}
    {polys polys' : ℕ → Polynomial (Fr p)}
    (h : ∀ i < nCommitC C F, polys i = polys' i) :
    limbPolys C F polys = limbPolys C F polys' := by
  funext i
  unfold limbPolys
  apply h
  exact idxLimbC_lt_nCommitC C F i.2

private lemma xBad_congr {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    {env env' : PolyEnv (Fr p)} {polys polys' : ℕ → Polynomial (Fr p)} {ch : Challenges (Fr p)}
    (henv : env = env') (h : ∀ i < nCommitC C F, polys i = polys' i) :
    xBad env C F N polys ch = xBad env' C F N polys' ch := by
  unfold xBad
  have hf : ∀ i < flatBound C, polys i = polys' i :=
    fun i hi => h i (lt_of_lt_of_le hi (flatBound_le_nCommitC C F))
  have hI := flatIdentities_congr (ch := ch) hK henv hf
  have hL := limbPolys_congr (C := C) (F := F) h
  rw [hI, hL, henv]


/-! ## 4. Congruence of the opening grouping -/

private def slotPolyBound (C : Circuit (Fr p)) : CommitSlot → Prop
  | .advice _ _ => True
  | .instance_ _ _ => True
  | .permProduct _ i => i < permSetsC C
  | .lookupM _ l => l < C.cs.lookups.size
  | .lookupHelper _ l j => l < C.cs.lookups.size ∧ j < (helperCountsC C).getD l 0
  | .lookupAcc _ l => l < C.cs.lookups.size
  | .trash _ i => i < C.cs.trashcans.size
  | .fixed _ => True
  | .sigma _ => True
  | .anon _ => True

private lemma mem_zip_range_iff {α : Type} [OfNat α 0] {n : ℕ} {l : List α} {i : ℕ} {a : α} :
    (i, a) ∈ List.zip (List.range n) l ↔ i < n ∧ i < l.length ∧ a = l.getD i 0 := by
  constructor
  · intro h
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp h
    have hmin : k < min n l.length := by simpa using hk
    have hkn : k < n := lt_of_lt_of_le hmin (Nat.min_le_left _ _)
    have hkl : k < l.length := lt_of_lt_of_le hmin (Nat.min_le_right _ _)
    have hkn' : k < (List.range n).length := by simpa using hkn
    have hz := List.getElem_zip (l := List.range n) (l' := l) (i := k) (h := hk)
    have hpair : (((List.range n)[k]'hkn'), l[k]'hkl) = (i, a) := by
      rw [← hz, hget]
    have h1 : ((List.range n)[k]'hkn') = k := by simp
    rw [h1] at hpair
    obtain ⟨hik, hak⟩ := Prod.mk.injEq _ _ _ _ |>.mp hpair
    subst i
    refine ⟨hkn, hkl, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkl]
    exact hak.symm
  · rintro ⟨hin, hil, rfl⟩
    rw [List.mem_iff_getElem]
    refine ⟨i, ?_, ?_⟩
    · have hlen : (List.zip (List.range n) l).length = min n l.length := by
        rw [List.length_zip, List.length_range]
      rw [hlen]
      exact lt_min hin hil
    · simp only [List.getElem_zip, List.getElem_range]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]
      rfl

private lemma mem_drop_one_reverse_range_iff {i k : ℕ} :
    i ∈ List.drop 1 (List.range k).reverse ↔ i + 1 < k := by
  cases k with
  | zero => simp
  | succ k =>
      rw [List.range_succ]
      simp [List.reverse_append, List.mem_range]

private lemma queryShape_mem_slot_bounds {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk) :
    ∀ q ∈ queryShape vk F, ∀ slot, q.1 = some slot → slotPolyBound C slot := by
  intro q hq slot hslot
  rcases q with ⟨qslot, rot⟩
  simp only at hslot
  subst hslot
  have h := hq
  unfold queryShape at h
  simp only [List.mem_append] at h
  rcases h with hAB | h8
  · rcases hAB with hABC | h7
    · rcases hABC with hABCD | h6
      · rcases hABCD with hABCDE | h5
        · rcases hABCDE with hABCDEF | h4
          · rcases hABCDEF with hABCDEFG | h3
            · rcases hABCDEFG with h1 | h2
              · rw [List.mem_map] at h1
                obtain ⟨a, _, hpair⟩ := h1
                simp only [Prod.mk.injEq, Option.some.injEq] at hpair
                rcases hpair with ⟨hslot, -⟩
                cases hslot
                simp [slotPolyBound]
              · rw [List.mem_map] at h2
                obtain ⟨a, _, hpair⟩ := h2
                simp only [Prod.mk.injEq, Option.some.injEq] at hpair
                rcases hpair with ⟨hslot, -⟩
                cases hslot
                simp [slotPolyBound]
            · unfold permShape at h3
              rw [List.mem_append] at h3
              rcases h3 with h3a | h3b
              · rw [List.mem_flatMap] at h3a
                obtain ⟨i, hi, hmem⟩ := h3a
                rw [List.mem_range] at hi
                simp only [List.mem_cons, List.mem_nil_iff, Prod.mk.injEq,
                  Option.some.injEq, or_false, false_or] at hmem
                rcases hmem with ⟨hslot, -⟩ | ⟨hslot, -⟩
                · cases hslot
                  simp only [slotPolyBound, permSetsC_eq_permSets hK]
                  exact hi
                · cases hslot
                  simp only [slotPolyBound, permSetsC_eq_permSets hK]
                  exact hi
              · rw [List.mem_map] at h3b
                obtain ⟨i, hi, hpair⟩ := h3b
                have hilt : i < permSets vk :=
                  List.mem_range.mp (List.mem_reverse.mp (List.mem_of_mem_drop hi))
                simp only [Prod.mk.injEq, Option.some.injEq] at hpair
                rcases hpair with ⟨hslot, -⟩
                cases hslot
                simp only [slotPolyBound, permSetsC_eq_permSets hK]
                exact hilt
          · rw [List.mem_flatMap] at h4
            obtain ⟨e, he, hq⟩ := h4
            obtain ⟨helt, _, hget⟩ := mem_zip_range_iff.mp he
            simp only [lookupShape, List.mem_append, List.mem_map, List.mem_range,
              List.mem_cons, List.mem_nil_iff, Prod.mk.injEq, Option.some.injEq,
              or_false, false_or] at hq
            rcases hq with hL | hR
            · rcases hL with hM | hHelp
              · rcases hM with ⟨hslot, -⟩
                cases hslot
                simp only [slotPolyBound]
                rw [← hK.cs]
                exact helt
              · rcases hHelp with ⟨j, hj, hslot, -⟩
                cases hslot
                simp only [slotPolyBound]
                rw [← hK.cs]
                constructor
                · exact helt
                · simp only [helperCountsC_eq_helperCounts hK]
                  rw [← hget]
                  exact hj
            · rcases hR with hAccCur | hAccNext
              · rcases hAccCur with ⟨hslot, -⟩
                cases hslot
                simp only [slotPolyBound]
                rw [← hK.cs]
                exact helt
              · rcases hAccNext with ⟨hslot, -⟩
                cases hslot
                simp only [slotPolyBound]
                rw [← hK.cs]
                exact helt
        · rw [List.mem_map] at h5
          obtain ⟨i, hi, hpair⟩ := h5
          rw [List.mem_range] at hi
          simp only [Prod.mk.injEq, Option.some.injEq] at hpair
          rcases hpair with ⟨hslot, -⟩
          cases hslot
          simp only [slotPolyBound]
          rw [← hK.cs]
          exact hi
      · rw [List.mem_map] at h6
        obtain ⟨a, _, hpair⟩ := h6
        simp only [Prod.mk.injEq, Option.some.injEq] at hpair
        rcases hpair with ⟨hslot, -⟩
        cases hslot
        simp [slotPolyBound]
    · rw [List.mem_map] at h7
      obtain ⟨i, _, hpair⟩ := h7
      simp only [Prod.mk.injEq, Option.some.injEq] at hpair
      rcases hpair with ⟨hslot, -⟩
      cases hslot
      simp [slotPolyBound]
  · simp at h8

private lemma polyAtSlot_congr {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    {polys polys' : ℕ → Polynomial (Fr p)}
    (h : ∀ i < nCommitC C F, polys i = polys' i) {slot : CommitSlot}
    (hslot : ∃ rot, (some slot, rot) ∈ queryShape vk F) :
    polyAtSlot C vk polys slot = polyAtSlot C vk polys' slot := by
  rcases hslot with ⟨rot, hrot⟩
  have hb := queryShape_mem_slot_bounds hK (some slot, rot) hrot slot rfl
  cases slot with
  | advice proof col =>
      have hadv : ∀ i < nAdvC C, polys i = polys' i := fun i hi =>
        h i (lt_of_lt_of_le hi (le_trans (nAdvC_le_flatBound C)
          (flatBound_le_nCommitC C F)))
      have hp := advicePolyOf_congr (C := C) hadv
      by_cases hz : proof = 0
      · subst hz
        simp only [polyAtSlot, if_true, hK.cs]
        rw [hp]
      · simp [polyAtSlot, hz]
  | instance_ proof col => simp [polyAtSlot]
  | permProduct proof i =>
      by_cases hp : proof = 0
      · subst hp
        simp only [polyAtSlot, if_true]
        have hlt := lt_of_lt_of_le (idxPermProdC_lt_flatBound C hb)
          (flatBound_le_nCommitC C F)
        exact h _ hlt
      · simp [polyAtSlot, hp]
  | lookupM proof l =>
      by_cases hp : proof = 0
      · subst hp
        simp only [polyAtSlot, if_true]
        have hlt := lt_of_lt_of_le (idxLookupMC_lt_flatBound C hb)
          (flatBound_le_nCommitC C F)
        exact h _ hlt
      · simp [polyAtSlot, hp]
  | lookupHelper proof l j =>
      by_cases hp : proof = 0
      · subst hp
        simp only [polyAtSlot, if_true]
        have hlt := lt_of_lt_of_le (idxLookupHelperC_lt_flatBound C hb.1 hb.2)
          (flatBound_le_nCommitC C F)
        exact h _ hlt
      · simp [polyAtSlot, hp]
  | lookupAcc proof l =>
      by_cases hp : proof = 0
      · subst hp
        simp only [polyAtSlot, if_true]
        have hlt := lt_of_lt_of_le (idxLookupAccC_lt_flatBound C hb)
          (flatBound_le_nCommitC C F)
        exact h _ hlt
      · simp [polyAtSlot, hp]
  | trash proof i =>
      by_cases hp : proof = 0
      · subst hp
        simp only [polyAtSlot, if_true]
        have hlt := lt_of_lt_of_le (idxTrashC_lt_flatBound C hb)
          (flatBound_le_nCommitC C F)
        exact h _ hlt
      · simp [polyAtSlot, hp]
  | fixed col => simp [polyAtSlot]
  | sigma i => simp [polyAtSlot]
  | anon i => simp [polyAtSlot]

private lemma getD_mem_of_ne {α : Type} {l : List α} {k : ℕ} {d x : α}
    (h : l.getD k d = x) (hne : x ≠ d) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hk : l[k]? with
  | none =>
      simp [hk] at h
      exact absurd h.symm hne
  | some y =>
      rw [hk] at h
      have : x = y := h.symm
      subst this
      exact List.mem_of_getElem? hk

private lemma linPolyOf_congr (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (ch : Challenges (Fr p))
    {polys polys' : ℕ → Polynomial (Fr p)}
    (h : ∀ i < nCommitC C F, polys i = polys' i) (ids : List (Option ℕ × Fr p)) :
    linPolyOf C F vk ch polys ids = linPolyOf C F vk ch polys' ids := by
  unfold linPolyOf
  dsimp only
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  rw [h _ (idxLimbC_lt_nCommitC C F (List.mem_range.mp hi))]

private lemma queryPoly_congr {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    {polys polys' : ℕ → Polynomial (Fr p)}
    (h : ∀ i < nCommitC C F, polys i = polys' i) (ch : Challenges (Fr p))
    (ids : List (Option ℕ × Fr p)) (k : ℕ) :
    queryPoly C F vk ch polys ids k = queryPoly C F vk ch polys' ids k := by
  unfold queryPoly
  cases hq : (queryShape vk F).getD k (none, Rotation.cur) with
  | mk so rot =>
    cases so with
    | none => exact linPolyOf_congr C F vk ch h ids
    | some slot =>
        have hne : ((some slot, rot) : QueryShape) ≠ (none, Rotation.cur) := by simp
        have hmem : (some slot, rot) ∈ queryShape vk F :=
          getD_mem_of_ne (l := queryShape vk F) (k := k) (d := (none, Rotation.cur))
            (x := (some slot, rot)) hq hne
        exact polyAtSlot_congr hK h ⟨rot, hmem⟩

private lemma ks_openingGrouped_congr {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    (E : VerifierEnv p G₁ G₂ Gₜ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) {polys polys' : ℕ → Polynomial (Fr p)}
    {chPrefix : List (Fr p)}
    (h : ∀ i < nCommitC C F, polys i = polys' i) :
    openingGrouped E C F vk inst ms polys chPrefix =
      openingGrouped E C F vk inst ms polys' chPrefix := by
  unfold openingGrouped
  dsimp only
  split
  · rfl
  · rename_i ids hids
    split
    · rfl
    · rename_i claims hclaims
      split
      · rfl
      · rename_i sets hsets
        have hfun : (fun k => queryPoly C F vk (chOfPrefix C.cs chPrefix) polys ids k) =
            (fun k => queryPoly C F vk (chOfPrefix C.cs chPrefix) polys' ids k) := by
          funext k
          exact queryPoly_congr hK h (chOfPrefix C.cs chPrefix) ids k
        rw [hfun]

private lemma x1Bad_congr {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    (E : VerifierEnv p G₁ G₂ Gₜ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) {polys polys' : ℕ → Polynomial (Fr p)}
    {chPrefix : List (Fr p)} (h : ∀ i < nCommitC C F, polys i = polys' i) :
    x1Bad E C F vk inst ms polys chPrefix = x1Bad E C F vk inst ms polys' chPrefix := by
  unfold x1Bad
  dsimp only
  rw [ks_openingGrouped_congr hK E inst ms h]

private lemma x2Bad_congr {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    (E : VerifierEnv p G₁ G₂ Gₜ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) {polys polys' : ℕ → Polynomial (Fr p)}
    {chPrefix : List (Fr p)} (h : ∀ i < nCommitC C F, polys i = polys' i) :
    x2Bad E C F vk inst ms polys chPrefix = x2Bad E C F vk inst ms polys' chPrefix := by
  unfold x2Bad
  dsimp only
  rw [ks_openingGrouped_congr hK E inst ms h]

private lemma x3Bad_congr {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    (E : VerifierEnv p G₁ G₂ Gₜ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) {polys polys' : ℕ → Polynomial (Fr p)}
    {chPrefix : List (Fr p)} (h : ∀ i < nCommitC C F, polys i = polys' i)
    (hF : polys (idxFCom vk F) = polys' (idxFCom vk F)) :
    x3Bad E C F vk N inst ms polys chPrefix = x3Bad E C F vk N inst ms polys' chPrefix := by
  unfold x3Bad
  dsimp only
  rw [ks_openingGrouped_congr hK E inst ms h, hF]

private lemma x4Bad_congr {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    (E : VerifierEnv p G₁ G₂ Gₜ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) {polys polys' : ℕ → Polynomial (Fr p)}
    {chPrefix : List (Fr p)} (h : ∀ i < nCommitC C F, polys i = polys' i)
    (hF : polys (idxFCom vk F) = polys' (idxFCom vk F)) :
    x4Bad E C F vk inst ms polys chPrefix = x4Bad E C F vk inst ms polys' chPrefix := by
  unfold x4Bad
  dsimp only
  rw [ks_openingGrouped_congr hK E inst ms h, hF]


/-! ## 5. Prefix invariance of the bad sets -/

private lemma badSet_congr_of_prefix {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    (E : VerifierEnv p G₁ G₂ Gₜ) (inst : Array (Fr p)) (j : ℕ) (hj : j < roundsC C)
    (ms : List (Msg (Fr p) G₁))
    (hmslen : ms.length = squeezeMsgPrefixLen vk F j)
    (polys polys' : ℕ → Polynomial (Fr p))
    (h : ∀ i < ms.length, polys i = polys' i) (chPrefix : List (Fr p)) :
    badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E C F vk N inst j ms polys chPrefix =
      badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E C F vk N inst j ms polys' chPrefix := by
  have hcs := hK.cs
  have hs := hK.shape.trace.challengeSize
  have hagree : ∀ {L : ℕ}, squeezeMsgPrefixLen vk F j = L →
      ∀ i < L, polys i = polys' i := by
    intro L hL i hi
    apply h i
    rw [hmslen, hL]
    exact hi
  have hAdvEq : nAdvC C = (advicePhaseCounts vk.cs).sum := by
    rw [nAdvC_eq_adviceCommitOrder_length C, ← hcs,
      advicePhaseCounts_sum_eq_adviceCommitOrder_length vk.cs]
  have hFlatEq : flatBound C = (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size := by
    unfold flatBound
    rw [hAdvEq, ← hcs, permSetsC_eq_permSets hK, helperCountsC_eq_helperCounts hK]
    omega
  have hCommitEq : nCommitC C F = (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size +
      (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size +
      quotientLimbs vk F := by
    unfold nCommitC
    rw [hAdvEq, ← hcs, permSetsC_eq_permSets hK, helperCountsC_eq_helperCounts hK,
      quotientLimbsC_eq_of_keyOf hK]
    omega
  unfold badSet
  simp only [if_pos hcs]
  by_cases h0 : j = uLenOf C.cs
  · simp only [if_pos h0]
    have hT := hagree (L := (advicePhaseCounts vk.cs).sum) (by rw [h0]; exact ks_squeezeMsgPrefixLen_0 vk F hcs hs)
    have hAdv : ∀ i < nAdvC C, polys i = polys' i := by
      intro i hi
      apply hT i
      rw [hAdvEq] at hi
      exact hi
    have henv := envOf_congr (C := C) (inst := inst) (chPrefix := chPrefix) hAdv
    rw [henv]
  · simp only [if_neg h0]
    by_cases h1 : j = uLenOf C.cs + 1
    · simp only [if_pos h1]
      have hT := hagree (L := (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size) (by rw [h1]; exact ks_squeezeMsgPrefixLen_1 vk F hcs hs)
      have hLookEq : lookupBound C = (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size := by
        unfold lookupBound
        rw [hAdvEq, ← hcs]
      have hAdv : ∀ i < nAdvC C, polys i = polys' i := by
        intro i hi
        apply hT i
        rw [hAdvEq] at hi
        omega
      have hLook : ∀ i < lookupBound C, polys i = polys' i := by
        intro i hi
        apply hT i
        rwa [hLookEq] at hi
      have henv := envOf_congr (C := C) (inst := inst) (chPrefix := chPrefix) hAdv
      exact betaBad_congr _ _ C _ polys polys' henv hLook
    · simp only [if_neg h1]
      by_cases h2 : j = uLenOf C.cs + 2
      · simp only [if_pos h2]
        have hT := hagree (L := (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size) (by rw [h2]; exact ks_squeezeMsgPrefixLen_2 vk F hcs hs)
        have hAdv : ∀ i < nAdvC C, polys i = polys' i := by
          intro i hi
          apply hT i
          rw [hAdvEq] at hi
          omega
        have henv := envOf_congr (C := C) (inst := inst) (chPrefix := chPrefix) hAdv
        rw [henv]
      · simp only [if_neg h2]
        by_cases h3 : j = uLenOf C.cs + 3
        · simp only [if_pos h3]
          have hT := hagree (L := (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size + (permSets vk + ((helperCounts vk).map (· + 1)).sum)) (by rw [h3]; exact ks_squeezeMsgPrefixLen_3 vk F hcs hs)
          have hAdv : ∀ i < nAdvC C, polys i = polys' i := by
            intro i hi
            apply hT i
            rw [hAdvEq] at hi
            omega
          have henv := envOf_congr (C := C) (inst := inst) (chPrefix := chPrefix) hAdv
          rw [henv]
        · simp only [if_neg h3]
          by_cases h4 : j = uLenOf C.cs + 4
          · simp only [if_pos h4]
            have hT := hagree (L := (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size + (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size) (by rw [h4]; exact ks_squeezeMsgPrefixLen_4 vk F hcs hs)
            have hFlat : ∀ i < flatBound C, polys i = polys' i := by
              intro i hi
              apply hT i
              rwa [hFlatEq] at hi
            have hAdv : ∀ i < nAdvC C, polys i = polys' i := fun i hi =>
              hFlat i (lt_of_lt_of_le hi (nAdvC_le_flatBound C))
            have henv := envOf_congr (C := C) (inst := inst) (chPrefix := chPrefix) hAdv
            exact yBad_congr hK henv hFlat
          · simp only [if_neg h4]
            by_cases h5 : j = uLenOf C.cs + 5
            · simp only [if_pos h5]
              have hT := hagree (L := (advicePhaseCounts vk.cs).sum + vk.cs.lookups.size + (permSets vk + ((helperCounts vk).map (· + 1)).sum) + vk.cs.trashcans.size + quotientLimbs vk F) (by rw [h5]; exact ks_squeezeMsgPrefixLen_5 vk F hcs hs)
              have hCommit : ∀ i < nCommitC C F, polys i = polys' i := by
                intro i hi
                apply hT i
                rwa [hCommitEq] at hi
              have hAdv : ∀ i < nAdvC C, polys i = polys' i := fun i hi =>
                hCommit i (lt_of_lt_of_le hi
                  (le_trans (nAdvC_le_flatBound C) (flatBound_le_nCommitC C F)))
              have henv := envOf_congr (C := C) (inst := inst) (chPrefix := chPrefix) hAdv
              exact xBad_congr hK henv hCommit
            · simp only [if_neg h5]
              by_cases h6 : j = uLenOf C.cs + 6
              · simp only [if_pos h6]
                have hT := hagree (L := (commitReads vk F).length + (evalReads vk F).length) (by rw [h6]; exact ks_squeezeMsgPrefixLen_6 vk F hcs hs)
                have hCommit : ∀ i < nCommitC C F, polys i = polys' i := by
                  intro i hi
                  apply hT i
                  rw [nCommitC_eq_commitReads_length hK] at hi
                  omega
                exact x1Bad_congr hK E inst ms hCommit
              · simp only [if_neg h6]
                by_cases h7 : j = uLenOf C.cs + 7
                · simp only [if_pos h7]
                  have hT := hagree (L := (commitReads vk F).length + (evalReads vk F).length) (by rw [h7]; exact ks_squeezeMsgPrefixLen_7 vk F hcs hs)
                  have hCommit : ∀ i < nCommitC C F, polys i = polys' i := by
                    intro i hi
                    apply hT i
                    rw [nCommitC_eq_commitReads_length hK] at hi
                    omega
                  exact x2Bad_congr hK E inst ms hCommit
                · simp only [if_neg h7]
                  by_cases h8 : j = uLenOf C.cs + 8
                  · simp only [if_pos h8]
                    have hT := hagree (L := (commitReads vk F).length + (evalReads vk F).length + 1) (by rw [h8]; exact ks_squeezeMsgPrefixLen_8 vk F hcs hs)
                    have hCommit : ∀ i < nCommitC C F, polys i = polys' i := by
                      intro i hi
                      apply hT i
                      rw [nCommitC_eq_commitReads_length hK] at hi
                      omega
                    have hF : polys (idxFCom vk F) = polys' (idxFCom vk F) := by
                      apply h
                      rw [hmslen]
                      rw [h8]
                      rw [ks_squeezeMsgPrefixLen_8 vk F hcs hs]
                      rw [idxFCom_eq C F hK]
                      rw [nCommitC_eq_commitReads_length hK]
                      omega
                    exact x3Bad_congr hK E inst ms hCommit hF
                  · simp only [if_neg h8]
                    by_cases h9 : j = uLenOf C.cs + 9
                    · simp only [if_pos h9]
                      have hT := hagree (L := (commitReads vk F).length + (evalReads vk F).length + 1 + pointSetCount vk F) (by rw [h9]; exact ks_squeezeMsgPrefixLen_9 vk F hcs hs)
                      have hCommit : ∀ i < nCommitC C F, polys i = polys' i := by
                        intro i hi
                        apply hT i
                        rw [nCommitC_eq_commitReads_length hK] at hi
                        omega
                      have hF : polys (idxFCom vk F) = polys' (idxFCom vk F) := by
                        apply h
                        rw [hmslen]
                        rw [h9]
                        rw [ks_squeezeMsgPrefixLen_9 vk F hcs hs]
                        rw [idxFCom_eq C F hK]
                        rw [nCommitC_eq_commitReads_length hK]
                        omega
                      exact x4Bad_congr hK E inst ms hCommit hF
                    · simp only [if_neg h9]


/-! ## 6. Prefix agreement of the game bad sets -/

private def namedList (ch : Challenges (Fr p)) : List (Fr p) :=
  [ch.θ, ch.β, ch.γ, ch.trash, ch.y, ch.x, ch.x1, ch.x2, ch.x3, ch.x4]

private lemma challengeList_eq_named (vk : VerifyingKey (Fr p) G₁) (ch : Challenges (Fr p)) :
    Midfall.Security.challengeList vk ch =
      (userIdxOf vk.cs).map (fun i => ch.user.getD i 0) ++ namedList ch := by
  rfl

private lemma getD_drop_eq (l : List (Fr p)) (a b : ℕ) :
    (l.drop a).getD b 0 = l.getD (a + b) 0 := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

private lemma getD_take_eq (l : List (Fr p)) (n i : ℕ) :
    (l.take n).getD i 0 = if i < n then l.getD i 0 else 0 := by
  by_cases h : i < n
  · simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_take, h]

private lemma uLenOf_eq_sum_challenges (vk : VerifyingKey (Fr p) G₁)
    (hsize : vk.cs.challengePhase.size = vk.cs.numChallenges) :
    uLenOf vk.cs = (vk.cs.phases.map (phaseChallenges vk.cs)).sum := by
  have h := uLenOf_eq_sum_phaseChallenges' vk.cs hsize
  exact h

private lemma namedList_challengesOfList_take (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁)
    (hsize : vk.cs.challengePhase.size = vk.cs.numChallenges)
    (ch : List (Fr p)) (j k : ℕ) (hjk : j = uLenOf vk.cs + k) (hk : k ≤ 10) :
    (namedList (challengesOfList E F vk (ch.take j))).take k =
      (namedList (challengesOfList E F vk ch)).take k := by
  have hu := uLenOf_eq_sum_challenges vk hsize
  subst hjk
  interval_cases k <;>
    simp [namedList, challengesOfList, hu, getD_drop_eq, getD_take_eq]

private lemma challengeList_take_prefix (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁)
    (hsize : vk.cs.challengePhase.size = vk.cs.numChallenges)
    (ch : List (Fr p)) (j : ℕ)
    (hj1 : uLenOf vk.cs ≤ j) (hj2 : j ≤ uLenOf vk.cs + 10) :
    (Midfall.Security.challengeList vk
        (challengesOfList E F vk (ch.take j))).take j =
      (Midfall.Security.challengeList vk (challengesOfList E F vk ch)).take j := by
  let k := j - uLenOf vk.cs
  have hjk : j = uLenOf vk.cs + k := by omega
  have hk : k ≤ 10 := by omega
  have huser : (challengesOfList E F vk (ch.take j)).user =
      (challengesOfList E F vk ch).user := by
    unfold challengesOfList
    dsimp only
    have htake : (ch.take j).take (vk.cs.phases.map (phaseChallenges vk.cs)).sum =
        ch.take (vk.cs.phases.map (phaseChallenges vk.cs)).sum := by
      rw [List.take_take, min_eq_left]
      rw [← uLenOf_eq_sum_challenges vk hsize]
      exact hj1
    rw [htake]
  rw [challengeList_eq_named vk (challengesOfList E F vk (ch.take j)),
    challengeList_eq_named vk (challengesOfList E F vk ch), huser]
  let U : List (Fr p) :=
    (userIdxOf vk.cs).map fun i => (challengesOfList E F vk ch).user.getD i 0
  have hUlen : U.length = uLenOf vk.cs := by
    simp [U, uLenOf]
  let NA := namedList (challengesOfList E F vk (ch.take j))
  let NB := namedList (challengesOfList E F vk ch)
  have hTA : NA.take k = NB.take k :=
    namedList_challengesOfList_take E F vk hsize ch j k hjk hk
  change (U ++ NA).take j = (U ++ NB).take j
  rw [hjk]
  rw [show uLenOf vk.cs + k = U.length + k from by rw [hUlen],
    List.take_length_add_append, List.take_length_add_append, hTA]


private lemma ksSqGo_le_sum_fst : ∀ (l : List (ℕ × ℕ)) (j acc : ℕ),
    ksSqGo l j acc ≤ acc + (l.map Prod.fst).sum
  | [], j, acc => by simp [ksSqGo]
  | (k, s) :: rest, j, acc => by
    simp only [ksSqGo]
    split_ifs
    · simp only [List.map_cons, List.sum_cons]
      omega
    · have ih := ksSqGo_le_sum_fst rest (j - s) (acc + k)
      simp only [List.map_cons, List.sum_cons] at ih ⊢
      omega

private lemma squeezeMsgPrefixLen_le_schedule_len (vk : VerifyingKey (Fr p) G₁)
    (F : Features) (j : ℕ) :
    squeezeMsgPrefixLen vk F j ≤ (schedule vk F).length := by
  rw [squeezeMsgPrefixLen_eq_ksSqGo]
  have h := ksSqGo_le_sum_fst (Abstract.rounds vk F) j 0
  rw [zero_add] at h
  have hsum := Midfall.Security.Abstract.rounds_sum vk F
  exact h.trans (le_of_eq hsum)

private lemma sum_lengths_take_eq {α β : Type} (l1 : List α) (l2 : List β)
    (f : α → ℕ) (g : β → ℕ) (hlen : l1.length = l2.length)
    (hfg : ∀ i (h1 : i < l1.length) (h2 : i < l2.length), f (l1[i]'h1) = g (l2[i]'h2))
    (n : ℕ) :
    ((l1.take n).map f).sum = ((l2.take n).map g).sum := by
  induction l1 generalizing l2 n with
  | nil =>
      cases l2 with
      | nil => simp
      | cons _ _ => simp at hlen
  | cons a t ih =>
      cases l2 with
      | nil => simp at hlen
      | cons b s =>
          cases n with
          | zero => simp
          | succ n =>
              simp only [List.take_succ_cons, List.map_cons, List.sum_cons]
              have h0 : f a = g b := by
                have := hfg 0 (by simp) (by simp)
                change f a = g b at this
                exact this
              have hlen' : t.length = s.length := by simpa using hlen
              have ih' := ih s hlen'
                (fun i hi hj => by
                  have := hfg (i+1) (by simp; omega) (by simp; omega)
                  change f t[i] = g s[i] at this
                  exact this) n
              rw [h0, ih']

private lemma polyEnv_take_eq {N : ℕ} {τ : Fr p}
    (mss : List (RefBundle p G₁)) (ess : List (RefCoeffs p))
    (hV : ∀ (i : ℕ) (hi : i < mss.length) (he : i < ess.length),
      ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ mss[i] ess[i])
    (hlen : mss.length = ess.length) (n : ℕ) (i : ℕ)
    (hi : i < (flatBundles (mss.take n)).length) :
    polyEnv (ess.take n) i = polyEnv ess i := by
  have hlenflat : ((ess.take n).map List.length).sum =
      ((mss.take n).map List.length).sum := by
    exact (sum_lengths_take_eq mss ess List.length List.length hlen
      (fun idx hi1 hi2 => validCoeffs_length (hV idx hi1 hi2)) n).symm
  have hflen : (List.flatten (ess.take n)).length = (flatBundles (mss.take n)).length := by
    rw [List.length_flatten, flatBundles, List.length_flatten]
    exact hlenflat
  have hi' : i < (List.flatten (ess.take n)).length := by
    rw [hflen]
    exact hi
  have hsplit : List.flatten ess = List.flatten (ess.take n) ++ List.flatten (ess.drop n) := by
    rw [← List.flatten_append, List.take_append_drop]
  unfold polyEnv
  rw [hsplit]
  simp only [List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left hi']

private lemma challengeList_getD_named (vk : VerifyingKey (Fr p) G₁)
    (chA : Challenges (Fr p)) (k : ℕ) :
    (Midfall.Security.challengeList vk chA).getD (uLenOf vk.cs + k) 0 =
      (namedList chA).getD k 0 := by
  rw [challengeList_eq_named]
  have hlen : ((userIdxOf vk.cs).map fun i => chA.user.getD i 0).length =
      uLenOf vk.cs := by simp [uLenOf]
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right]
  · have hsub : uLenOf vk.cs + k -
        ((userIdxOf vk.cs).map fun i => chA.user.getD i 0).length = k := by
      rw [← hlen]
      omega
    rw [hsub]
  · rw [hlen]
    omega

private lemma namedList_challengesOfList_getD (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (ch : List (Fr p)) (k : ℕ) (hk : k < 10) :
    (namedList (challengesOfList E F vk ch)).getD k 0 =
      if k = 8 then x3Of F E.field
          (ch.getD ((vk.cs.phases.map (phaseChallenges vk.cs)).sum + k) 0)
        else ch.getD ((vk.cs.phases.map (phaseChallenges vk.cs)).sum + k) 0 := by
  unfold namedList
  interval_cases k <;>
    simp [challengesOfList, getD_drop_eq, x3Of, List.getD_cons_succ, List.getD_cons_zero]

private lemma mem_x3Bad_of_mem_x3Bad_x3Of {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} (E : VerifierEnv p G₁ G₂ Gₜ) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p))
    (x : Fr p)
    (h : x3Of F E.field x ∈ x3Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N inst ms polys chPrefix) :
    x ∈ x3Bad (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N inst ms polys chPrefix := by
  unfold x3Bad at h ⊢
  dsimp only at h ⊢
  split_ifs at h ⊢ with hg
  · simp only [Grouped.bad3, Set.mem_ofPred_eq] at h ⊢
    refine ⟨h.1, ?_⟩
    simpa only [x3Of_x3Of] using h.2
  · exact h

private lemma mem_badSet_of_mem_badSet_x3Of {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    (E : VerifierEnv p G₁ G₂ Gₜ) (inst : Array (Fr p)) (ms : List (Msg (Fr p) G₁))
    (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p)) {j : ℕ}
    (hj : j = uLenOf C.cs + 8) {x : Fr p}
    (h : x3Of F E.field x ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N inst j ms polys chPrefix) :
    x ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N inst j ms polys chPrefix := by
  subst hj
  rw [mem_badSet_x3_iff E C F vk N inst ms polys chPrefix
    (x3Of F E.field x) hK.cs] at h
  rw [mem_badSet_x3_iff E C F vk N inst ms polys chPrefix x hK.cs]
  exact mem_x3Bad_of_mem_x3Bad_x3Of (C := C) E N inst ms polys chPrefix x h

private lemma badSet_eq_empty_of_not_named {C : Circuit (Fr p)} {vk : VerifyingKey (Fr p) G₁}
    {F : Features} {τ : Fr p} {N : ℕ} (hK : KeyOf (P := P) C F τ N vk)
    (E : VerifierEnv p G₁ G₂ Gₜ) (inst : Array (Fr p)) (j : ℕ)
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p)) (chPrefix : List (Fr p))
    (hj : ∀ k, k < 10 → j ≠ uLenOf C.cs + k) :
    badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N inst j ms polys chPrefix = ∅ := by
  unfold badSet
  rw [if_pos hK.cs]
  have h0 : ¬ (j = uLenOf C.cs) := fun h => hj 0 (by decide) h
  have h1 : ¬ (j = uLenOf C.cs + 1) := fun h => hj 1 (by decide) h
  have h2 : ¬ (j = uLenOf C.cs + 2) := fun h => hj 2 (by decide) h
  have h3 : ¬ (j = uLenOf C.cs + 3) := fun h => hj 3 (by decide) h
  have h4 : ¬ (j = uLenOf C.cs + 4) := fun h => hj 4 (by decide) h
  have h5 : ¬ (j = uLenOf C.cs + 5) := fun h => hj 5 (by decide) h
  have h6 : ¬ (j = uLenOf C.cs + 6) := fun h => hj 6 (by decide) h
  have h7 : ¬ (j = uLenOf C.cs + 7) := fun h => hj 7 (by decide) h
  have h8 : ¬ (j = uLenOf C.cs + 8) := fun h => hj 8 (by decide) h
  have h9 : ¬ (j = uLenOf C.cs + 9) := fun h => hj 9 (by decide) h
  simp [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- **The core law of the game protocol**: an accepted zero-safe abstract run with valid
    explanations either satisfies the relation, has a bad challenge, or has a non-zero error
    polynomial. -/
private lemma refGameProtocol_bad_prefix
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ch : List (Fr p)) (mss : List (RefBundle p G₁)) (ess : List (RefCoeffs p))
    (hK : KeyOf (P := P) C F τ N vk)
    (hchlen : ch.length = squeezeCount vk F)
    (hmslen : mss.length = squeezeCount vk F + 1)
    (hacc : RefGameAccepts E F vk C N τ inst mss ch)
    (hV : (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ).Valid τ mss ess)
    (ρ : Reps (P := P) τ N (flatBundles mss))
    (hpoly : polyEnv ess = ρ.poly)
    (hbad : (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)).BadChallenge E C F vk τ N inst (flatBundles mss) ρ
        (challengesOfList E F vk ch)) :
    ∃ (j : ℕ) (hj : j < ch.length), ch[j] ∈
      (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F vk C N τ).bad j inst (mss.take (j + 1)) (ess.take (j + 1)) (ch.take j) := by
  unfold Layers.BadChallenge at hbad
  obtain ⟨j, hjR, v, hv, hmem⟩ := hbad
  have hjRound : j < roundsC C := by simpa [Layers.ofLayers, soundPending] using hjR
  have hmem' : v ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk N inst j (squeezeMsgPrefix vk F j (flatBundles mss)) ρ.poly
      ((Midfall.Security.challengeList vk (challengesOfList E F vk ch)).take j) := by
    simpa [Layers.ofLayers, soundPending] using hmem
  have hs := hK.shape.trace.challengeSize
  have hj_lt_squeeze : j < squeezeCount vk F := by
    rw [squeezeCount_eq_roundsC C vk F hK.cs hs]
    exact hjRound
  -- the bad set is empty outside the ten named rounds
  have hnamed : ∃ k, k < 10 ∧ j = uLenOf C.cs + k := by
    by_contra hno
    have hforall : ∀ k, k < 10 → j ≠ uLenOf C.cs + k := by
      intro k hk hjk
      exact hno ⟨k, hk, hjk⟩
    have hempty := badSet_eq_empty_of_not_named hK E inst j
      (squeezeMsgPrefix vk F j (flatBundles mss)) ρ.poly
      ((Midfall.Security.challengeList vk (challengesOfList E F vk ch)).take j) hforall
    rw [hempty] at hmem'
    exact hmem'.elim
  obtain ⟨k, hk10, hjk⟩ := hnamed
  have hulC : uLenOf C.cs = uLenOf vk.cs := by rw [← hK.cs]
  have hj1 : uLenOf vk.cs ≤ j := by rw [hjk, hulC]; omega
  have hj2 : j ≤ uLenOf vk.cs + 10 := by
    have hrounds : roundsC C = uLenOf C.cs + 10 := rfl
    omega
  -- challenge prefix agreement
  have hchpref := challengeList_take_prefix E F vk hs ch j hj1 hj2
  rw [← hchpref] at hmem'
  -- message prefix agreement
  have hms_eq : squeezeMsgPrefix vk F j (flatBundles mss) =
      flatBundles (mss.take (j + 1)) := by
    rw [← hacc.prefixAligned j hj_lt_squeeze]
  rw [hms_eq] at hmem'
  have hschlen : (flatBundles mss).length = (schedule vk F).length := by
    have := congrArg List.length hacc.scheduled
    simpa using this
  have hLle : squeezeMsgPrefixLen vk F j ≤ (flatBundles mss).length := by
    rw [hschlen]
    exact squeezeMsgPrefixLen_le_schedule_len vk F j
  have hprefix_len : (flatBundles (mss.take (j + 1))).length =
      squeezeMsgPrefixLen vk F j := by
    rw [hacc.prefixAligned j hj_lt_squeeze]
    unfold squeezeMsgPrefix
    rw [List.length_take, min_eq_left hLle]
  -- polynomial prefix agreement
  have hj1ms : j + 1 ≤ mss.length := by omega
  have hval : ∀ (i : ℕ) (hi : i < mss.length) (he : i < ess.length),
      ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ mss[i] ess[i] := by
    intro i hi he
    exact hV.2 i hi he
  have hpolyAgree : ∀ i < (flatBundles (mss.take (j + 1))).length,
      ρ.poly i = polyEnv (ess.take (j + 1)) i := by
    intro i hi
    have h1 := polyEnv_take_eq (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      (N := N) (τ := τ) mss ess hval hV.1 (j + 1) i hi
    rw [← hpoly, ← h1]
  refine ⟨j, ?_, ?_⟩
  · rw [hchlen]
    exact hj_lt_squeeze
  · dsimp only [refGameProtocol]
    have hcongr := badSet_congr_of_prefix hK E inst j hjRound
      (flatBundles (mss.take (j + 1))) hprefix_len ρ.poly
      (polyEnv (ess.take (j + 1))) hpolyAgree
      ((Midfall.Security.challengeList vk
        (challengesOfList E F vk (ch.take j))).take j)
    have hmem2 : v ∈ badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E C F vk N inst j (flatBundles (mss.take (j + 1)))
        (polyEnv (ess.take (j + 1)))
        ((Midfall.Security.challengeList vk
          (challengesOfList E F vk (ch.take j))).take j) := by
      rwa [hcongr] at hmem'
    have hu := uLenOf_eq_sum_challenges vk hs
    have hj_lt_ch : j < ch.length := by rw [hchlen]; exact hj_lt_squeeze
    have hvget : (Midfall.Security.challengeList vk
        (challengesOfList E F vk ch)).getD j 0 = v := by
      rw [List.getD_eq_getElem?_getD, hv, Option.getD_some]
    have hnamedv : (namedList (challengesOfList E F vk ch)).getD k 0 = v := by
      rw [← hvget, hjk, hulC, challengeList_getD_named]
    have hrawget : (namedList (challengesOfList E F vk ch)).getD k 0 =
        if k = 8 then x3Of F E.field (ch.getD (uLenOf vk.cs + k) 0)
          else ch.getD (uLenOf vk.cs + k) 0 := by
      rw [namedList_challengesOfList_getD E F vk ch k hk10]
      rw [hu]
    have hsum_j : (uLenOf vk.cs + k) = j := by
      rw [hjk, hulC]
    have hchj_get : ch.getD (uLenOf vk.cs + k) 0 = (ch[j]'hj_lt_ch) := by
      rw [hsum_j, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt_ch]
      rfl
    by_cases hk8 : k = 8
    · have hv8 : v = x3Of F E.field (ch[j]'hj_lt_ch) := by
        rw [← hnamedv, hrawget, if_pos hk8, hchj_get]
      have hjoff : j = uLenOf C.cs + 8 := by rw [hjk, hk8]
      have hcut : x3Of F E.field (ch[j]'hj_lt_ch) ∈
          badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
            E C F vk N inst j (flatBundles (mss.take (j + 1)))
            (polyEnv (ess.take (j + 1)))
            ((Midfall.Security.challengeList vk
              (challengesOfList E F vk (ch.take j))).take j) := by
        have h := hmem2
        rw [hv8] at h
        exact h
      exact mem_badSet_of_mem_badSet_x3Of hK E inst _ _ _ hjoff hcut
    · have hv_eq : v = (ch[j]'hj_lt_ch) := by
        rw [← hnamedv, hrawget, if_neg hk8, hchj_get]
      rw [← hv_eq]
      exact hmem2


/-! ## 7. Outcome and the T3/pairing laws from abstract acceptance -/

private theorem outcome_of_absZS
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p)) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (τ : Fr p) (N : ℕ) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (ρ : Reps (P := P) τ N ms) (ch : List (Fr p))
    (V : Abs.Values (Fr p) G₁) (H : Hash)
    (hchAbs : challengesOfList E F vk ch = Abs.challenges H E F vk inst ms)
    (hD : DeltaOf E C) (hK : KeyOf (P := P) C F τ N vk)
    (hA : Abs.AcceptsZS E F vk τ (challengesOfList E F vk ch) inst
      (Abs.parse vk F ms) V)
    (hinst : inst.size ≤ C.n) (hni : inst.size < 2 ^ 31)
    (hms : ms.map Msg.slot = schedule vk F) :
    Outcome (Layers.ofLayers (soundPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) base)) E C F vk τ N inst ms ρ (challengesOfList E F vk ch) := by
  classical
  have hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns := le_of_eq hK.fixedSize
  have hdegX : circDeg C ≤ (maxExprDegC C + 2) * (quotientLimbsC C F + 1) := by
    simpa only [keyCircDeg_eq, keyMaxExprDeg_eq, keyQuotientLimbs_eq] using hK.degreeBound
  have hWidth : ∀ l : Fin C.cs.lookups.size,
      WidthUniform C.usable (C.cs.lookups[l.1]'l.2).tableExpressions.size
        (Midfall.Security.Assembly.lookupRows
          (extractEnv (P := P) C τ N ms ρ
            (challengesOfList E F vk ch).user inst)
          (C.cs.lookups[l.1]'l.2)) := by
    intro l
    exact widthUniform_lookupRows C _ hK.lookupWidth l
  let chA : Challenges (Fr p) := challengesOfList E F vk ch
  have hAch : Abs.AcceptsZS E F vk τ chA inst (Abs.parse vk F ms) V := hA
  let chPrefix : List (Fr p) := Midfall.Security.challengeList vk chA
  have hch : chA = chOfPrefix C.cs chPrefix := by
    dsimp only [chPrefix, chA]
    rw [← hK.cs]
    exact (chOfPrefix_challengeList_challengesOfList E F vk ch).symm
  have hprefix : chPrefix = Midfall.Security.challengeList vk chA := rfl
  have hqLimbs : quotientLimbsC C F = quotientLimbs vk F :=
    quotientLimbsC_eq_of_keyOf hK
  let pr := Abs.parse vk F ms
  have hpr : pr = Abs.parse vk F ms := rfl
  have hms' : ms.map Msg.slot = schedule vk F := hms
  -- opening explanations
  have hExp : ExplainedAbs (P := P) τ N V.queries
      (claimPoly V.queries (fun k => queryPoly C F vk chA ρ.poly V.ids.toList k)) :=
    explainedAbs_opening hK hfixSize hqLimbs hAch ρ hms' hpr
  have hfc : pr.fCom = commit (P := P) τ (ρ.poly (idxFCom vk F)) :=
    fCom_eq_commit_poly hK ρ hms' hpr
  have hpi : pr.pi = commit (P := P) τ (pointPolyOf ms ρ.poly pr.pi) :=
    pi_eq_commit_pointPolyOf hK ρ hms' hpr
  have hqlen : pr.qEvals.length = V.sets.length :=
    qEvals_length_eq_sets E vk chA inst ms pr V hAch hms' hpr hK
  let nU : ℕ := (vk.cs.phases.map (phaseChallenges vk.cs)).sum
  let x3raw : Fr p := (ch.drop nU).getD 8 0
  have hx3 : chA.x3 = x3Of F E.field x3raw := by
    dsimp only [chA, x3raw, nU, challengesOfList]
    rfl
  have hI : Interpolates (extractEnv (P := P) C τ N ms ρ chA.user inst)
      (C.tables chA.user inst (extract (P := P) C τ N ms ρ)) C.n :=
    interpolates_extractEnv_of_keyOf (P := P) hK ms ρ chA.user inst
  let env : PolyEnv (Fr p) := extractEnv (P := P) C τ N ms ρ chA.user inst
  let w : Assignment (Fr p) := extract (P := P) C τ N ms ρ
  -- early-round bad sets
  let badThetaC : Set (Fr p) := ⋃ l : Fin C.cs.lookups.size,
    Midfall.Security.Logup.badTheta C.usable
      (Midfall.Security.Logup.lookupRows C chA.user inst w
        (Classical.choose (hK.shape.trace.chunks
          (C.cs.lookups[l.1]'l.2) (by
            have hm : (C.cs.lookups[l.1]'l.2) ∈ vk.cs.lookups.toList := by
              rw [hK.cs]; exact Array.getElem_mem_toList l.2
            exact hm))))
  let htag := firstSimple_index_lt_fixedCommitments (P := P) hK
  -- The rest of the T3 case analysis, copied from `soundCore_of_pieces`.
  have hcirc : circDeg C = vk.csDegree := by
    unfold circDeg
    rw [← hK.cs, hK.degree]
  have hchunk : ∀ l : Fin C.cs.lookups.size,
      ∃ c, (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok c := by
    intro l
    let L := C.cs.lookups[l.1]'l.2
    have hmem : L ∈ vk.cs.lookups.toList := by
      rw [hK.cs]
      exact Array.getElem_mem_toList l.2
    obtain ⟨c, hc⟩ := hK.shape.trace.chunks L hmem
    refine ⟨c, ?_⟩
    rw [hcirc]
    exact hc
  let cl : (l : Fin C.cs.lookups.size) → LogupChunkedArgument (Fr p) :=
    fun l => Classical.choose (hchunk l)
  have hcl : ∀ l : Fin C.cs.lookups.size,
      (C.cs.lookups[l.1]'l.2).chunkByDegree (circDeg C) = .ok (cl l) :=
    fun l => Classical.choose_spec (hchunk l)
  let badThetaC' : Set (Fr p) := ⋃ l : Fin C.cs.lookups.size,
    Midfall.Security.Logup.badTheta C.usable
      (Midfall.Security.Logup.lookupRows C chA.user inst w (cl l))
  let badBetaC : Set (Fr p) := ⋃ l : Fin C.cs.lookups.size,
    Midfall.Security.Logup.badBeta C.usable C.n (LookupChunks.chunkOf (cl l))
      (Midfall.Security.Logup.lookupRows C chA.user inst w (cl l)) chA.θ
      (fun i => (ρ.poly (idxLookupMC C l.1)).eval (C.ω ^ i))
  have hI' : Interpolates env (C.tables chA.user inst w) C.n := hI
  by_cases hEarly :
      chA.θ ∈ thetaBad env C ∨ chA.trash ∈ badTrashAll env C.cs C.n ∨
      chA.y ∈ badY env.ω C.n (flatIdentities env C ρ.poly chA) ∨
      chA.x ∈ badX env.ω C.n
        (combine (flatIdentities env C ρ.poly chA) chA.y) (limbPolys C F ρ.poly) ∨
      chA.β ∈ permBetaBad env C ∨ chA.γ ∈ permGammaBad env C chA.β ∨
      chA.θ ∈ badThetaC' ∨ chA.β ∈ badBetaC
  · rcases hEarly with hθ | htr | hy | hx | hβP | hγ | hθC | hβC
    · exact outcome_of_mem_thetaBad base E C F vk τ N inst ms ρ H chA hK hchAbs hθ
    · exact outcome_of_mem_badTrashAll base E C F vk τ N inst ms ρ H chA hK hchAbs htr
    · exact outcome_of_mem_badY base E C F vk τ N inst ms ρ H chA hK hchAbs
        (yGuard_of_keyOf (P := P) hK ms ρ chA inst) hy
    · exact outcome_of_mem_badX base E C F vk τ N inst ms ρ H chA hK hchAbs
        (xGuard_of_keyOf (P := P) hK ms ρ chA inst hdegX) hx
    · exact outcome_of_mem_permBetaBad base E C F vk τ N inst ms ρ H chA hK hchAbs hβP
    · exact outcome_of_mem_permGammaBad base E C F vk τ N inst ms ρ H chA hK hchAbs hγ
    · exact outcome_of_mem_thetaBad base E C F vk τ N inst ms ρ H chA hK hchAbs
        (badTheta_chunked_subset_thetaBad C chA inst ms ρ env w cl hK rfl hI' hcl hWidth chA.θ hθC)
    · exact outcome_of_mem_chunked_badBeta base E C F vk τ N inst ms ρ H chA cl hK hchAbs
        hcl hβC
  · push_neg at hEarly
    obtain ⟨hθT, htr, hy, hx, hβP, hγ, hθC, hβC⟩ := hEarly
    have hxPower : chA.x ^ vk.n ≠ 1 := by
      have hxC : chA.x ^ C.n ≠ 1 := x_pow_ne_one_of_not_badX env C.n hx
      have hvn : vk.n = C.n := by
        rw [VerifyingKey.n, hK.domain.rows, Circuit.n]
      simpa [hvn] using hxC
    by_cases hCollision : ClaimInconsistent V.queries
        (fun k => queryPoly C F vk chA ρ.poly V.ids.toList k)
    · exact outcome_of_claimCollision base E C F vk τ N chA inst ms pr ρ V chPrefix
        ρ.poly (claimPoly V.queries
          (fun k => queryPoly C F vk chA ρ.poly V.ids.toList k))
        hK hfixSize hqLimbs hAch hpr hch hprefix rfl rfl hms' hCollision
    · have hCongr : ∀ (k k' : ℕ) (c c' : Fr p × G₁ × Fr p),
          V.queries[k]? = some c → V.queries[k']? = some c' →
          c.2.1 = c'.2.1 →
          queryPoly C F vk chA ρ.poly V.ids.toList k =
            queryPoly C F vk chA ρ.poly V.ids.toList k' := by
        intro k k' c c' hk hk' hcom
        by_contra hne
        obtain ⟨hklt, hck⟩ := List.getElem?_eq_some_iff.mp hk
        obtain ⟨hk'lt, hck'⟩ := List.getElem?_eq_some_iff.mp hk'
        apply hCollision
        exact ⟨{
          k := k
          k' := k'
          hk := hklt
          hk' := hk'lt
          com := by simpa [hck, hck'] using hcom
          polyNe := hne }⟩
      refine outcome_of_opening base E C F vk τ N chA inst ms pr ρ V chPrefix ρ.poly
        (claimPoly V.queries (fun k => queryPoly C F vk chA ρ.poly V.ids.toList k))
        (ρ.poly (idxFCom vk F)) (pointPolyOf ms ρ.poly pr.pi) x3raw
        hK hK.cs hAch hpr hch hprefix rfl rfl hCollision hExp hfc hpi rfl rfl hqlen hx3 ?_
      intro hTrue
      have hForms := formsEnv_of_absClaimsTrue E C F vk τ N inst ms ρ pr V chA chPrefix
        hch hK hfixSize hms' hpr hAch hCongr hinst hxPower hTrue
      have hPolyEq := claimPoly_linCom_of_congr (P := P) ρ hAch hCongr
      have hlinEval := claimsTrue_linEval_of_polyEq (P := P) ρ hAch hTrue hPolyEq
      exact satisfied_of_abs C chA inst ms ρ pr V env hK hD hAch hfixSize hms' hpr rfl hqLimbs
        hForms hxPower htag hlinEval htr hy hx hβP hγ cl hcl hθC hβC



/-! ## 8. Laws of the per-secret Reference game protocol -/

private theorem atMost_fr (bad : Set (Fr p)) : AtMost bad p := by
  unfold AtMost
  calc bad.encard ≤ (Set.univ : Set (Fr p)).encard := Set.encard_le_encard (Set.subset_univ _)
    _ = p := by
      rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, ZMod.card]

private theorem refGameProtocol_pairing
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ) (τ : Fr p)
    (hK : KeyOf (P := P) C F τ N vk) :
    ∀ (s : Array (Fr p)) (mss : List (RefBundle p G₁)) (ess : List (RefCoeffs p))
      (ch : List (Fr p)),
      (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F vk C N τ).Valid τ mss ess →
      (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F vk C N τ).accepts τ s mss ch →
      ((refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F vk C N τ).errPoly s mss ess ch).eval τ = 0 := by
  classical
  intro s mss ess ch hV hacc
  obtain ⟨-, haccR⟩ := hacc
  have hflat := validCoeffs_flatten (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
    mss ess hV.1 hV.2
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  let ρ : Reps (P := P) τ N (flatBundles mss) := repsOfValidCoeffs hflat hN
  have hpoly : polyEnv ess = ρ.poly := by
    funext i
    exact (repsOfValidCoeffs_poly hflat hN i).symm
  let chA : Challenges (Fr p) := challengesOfList E F vk ch
  obtain ⟨V, hA⟩ := haccR.abstract
  let chPrefix : List (Fr p) := Midfall.Security.challengeList vk chA
  have hch : chA = chOfPrefix C.cs chPrefix := by
    dsimp only [chPrefix, chA]
    rw [← hK.cs]
    exact (chOfPrefix_challengeList_challengesOfList E F vk ch).symm
  have hprefix : chPrefix = Midfall.Security.challengeList vk chA := rfl
  have hfixSize : vk.fixedCommitments.size ≤ C.cs.numFixedColumns := le_of_eq hK.fixedSize
  have hqLimbs : quotientLimbsC C F = quotientLimbs vk F :=
    quotientLimbsC_eq_of_keyOf (P := P) hK
  have hms : (flatBundles mss).map Msg.slot = schedule vk F := haccR.scheduled
  let pr : Abs.Proof (Fr p) G₁ := Abs.parse vk F (flatBundles mss)
  have hpr : pr = Abs.parse vk F (flatBundles mss) := rfl
  have hExp : ExplainedAbs (P := P) τ N V.queries
      (claimPoly V.queries (fun k => queryPoly C F vk chA ρ.poly V.ids.toList k)) :=
    explainedAbs_opening hK hfixSize hqLimbs hA ρ hms hpr
  have hfc : pr.fCom = commit (P := P) τ (ρ.poly (idxFCom vk F)) :=
    fCom_eq_commit_poly hK ρ hms hpr
  have hpi : pr.pi = commit (P := P) τ (pointPolyOf (flatBundles mss) ρ.poly pr.pi) :=
    pi_eq_commit_pointPolyOf hK ρ hms hpr
  have hqlen : pr.qEvals.length = V.sets.length :=
    qEvals_length_eq_sets E vk chA s (flatBundles mss) pr V hA hms hpr hK
  let nU : ℕ := (vk.cs.phases.map (phaseChallenges vk.cs)).sum
  let x3raw : Fr p := (ch.drop nU).getD 8 0
  have hx3 : chA.x3 = x3Of F E.field x3raw := rfl
  let polyOf := claimPoly V.queries (fun k => queryPoly C F vk chA ρ.poly V.ids.toList k)
  let fp := ρ.poly (idxFCom vk F)
  let wp := pointPolyOf (flatBundles mss) ρ.poly pr.pi
  have hErr : openingErrPoly (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk s N (flatBundles mss) (polyEnv ess) chA =
      openingErrPoly (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E C F vk s N (flatBundles mss) ρ.poly chA := by
    rw [hpoly]
  change (openingErrPoly (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
    E C F vk s N (flatBundles mss) (polyEnv ess) chA).eval τ = 0
  rw [hErr]
  by_cases hcol : ClaimInconsistent V.queries
      (fun k => queryPoly C F vk chA ρ.poly V.ids.toList k)
  · have hErrEq := openingErrPoly_eq_residualOrCollision E C F vk τ N s (flatBundles mss)
      pr V chA chPrefix ρ.poly polyOf hA rfl hch rfl rfl
    rw [hErrEq, dif_pos hcol]
    let c := Classical.choice hcol
    have hk := (queryPoly_spec (P := P) hK (le_of_eq hK.fixedSize) hqLimbs hA ρ hms rfl
      c.k c.hk).2
    have hk' := (queryPoly_spec (P := P) hK (le_of_eq hK.fixedSize) hqLimbs hA ρ hms rfl
      c.k' c.hk').2
    have hcom : commit (P := P) τ
        (queryPoly C F vk chA ρ.poly V.ids.toList c.k) =
        commit (P := P) τ (queryPoly C F vk chA ρ.poly V.ids.toList c.k') := by
      rw [← hk, ← hk']
      exact c.com
    have heval := (Midfall.Security.Opening.commit_eq_iff (P := P) τ _ _).1 hcom
    change (queryPoly C F vk chA ρ.poly V.ids.toList c.k -
      queryPoly C F vk chA ρ.poly V.ids.toList c.k').eval τ = 0
    rw [Polynomial.eval_sub, heval, sub_self]
  · have hErrEq := openingErrPoly_eq_residual E C F vk τ N s (flatBundles mss)
      pr V chA chPrefix ρ.poly polyOf fp wp x3raw
      hA rfl hch rfl rfl hcol rfl rfl hx3
    rw [hErrEq]
    exact Midfall.Security.Opening.opening_abs_residual_eval E F vk τ chA s
      pr V hA x3raw hx3 N polyOf hExp fp wp hfc hpi hqlen

private theorem refGameProtocol_errDeg
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ) (τ0 : Fr p)
    (hK : KeyOf (P := P) C F τ0 N vk) :
    ∀ (s : Array (Fr p)) (mss : List (RefBundle p G₁)) (ess : List (RefCoeffs p))
      (ch : List (Fr p)) (τ : Fr p),
      (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F vk C N τ0).Valid τ mss ess →
      ((refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F vk C N τ0).errPoly s mss ess ch).natDegree ≤ N := by
  intro s mss ess ch τ hV
  have hflat := validCoeffs_flatten (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
    mss ess hV.1 hV.2
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  have hdeg : ∀ i, (polyEnv ess i).natDegree < N := by
    intro i
    change ((List.flatten ess).getD i 0).natDegree < N
    by_cases hi : i < (List.flatten ess).length
    · have hget : (List.flatten ess).getD i 0 = (List.flatten ess)[i]'hi := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      rw [hget]
      have hd := validCoeffs_getD_natDegree_lt hflat hN hi
      rwa [hget] at hd
    · have hget : (List.flatten ess).getD i 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (le_of_not_gt hi)]; rfl
      rw [hget, natDegree_zero]
      exact hN
  exact openingErrPoly_natDegree_le E C F vk τ0 N s (flatBundles mss) (polyEnv ess)
    (challengesOfList E F vk ch) hK hdeg

private theorem refGameProtocol_diff_root
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ) (τ0 : Fr p)
    (hK : KeyOf (P := P) C F τ0 N vk) :
    ∀ (m : RefBundle p G₁) (e e' : RefCoeffs p) (τ : Fr p),
      (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F vk C N τ0).valid τ m e →
      (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F vk C N τ0).valid τ m e' → e ≠ e' →
      (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F vk C N τ0).diff m e e' ≠ 0 ∧
        ((refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
          E F vk C N τ0).diff m e e').eval τ = 0 ∧
        ((refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
          E F vk C N τ0).diff m e e').natDegree ≤ N := by
  intro m e e' τ h1 h2 hne
  change ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e at h1
  change ValidCoeffs (G₂ := G₂) (Gₜ := Gₜ) (P := P) N τ m e' at h2
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  change coeffDiff e e' ≠ 0 ∧ (coeffDiff e e').eval τ = 0 ∧ (coeffDiff e e').natDegree ≤ N
  refine ⟨coeffDiff_ne_zero h1 h2 hne, coeffDiff_eval_eq_zero h1 h2, ?_⟩
  have hlt := coeffDiff_natDegree_lt (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
    (P := P) h1 h2 hN
  omega

private theorem refGameProtocol_core_self
    (base : Pending p G₁ G₂ Gₜ)
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ) (τ : Fr p)
    (hK : KeyOf (P := P) C F τ N vk) (hD : DeltaOf E C)
    (s : Array (Fr p)) (mss : List (RefBundle p G₁)) (ess : List (RefCoeffs p))
    (ch : List (Fr p))
    (hlen : mss.length = (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) E F vk C N τ).k + 1)
    (hchlen : ch.length = (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ)
      (P := P) E F vk C N τ).k)
    (hV : (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ).Valid τ mss ess)
    (hacc : RefGameAccepts E F vk C N τ s mss ch) :
    (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ).rel s ch
        ((refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
          E F vk C N τ).extract s mss ess)
    ∨ (∃ (j : ℕ) (hj : j < ch.length), ch[j] ∈
      (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F vk C N τ).bad j s (mss.take (j + 1)) (ess.take (j + 1)) (ch.take j))
    ∨ (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ).errPoly s mss ess ch ≠ 0 := by
  classical
  have hflat := validCoeffs_flatten (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
    mss ess hV.1 hV.2
  have hN : 0 < N := lt_of_lt_of_le (Nat.two_pow_pos C.k) hK.fits
  let ρ : Reps (P := P) τ N (flatBundles mss) := repsOfValidCoeffs hflat hN
  have hpoly : polyEnv ess = ρ.poly := by
    funext i
    exact (repsOfValidCoeffs_poly hflat hN i).symm
  let chA : Challenges (Fr p) := challengesOfList E F vk ch
  obtain ⟨H, hH⟩ := hacc.chainHash
  have hchAbs : challengesOfList E F vk ch = Abs.challenges H E F vk s (flatBundles mss) := by
    rw [hH]
    exact challengesOfList_chainFields E H F vk s (flatBundles mss)
  obtain ⟨V, hA⟩ := hacc.abstract
  have hout := outcome_of_absZS base E C F vk τ N s (flatBundles mss) ρ ch V H hchAbs hD hK
    hA hacc.inputs_le hacc.inputs_lt hacc.scheduled
  rcases hout with hsat | hbad | hroot
  · left
    change C.Satisfied chA.user s (refExtract C s mss ess)
    rw [refExtract_eq_extract (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      hflat hN C s mss ess rfl rfl]
    exact hsat
  · right; left
    exact refGameProtocol_bad_prefix (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      base E C F vk τ N s ch mss ess hK (by simpa [refGameProtocol] using hchlen)
      (by simpa [refGameProtocol] using hlen) hacc hV ρ hpoly hbad
  · right; right
    change openingErrPoly (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E C F vk s N (flatBundles mss) (polyEnv ess) chA ≠ 0
    rw [hpoly]
    exact hroot.1

private theorem refGameProtocol_laws
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ) (τ : Fr p)
    (hE : EnvOk E F) (hD : DeltaOf E C) (hK : KeyOf (P := P) C F τ N vk) :
    (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ).Laws (fun _ => p) N := by
  classical
  let base : Pending p G₁ G₂ Gₜ := badPending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
  let L : Layers p G₁ G₂ Gₜ := Layers.ofLayers base
  let accepts0 : Fr p → Array (Fr p) → List (RefBundle p G₁) → List (Fr p) → Prop :=
    fun _ _ _ _ => False
  let shape0 : ℕ → List WireSlot := fun _ => []
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j s s' m m' hs hblk
    have h := block_inj (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N L accepts0 shape0 hE.codec hE.small j s s' m m' hs hblk
    exact h
  · intro τ0 s ms ch hacc j hj
    obtain ⟨rfl, haccR⟩ := hacc
    exact haccR.bundleShape j hj
  · have h := init_size (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N L accepts0 shape0
    simpa [refGameProtocol, refProtocol] using h
  · intro s m
    have h := init_prefix (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N L accepts0 shape0 s m
    simpa [refGameProtocol, refProtocol] using h
  · intro τa s ms es ch hlen hchlen hV hacc
    obtain ⟨hτa, haccR⟩ := hacc
    subst τa
    exact refGameProtocol_core_self (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      base E F vk C N τ hK hD s ms es ch hlen hchlen hV haccR
  · intro τa s ms es ch hV hacc
    obtain ⟨hτa, haccR⟩ := hacc
    subst τa
    exact refGameProtocol_pairing (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ hK s ms es ch hV ⟨rfl, haccR⟩
  · intro τa s ms es ch hV
    exact refGameProtocol_errDeg (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ hK s ms es ch τa hV
  · intro τa m e e' h1 h2 hne
    exact refGameProtocol_diff_root (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ hK m e e' τa h1 h2 hne
  · intro j s ms es ch
    exact atMost_fr (p := p)
      ((refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F vk C N τ).bad j s ms es ch)



/-- **The `Laws` of the Reference game protocol at one setup secret**.  This is the per-secret
    form of W7.G2b's `refLaws`: the key is `vkOf τ`, the degree bound is `N`, and the bad-set
    budget is the trivial field bound `p`. -/
theorem refLaws
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (vk : VerifyingKey (Fr p) G₁) (C : Circuit (Fr p)) (N : ℕ) (τ : Fr p)
    (hE : EnvOk E F) (hD : DeltaOf E C)
    (hK : KeyOf (P := P) C F τ N vk) :
    (refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ).Laws (fun _ => p) N :=
  refGameProtocol_laws E F vk C N τ hE hD hK

/-! ## 9. The concrete game fields (T4) -/

/-- An algebraic prover for the Reference game protocol at the circuit `C`, polynomial bound `N`
    and query bound `Q`.  Its strategy may read the key `vk`, the environment `E`, the profile
    `F` and the setup secret `τ`.  The `alg` field is the algebraic-group-model property under
    the same key and secret that define the protocol; `bounded` is the query bound. -/
structure RefProver (p : ℕ) [Fact (Nat.Prime p)] (G₁ G₂ Gₜ : Type)
    [Group G₁] [Group G₂] [Group Gₜ]
    [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
    [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
    [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]
    (C : Circuit (Fr p)) (N Q : ℕ) where
  strat : ∀ (vk : VerifyingKey (Fr p) G₁) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features),
    Fr p → Game.Strat (Bytes × (ℕ → RefCoeffs p))
      (Array (Fr p) × List (RefBundle p G₁) × List (RefCoeffs p))
  alg : ∀ (vk : VerifyingKey (Fr p) G₁) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (τ0 τ : Fr p) (a : Fin (Q + squeezeCount vk F) → H256),
    let P := refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ0
    let o := Game.outcome P refToF (strat vk E F τ) a
    P.Valid τ o.ms o.es ∧ ∀ e ∈ o.st.log.take o.nAdv, P.QValid τ e.1 e.2
  bounded : ∀ (vk : VerifyingKey (Fr p) G₁) (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (τ : Fr p), (strat vk E F τ).Bounded Q

/-- The win count of layer G's T4 experiment, over all setup secrets and tables, divided by the
    standard denominator `|F| · 2^(256 (Q + rounds))`. -/
noncomputable def gameKSExperiment (C : Circuit (Fr p)) (N Q : ℕ)
    (vkOf : Fr p → VerifyingKey (Fr p) G₁)
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (A : RefProver (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) C N Q) :
    ENNReal :=
  let T := Q + roundsC (p := p) C
  let num : ℕ := ∑ τ : Fr p,
    (Finset.univ.filter (fun a : Fin (Q + squeezeCount (vkOf τ) F) → H256 =>
      let P := refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F (vkOf τ) C N τ
      Game.Win P τ (Game.outcome P refToF (A.strat (vkOf τ) E F τ) a))).card
  (num : ENNReal) / ((Fintype.card (Fr p) : ENNReal) * (2 : ENNReal) ^ (256 * T))

/-- The root-game advantage of the named reduction, summed over setup secrets. -/
noncomputable def gameRootAdvantage (C : Circuit (Fr p)) (N Q : ℕ)
    (vkOf : Fr p → VerifyingKey (Fr p) G₁)
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (A : RefProver (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) C N Q) :
    ENNReal :=
  let T := Q + roundsC (p := p) C
  let num : ℕ := ∑ τ : Fr p,
    (Finset.univ.filter (fun a : Fin (Q + squeezeCount (vkOf τ) F) → H256 =>
      let P := refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F (vkOf τ) C N τ
      let S : Fr p → Game.Strat (Bytes × (ℕ → RefCoeffs p))
          (Array (Fr p) × List (RefBundle p G₁) × List (RefCoeffs p)) :=
        fun τa => A.strat (vkOf τ) E F τa
      Game.rootWins id N (Game.reduce P refToF S) τ a)).card
  (num : ENNReal) / ((Fintype.card (Fr p) : ENNReal) * (2 : ENNReal) ^ (256 * T))

/-- The per-query error field of T4. -/
noncomputable def gameRoundError (C : Circuit (Fr p)) (F : Features) (N : ℕ) : ENNReal :=
  (((p * digestMult p : ℕ) : ENNReal) / ((2 : ENNReal) ^ 256))

/-- **The concrete pending record for T4**: the Reference bad sets, opening error polynomial,
    algebraic prover type, counting experiment, root advantage, round count and per-query error.
    No field is inherited from another record. -/
noncomputable def gamePending : Pending p G₁ G₂ Gₜ where
  badSet := fun E C F vk N inst j ms polys chPrefix =>
    badSet (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk N inst j ms polys
      chPrefix
  roundDegree := fun E C F N j =>
    roundDegree (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F N j
  errPoly := fun E C F vk inst N ms polys ch =>
    openingErrPoly (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) E C F vk inst N ms
      polys ch
  Prover := fun C N Q =>
    RefProver (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) C N Q
  ksExperiment := fun {C N Q} vkOf E F A => gameKSExperiment (p := p) C N Q vkOf E F A
  rootAdvantage := fun {C N Q} vkOf E F A => gameRootAdvantage (p := p) C N Q vkOf E F A
  rounds := fun C => roundsC (p := p) C
  roundError := fun C F N => gameRoundError (p := p) C F N

/-- The prover type is inhabited: the constant empty-run strategy is algebraic (its final
    message and explanation lists are empty) and makes `0 ≤ Q` queries. -/
noncomputable instance refProverInhabited
    (C : Circuit (Fr p)) (N Q : ℕ) :
    Inhabited (RefProver (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) C N Q) :=
  ⟨{ strat := fun _ _ _ _ => Game.Strat.done (#[], [], [])
     alg := by
       intro vk E F τ0 τ a
       dsimp only [Game.outcome, Game.runStrat, Game.chainLazy]
       refine ⟨?_, ?_⟩
       · refine ⟨rfl, ?_⟩
         intro j hj
         exact absurd hj (Nat.not_lt_zero j)
       · simp only [List.length_nil, List.take_zero]
         intro e he
         cases he
     bounded := by
       intro vk E F τ
       exact Game.Strat.Bounded.done _ Q }⟩

/-! ## 10. Per-secret counting wrappers -/

/-- **T4 at one setup secret**, before summing over `τ`: the win count on all `|F|` tables of
    the fixed-secret protocol is bounded by the bad-hit term, the chain-collision term, and the
    root-game count. -/
private theorem fixed_win_count_le
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features) (vk : VerifyingKey (Fr p) G₁)
    (C : Circuit (Fr p)) (N Q : ℕ) (τ : Fr p)
    (hE : EnvOk E F) (hD : DeltaOf E C)
    (hK : KeyOf (P := P) C F τ N vk)
    (A : RefProver (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) C N Q) :
    let Pr := refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ
    let T := Q + squeezeCount vk F
    let S : Fr p → Game.Strat (Bytes × (ℕ → RefCoeffs p))
        (Array (Fr p) × List (RefBundle p G₁) × List (RefCoeffs p)) :=
      fun τa => A.strat vk E F τa
    (Finset.univ.filter (fun a : Fin T → H256 =>
      Game.Win Pr τ (Game.outcome Pr refToF (S τ) a))).card
      ≤ T * (p * digestMult p) * 2 ^ (256 * (T - 1))
        + T * T * 2 ^ (256 * (T - 1))
        + (Finset.univ.filter (fun a : Fin T → H256 =>
            Game.rootWins id N (Game.reduce Pr refToF S) τ a)).card := by
  classical
  let Pr := refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
    E F vk C N τ
  let T := Q + squeezeCount vk F
  let S : Fr p → Game.Strat (Bytes × (ℕ → RefCoeffs p))
      (Array (Fr p) × List (RefBundle p G₁) × List (RefCoeffs p)) :=
    fun τa => A.strat vk E F τa
  change (Finset.univ.filter (fun a : Fin T → H256 =>
      Game.Win Pr τ (Game.outcome Pr refToF (S τ) a))).card
    ≤ T * (p * digestMult p) * 2 ^ (256 * (T - 1))
      + T * T * 2 ^ (256 * (T - 1))
      + (Finset.univ.filter (fun a : Fin T → H256 =>
          Game.rootWins id N (Game.reduce Pr refToF S) τ a)).card
  have hlaws : Pr.Laws (fun _ => p) N :=
    refGameProtocol_laws (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
      E F vk C N τ hE hD hK
  have hAlg : Game.Algebraic Pr refToF id S T := by
    intro τa a
    exact A.alg vk E F τ τa a
  have hQ : ∀ x, (S x).Bounded Q := fun τa => A.bounded vk E F τa
  have hbad : (Finset.univ.filter (fun a : Fin T → H256 =>
      Game.BadHit Pr (Game.outcome Pr refToF (S τ) a))).card
      ≤ T * (p * digestMult p) * 2 ^ (256 * (T - 1)) := by
    have hsub : Finset.univ.filter (fun a : Fin T → H256 =>
        Game.BadHit Pr (Game.outcome Pr refToF (S τ) a)) ⊆
        Finset.univ.filter (fun a : Fin T → H256 =>
          ∃ t : Fin T, (t : ℕ) ∈ (Game.outcome Pr refToF (S τ) a).st.hits) := by
      intro a ha
      obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _
        (Finset.mem_filter.1 ha).2
      have htlt := Game.hits_lt Pr refToF (S τ) (hQ τ) a t ht
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨⟨t, ?_⟩, ht⟩⟩
      simpa [T, Pr, refGameProtocol] using htlt
    refine (Finset.card_le_card hsub).trans ((Game.card_exists_fin_le _).trans ?_)
    calc _ ≤ ∑ _t : Fin T, (p * digestMult p) * 2 ^ (256 * (T - 1)) := by
          refine Finset.sum_le_sum (fun t _ => Game.card_table_fibre_le t _ _ (fun a => ?_))
          refine (Finset.card_le_card ?_).trans
            (Game.hit_fibre_le Pr refToF
              (fun j s ms es ch => hlaws.bad_count j s ms es ch)
              (fun c => digest_fibre_bound (p := p) c)
              (Game.fullStrat Pr refToF (S τ)) (ext a) t)
          intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          rw [Game.outcome_st Pr refToF (S τ) (Function.update a t x),
            Game.ext_update a t x] at hx
          exact hx
      _ = _ := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]
  have hcoll : (Finset.univ.filter (fun a : Fin T → H256 =>
      Game.Coll Pr a (Game.outcome Pr refToF (S τ) a))).card
      ≤ T * T * 2 ^ (256 * (T - 1)) := by
    have hsub : Finset.univ.filter (fun a : Fin T → H256 =>
        Game.Coll Pr a (Game.outcome Pr refToF (S τ) a)) ⊆
        Finset.univ.filter (fun a : Fin T → H256 =>
          ∃ j : Fin T, Game.CollAt Pr a (Game.outcome Pr refToF (S τ) a) j) := by
      intro a ha
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        Game.exists_collAt_of_coll Pr a _ (Finset.mem_filter.1 ha).2⟩
    refine (Finset.card_le_card hsub).trans ((Game.card_exists_fin_le _).trans ?_)
    calc _ ≤ ∑ j : Fin T, (2 * (j : ℕ) + 1) * 2 ^ (256 * (T - 1)) := by
          refine Finset.sum_le_sum (fun j _ => ?_)
          refine Game.card_table_fibre_le j
            (fun a => Game.CollAt Pr a (Game.outcome Pr refToF (S τ) a) j)
            (2 * (j : ℕ) + 1) (fun a => ?_)
          refine (Finset.card_le_card ?_).trans
            (Game.collAt_fibre_le Pr refToF (S τ) a j)
          intro x hx
          exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hx).2⟩
      _ = (∑ j : Fin T, (2 * (j : ℕ) + 1)) * 2 ^ (256 * (T - 1)) :=
          (Finset.sum_mul _ _ _).symm
      _ = T * T * 2 ^ (256 * (T - 1)) :=
          congrArg (· * 2 ^ (256 * (T - 1))) (Game.sum_fin_two_mul_add_one T)
  have hrootset : (Finset.univ.filter (fun a : Fin T → H256 =>
      Game.rootWins id N (Game.reduce Pr refToF S) τ a)) =
      (Finset.univ.filter (fun a : Fin T → H256 =>
        Game.rootWins id N (Game.reduce Pr refToF S) τ a)) := rfl
  have hsub : Finset.univ.filter (fun a : Fin T → H256 =>
      Game.Win Pr τ (Game.outcome Pr refToF (S τ) a)) ⊆
      (Finset.univ.filter (fun a : Fin T → H256 =>
          Game.BadHit Pr (Game.outcome Pr refToF (S τ) a)) ∪
        Finset.univ.filter (fun a : Fin T → H256 =>
          Game.Coll Pr a (Game.outcome Pr refToF (S τ) a))) ∪
        Finset.univ.filter (fun a : Fin T → H256 =>
          Game.rootWins id N (Game.reduce Pr refToF S) τ a) := by
    intro a ha
    rcases Game.win_cover Pr refToF hlaws id S hAlg hQ τ a
        (Finset.mem_filter.1 ha).2 with h | h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have hunion := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  calc (Finset.univ.filter (fun a : Fin T → H256 =>
        Game.Win Pr τ (Game.outcome Pr refToF (S τ) a))).card
      ≤ _ := hunion
    _ ≤ T * (p * digestMult p) * 2 ^ (256 * (T - 1)) +
          T * T * 2 ^ (256 * (T - 1)) +
          (Finset.univ.filter (fun a : Fin T → H256 =>
            Game.rootWins id N (Game.reduce Pr refToF S) τ a)).card :=
        Nat.add_le_add_right (Nat.add_le_add hbad hcoll) _



/-! ## 11. The ENNReal ratio helper and the summed T4 inequality -/

private theorem ennr_ratio_pair (Fcard T p mult : ℕ) (hF : Fcard ≠ 0) (hT : 1 ≤ T) :
    (((Fcard * (T * (p * mult) * 2 ^ (256 * (T - 1)) +
        T * T * 2 ^ (256 * (T - 1))) : ℕ) : ENNReal)
      / ((Fcard : ENNReal) * (2 : ENNReal) ^ (256 * T)))
      = (T : ENNReal) * (((p * mult : ℕ) : ENNReal) / (2 : ENNReal) ^ 256)
        + ((T : ENNReal) ^ 2) / (2 : ENNReal) ^ 256 := by
  have hpow : (2 : ENNReal) ^ (256 * T) =
      (2 : ENNReal)^256 * ((2 : ENNReal) ^ (256 * (T - 1))) := by
    have hT' : T = (T - 1) + 1 := by omega
    conv_lhs => rw [hT']
    rw [show 256 * ((T - 1) + 1) = 256 * (T - 1) + 256 by ring]
    rw [pow_add, mul_comm]
  let Q : ENNReal := (2 : ENNReal) ^ (256 * (T - 1))
  have hQ0 : Q ≠ 0 := by simp [Q]
  have hQt : Q ≠ ⊤ := by simp [Q]
  have hFtop : (Fcard : ENNReal) ≠ ⊤ := by simp
  have hF0 : (Fcard : ENNReal) ≠ 0 := by exact_mod_cast hF
  rw [hpow]
  have hnum : (((Fcard * (T * (p * mult) * 2 ^ (256 * (T - 1)) +
        T * T * 2 ^ (256 * (T - 1))) : ℕ) : ENNReal))
      = ((Fcard : ENNReal) * (((T * (p * mult) : ℕ) : ENNReal) +
          ((T * T : ℕ) : ENNReal))) * Q := by
    simp only [Q]
    push_cast
    ring
  rw [hnum]
  have hden : (Fcard : ENNReal) * ((2 : ENNReal)^256 * Q)
      = ((Fcard : ENNReal) * (2 : ENNReal)^256) * Q := by ring
  rw [hden]
  rw [ENNReal.mul_div_mul_right _ _ hQ0 hQt]
  rw [ENNReal.mul_div_mul_left _ _ hF0 hFtop]
  push_cast
  rw [ENNReal.add_div]
  simp only [ENNReal.div_eq_inv_mul]
  ring

private theorem game_ks_bound
    (C : Circuit (Fr p)) (N Q : ℕ)
    (vkOf : Fr p → VerifyingKey (Fr p) G₁)
    (E : VerifierEnv p G₁ G₂ Gₜ) (F : Features)
    (hE : EnvOk E F) (hD : DeltaOf E C)
    (hK : ∀ τ, KeyOf (P := P) C F τ N (vkOf τ))
    (A : RefProver (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P) C N Q) :
    gameKSExperiment (p := p) C N Q vkOf E F A ≤
      (Q + roundsC (p := p) C) * gameRoundError (p := p) C F N +
        chainErrorOf Q (roundsC (p := p) C) +
        gameRootAdvantage (p := p) C N Q vkOf E F A := by
  classical
  let T := Q + roundsC (p := p) C
  let Fcard := Fintype.card (Fr p)
  let mult := digestMult p
  have hT : 1 ≤ T := by
    have h10 : 10 ≤ roundsC (p := p) C := by unfold roundsC; omega
    omega
  have hround : ∀ τ, squeezeCount (vkOf τ) F = roundsC (p := p) C := by
    intro τ
    exact squeezeCount_eq_roundsC (p := p) C (vkOf τ) F (hK τ).cs
      (hK τ).shape.trace.challengeSize
  let winCard : Fr p → ℕ := fun τ =>
    (Finset.univ.filter (fun a : Fin (Q + squeezeCount (vkOf τ) F) → H256 =>
      let Pr := refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F (vkOf τ) C N τ
      Game.Win Pr τ (Game.outcome Pr refToF (A.strat (vkOf τ) E F τ) a))).card
  let rootCard : Fr p → ℕ := fun τ =>
    (Finset.univ.filter (fun a : Fin (Q + squeezeCount (vkOf τ) F) → H256 =>
      let Pr := refGameProtocol (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
        E F (vkOf τ) C N τ
      let S : Fr p → Game.Strat (Bytes × (ℕ → RefCoeffs p))
          (Array (Fr p) × List (RefBundle p G₁) × List (RefCoeffs p)) :=
        fun τa => A.strat (vkOf τ) E F τa
      Game.rootWins id N (Game.reduce Pr refToF S) τ a)).card
  let winNum : ℕ := ∑ τ : Fr p, winCard τ
  let rootNum : ℕ := ∑ τ : Fr p, rootCard τ
  let D : ENNReal := (Fcard : ENNReal) * (2 : ENNReal) ^ (256 * T)
  have hks : gameKSExperiment (p := p) C N Q vkOf E F A = (winNum : ENNReal) / D := by
    rfl
  have hroot : gameRootAdvantage (p := p) C N Q vkOf E F A = (rootNum : ENNReal) / D := by
    rfl
  have hsum : winNum ≤
      Fcard * (T * (p * mult) * 2 ^ (256 * (T - 1)) +
        T * T * 2 ^ (256 * (T - 1))) + rootNum := by
    calc winNum = ∑ τ : Fr p, winCard τ := rfl
      _ ≤ ∑ τ : Fr p,
          (T * (p * mult) * 2 ^ (256 * (T - 1)) +
            T * T * 2 ^ (256 * (T - 1)) + rootCard τ) := by
          refine Finset.sum_le_sum (fun τ _ => ?_)
          have hf := fixed_win_count_le (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
            E F (vkOf τ) C N Q τ hE hD (hK τ) A
          simpa [winCard, rootCard, T, hround τ] using hf
      _ = Fcard * (T * (p * mult) * 2 ^ (256 * (T - 1)) +
            T * T * 2 ^ (256 * (T - 1))) + rootNum := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
          simp [Finset.sum_const, Finset.card_univ, Fcard, rootNum, nsmul_eq_mul]
          ring
  have hFne : Fcard ≠ 0 := by
    have hcard : Fcard = p := by
      dsimp only [Fcard]
      exact ZMod.card p
    rw [hcard]
    exact (Fact.out : Nat.Prime p).ne_zero
  have hcast : (winNum : ENNReal) ≤
      ((Fcard * (T * (p * mult) * 2 ^ (256 * (T - 1)) +
        T * T * 2 ^ (256 * (T - 1))) + rootNum : ℕ) : ENNReal) := by
    exact Nat.cast_le.mpr hsum
  have hdiv := ENNReal.div_le_div_right hcast D
  have hsplit : (((Fcard * (T * (p * mult) * 2 ^ (256 * (T - 1)) +
        T * T * 2 ^ (256 * (T - 1))) + rootNum : ℕ) : ENNReal) / D)
      = (((Fcard * (T * (p * mult) * 2 ^ (256 * (T - 1)) +
          T * T * 2 ^ (256 * (T - 1))) : ℕ) : ENNReal) / D)
        + (rootNum : ENNReal) / D := by
    rw [Nat.cast_add, ENNReal.add_div]
  have hterm : (((Fcard * (T * (p * mult) * 2 ^ (256 * (T - 1)) +
        T * T * 2 ^ (256 * (T - 1))) : ℕ) : ENNReal) / D)
      = T * gameRoundError (p := p) C F N + chainErrorOf Q (roundsC (p := p) C) := by
    have h := ennr_ratio_pair Fcard T p mult hFne hT
    dsimp only [D, mult] at h ⊢
    rw [h]
    simp only [gameRoundError, chainErrorOf, T]
  rw [hks, hroot]
  refine hdiv.trans ?_
  rw [hsplit, hterm]
  simp only [T, Nat.cast_add]
  exact le_rfl

/-! ## 12. The exposed T4 and T4′ theorems -/

/-- **T4 (knowledge soundness) at the concrete pending record `gamePending`**. -/
theorem knowledgeSound_ofLayers :
    Statements.KnowledgeSound (Layers.ofLayers
      (gamePending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P))) := by
  intro C N Q vkOf E F hE hD hK A
  exact game_ks_bound (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P)
    C N Q vkOf E F hE hD hK A

/-- **T4′ (plain NP knowledge soundness) at `gamePending`**, by the Layer F link. -/
theorem knowledgeSoundPlain_ofLayers :
    Statements.KnowledgeSoundPlain (Layers.ofLayers
      (gamePending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P))) :=
  knowledgeSoundPlain_of_knowledgeSound _ knowledgeSound_ofLayers

/-- Shorter aliases for the two exposed theorems. -/
theorem knowledgeSound :
    Statements.KnowledgeSound (Layers.ofLayers
      (gamePending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P))) :=
  knowledgeSound_ofLayers

theorem knowledgeSoundPlain :
    Statements.KnowledgeSoundPlain (Layers.ofLayers
      (gamePending (p := p) (G₁ := G₁) (G₂ := G₂) (Gₜ := Gₜ) (P := P))) :=
  knowledgeSoundPlain_ofLayers


end Midfall.Security.Assembly

end
