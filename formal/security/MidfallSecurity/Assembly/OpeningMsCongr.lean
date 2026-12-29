import MidfallSecurity.Assembly.OpeningCongr

/-!
# Congruence of the opening grouping in the proof messages

`openingGrouped` reads the parsed proof only through its commitments, evaluation scalars and
quotient limbs, all of which `Abs.parse` reads from the first `commitReads.length +
evalReads.length` messages.  Thus it is unchanged when the message list is truncated at or after
that cut (`openingGrouped_take_ms_eq`).  The opening rounds of `squeezeMsgPrefix` absorb at least
this many messages, so the opening bad sets computed there use the same grouping as the full
proof.
-/

set_option autoImplicit false

namespace Midfall.Security.Assembly

open Midfall Midfall.Halo2 Midfall.Lowering Midfall.Reference Midfall.Reference.Schedule
open Midfall.Security Midfall.Security.Abstract Midfall.Security.Opening
open Polynomial

variable {p : ℕ} [Fact (Nat.Prime p)] {G₁ G₂ Gₜ : Type}
  [Group G₁] [Group G₂] [Group Gₜ]
  [PrimeOrderWith G₁ p] [PrimeOrderWith G₂ p] [PrimeOrderWith Gₜ p]
  [Module (ZMod p) (Additive G₁)] [Module (ZMod p) (Additive G₂)]
  [Module (ZMod p) (Additive Gₜ)] [P : AdmissiblePairing G₁ G₂ Gₜ]

private theorem parse_coms_eq {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {ms1 ms2 : List (Msg (Fr p) G₁)}
    (h : ms1.take ((commitReads vk F).length + (evalReads vk F).length) =
      ms2.take ((commitReads vk F).length + (evalReads vk F).length)) :
    (Abs.parse vk F ms1).coms = (Abs.parse vk F ms2).coms := by
  have h1 : (ms1.take ((commitReads vk F).length + (evalReads vk F).length)).take
        (commitReads vk F).length = ms1.take (commitReads vk F).length := by
    rw [List.take_take]
    have hmin : min (commitReads vk F).length
        ((commitReads vk F).length + (evalReads vk F).length) =
        (commitReads vk F).length := Nat.min_eq_left (Nat.le_add_right _ _)
    rw [hmin]
  have h2 : (ms2.take ((commitReads vk F).length + (evalReads vk F).length)).take
        (commitReads vk F).length = ms2.take (commitReads vk F).length := by
    rw [List.take_take]
    have hmin : min (commitReads vk F).length
        ((commitReads vk F).length + (evalReads vk F).length) =
        (commitReads vk F).length := Nat.min_eq_left (Nat.le_add_right _ _)
    rw [hmin]
  have htake : ms1.take (commitReads vk F).length =
      ms2.take (commitReads vk F).length := by
    calc ms1.take (commitReads vk F).length
        = (ms1.take ((commitReads vk F).length + (evalReads vk F).length)).take
            (commitReads vk F).length := h1.symm
      _ = (ms2.take ((commitReads vk F).length + (evalReads vk F).length)).take
            (commitReads vk F).length := by rw [h]
      _ = ms2.take (commitReads vk F).length := h2
  simp [Abs.parse, htake]

private theorem parse_evals_eq {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {ms1 ms2 : List (Msg (Fr p) G₁)}
    (h : ms1.take ((commitReads vk F).length + (evalReads vk F).length) =
      ms2.take ((commitReads vk F).length + (evalReads vk F).length)) :
    (Abs.parse vk F ms1).evals = (Abs.parse vk F ms2).evals := by
  have htake : (ms1.drop (commitReads vk F).length).take (evalReads vk F).length =
      (ms2.drop (commitReads vk F).length).take (evalReads vk F).length := by
    rw [List.take_drop, List.take_drop, h]
  simp [Abs.parse, htake]

private theorem parse_limbs_eq {vk : VerifyingKey (Fr p) G₁} {F : Features}
    {ms1 ms2 : List (Msg (Fr p) G₁)}
    (h : ms1.take ((commitReads vk F).length + (evalReads vk F).length) =
      ms2.take ((commitReads vk F).length + (evalReads vk F).length)) :
    (Abs.parse vk F ms1).limbs = (Abs.parse vk F ms2).limbs := by
  have hc := parse_coms_eq h
  simpa [Abs.parse] using congrArg (fun c : List G₁ => c.drop (c.length - quotientLimbs vk F)) hc

private theorem claimsOf_congr {vk : VerifyingKey (Fr p) G₁} {F : Features} {x : Fr p}
    {pr1 pr2 : Abs.Proof (Fr p) G₁} {linCom : G₁} {linEval : Fr p}
    (hcoms : pr1.coms = pr2.coms) (hevals : pr1.evals = pr2.evals) :
    Formulas.claimsOf vk F x pr1 linCom linEval =
      Formulas.claimsOf vk F x pr2 linCom linEval := by
  unfold Formulas.claimsOf
  apply congrArg (fun f => (queryShape vk F).mapM f)
  funext s
  cases s with
  | mk shape rot =>
    cases shape with
    | none => rfl
    | some slot =>
      dsimp only
      simp only [Formulas.slotCommitment, Formulas.slotEval, hcoms, hevals]

private theorem linComOf_congr {vk : VerifyingKey (Fr p) G₁} {ch : Challenges (Fr p)}
    {pr1 pr2 : Abs.Proof (Fr p) G₁} {ids : List (Option ℕ × Fr p)}
    (h : pr1.limbs = pr2.limbs) :
    linComOf vk ch pr1 ids = linComOf vk ch pr2 ids := by
  unfold linComOf
  rw [h]

theorem openingGrouped_congr_ms (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms1 ms2 : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p))
    (h : ms1.take ((commitReads vk F).length + (evalReads vk F).length) =
      ms2.take ((commitReads vk F).length + (evalReads vk F).length)) :
    openingGrouped E C F vk inst ms1 polys chPrefix =
      openingGrouped E C F vk inst ms2 polys chPrefix := by
  have hcoms := parse_coms_eq h
  have hevals := parse_evals_eq h
  have hlimbs := parse_limbs_eq h
  unfold openingGrouped
  dsimp only
  simp only [hevals, linComOf_congr hlimbs,
    claimsOf_congr hcoms hevals]


/-- **Truncating the messages after the evaluation reads does not change `openingGrouped`.** -/
theorem openingGrouped_take_ms_eq (E : VerifierEnv p G₁ G₂ Gₜ) (C : Circuit (Fr p))
    (F : Features) (vk : VerifyingKey (Fr p) G₁) (inst : Array (Fr p))
    (ms : List (Msg (Fr p) G₁)) (polys : ℕ → Polynomial (Fr p))
    (chPrefix : List (Fr p)) (L : ℕ)
    (hL : (commitReads vk F).length + (evalReads vk F).length ≤ L) :
    openingGrouped E C F vk inst (ms.take L) polys chPrefix =
      openingGrouped E C F vk inst ms polys chPrefix := by
  apply openingGrouped_congr_ms
  rw [List.take_take]
  have hmin : min ((commitReads vk F).length + (evalReads vk F).length) L =
      (commitReads vk F).length + (evalReads vk F).length := Nat.min_eq_left hL
  rw [hmin]

end Midfall.Security.Assembly
